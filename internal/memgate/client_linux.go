//go:build linux

package memgate

import (
	"bufio"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"net"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"sync"
	"syscall"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
)

// unitRE matches the scope unit names memgated accepts.
var unitRE = regexp.MustCompile(`^[a-z][a-z0-9-]{0,31}-[0-9]+-[0-9a-f]{8}\.scope$`)

// Probe points that tests replace; production code never changes them.
var (
	selfCgroupFile = "/proc/self/cgroup"
	cgroupRoot     = "/sys/fs/cgroup"
	scopeProbe     = probeScope
)

// Client connects to one same-user memgated Unix socket and wraps admitted
// subprocesses in transient memgate.slice systemd scopes.
type Client struct {
	socket        string
	systemdRunBin string
	noExpandEnv   bool
	busEnv        []string
}

// busEnvKeys are the variables systemd-run --user needs to reach the user bus.
var busEnvKeys = []string{"XDG_RUNTIME_DIR", "DBUS_SESSION_BUS_ADDRESS"}

// Lease represents an active memgated admission. Keeping the socket open holds
// the claim; closing it releases the claim and lets memgated kill the scope.
type Lease struct {
	mu   sync.Mutex
	conn net.Conn
	unit string
}

// Unit returns the scope unit name the claim was admitted for.
func (l *Lease) Unit() string {
	if l == nil {
		return ""
	}
	return l.unit
}

// Release closes the claim connection. It is idempotent and nil-safe. Callers
// reap every process of the unit before calling it.
func (l *Lease) Release() error {
	if l == nil {
		return nil
	}
	l.mu.Lock()
	defer l.mu.Unlock()
	if l.conn == nil {
		return nil
	}
	err := l.conn.Close()
	l.conn = nil
	return err
}

// Discover probes for a live same-user memgated socket that accepts lean-fast-*
// scope unit names, and for delegated cgroup v2 systemd user scopes. It returns
// nil when disabled, nested inside a memgate.slice job, or unavailable so
// callers fall back to local tickets.
func Discover(ctx context.Context, env []string) *Client {
	if ctx == nil {
		ctx = context.Background()
	}
	if disabled(env) || InJob(env) {
		return nil
	}
	sock := socketPath(env)
	if sock == "" {
		return nil
	}
	if fi, err := os.Stat(sock); err != nil || fi.Mode()&os.ModeSocket == 0 {
		return nil
	}
	bin, noExpand, err := scopeProbe(ctx, env)
	if err != nil {
		return nil
	}
	c := &Client{socket: sock, systemdRunBin: bin, noExpandEnv: noExpand}
	for _, k := range busEnvKeys {
		if v, _ := lookupEnv(env, k); v != "" {
			c.busEnv = append(c.busEnv, k+"="+v)
		}
	}
	pctx, cancel := context.WithTimeout(ctx, probeTimeout)
	defer cancel()
	if _, err := c.Status(pctx); err != nil || !c.acceptsUnitNames(pctx) {
		return nil
	}
	return c
}

// acceptsUnitNames reports whether memgated accepts lean-fast-* unit names. It
// claims more than any max_claim: memgated checks the unit name first and hangs
// up on one it rejects, and otherwise refuses the claim without queuing it.
func (c *Client) acceptsUnitNames(ctx context.Context) bool {
	lease, _, f := c.ClaimUnit(ctx, NewUnitName(), math.MaxInt64, -1, "")
	_ = lease.Release()
	return f != nil && f.Kind == abstract.ErrTotalRamExceeded
}

// Status asks memgated for its current budget.
func (c *Client) Status(ctx context.Context) (Budget, error) {
	if c == nil {
		return Budget{}, errors.New("memgate: nil client")
	}
	if ctx == nil {
		ctx = context.Background()
	}
	conn, err := c.dial(ctx)
	if err != nil {
		return Budget{}, err
	}
	defer conn.Close()
	deadline := time.Now().Add(statusWait)
	if d, ok := ctx.Deadline(); ok && d.Before(deadline) {
		deadline = d
	}
	_ = conn.SetDeadline(deadline)
	stop := context.AfterFunc(ctx, func() { _ = conn.SetDeadline(time.Unix(1, 0)) })
	defer stop()
	if _, err := conn.Write([]byte("{\"op\":\"status\"}\n")); err != nil {
		return Budget{}, fmt.Errorf("memgate: send status: %w", err)
	}
	line, err := bufio.NewReader(conn).ReadBytes('\n')
	if err != nil {
		return Budget{}, fmt.Errorf("memgate: read status: %w", err)
	}
	var raw struct {
		MemTotal     *int64 `json:"mem_total"`
		MemAvailable *int64 `json:"mem_available"`
		Reserve      *int64 `json:"reserve"`
		MaxClaim     *int64 `json:"max_claim"`
		UnusedClaims *int64 `json:"unused_claims"`
	}
	if err := json.Unmarshal(line, &raw); err != nil {
		return Budget{}, fmt.Errorf("memgate: decode status: %w", err)
	}
	if raw.MemTotal == nil || raw.MemAvailable == nil || raw.Reserve == nil || raw.MaxClaim == nil || raw.UnusedClaims == nil {
		return Budget{}, errors.New("memgate: status reply lacks budget fields")
	}
	return Budget{
		MemTotal:     *raw.MemTotal,
		MemAvailable: *raw.MemAvailable,
		Reserve:      *raw.Reserve,
		MaxClaim:     *raw.MaxClaim,
		UnusedClaims: *raw.UnusedClaims,
	}, nil
}

// Claim queues a claim for a fresh unit name. See ClaimUnit.
func (c *Client) Claim(ctx context.Context, claimBytes int64, maxWait time.Duration, name string) (*Lease, time.Duration, *abstract.Failure) {
	return c.ClaimUnit(ctx, NewUnitName(), claimBytes, maxWait, name)
}

// ClaimUnit queues claimBytes (at least MinClaim, page-aligned) for unit in
// memgated's FIFO queue and returns once admitted.
//
// Passing maxWait > 0 bounds queue waiting (retryable ErrQueueTimedOut);
// maxWait == 0 waits without bound; maxWait < 0 fails immediately if queued.
// Refusals return non-retryable ErrTotalRamExceeded.
func (c *Client) ClaimUnit(ctx context.Context, unit string, claimBytes int64, maxWait time.Duration, name string) (*Lease, time.Duration, *abstract.Failure) {
	start := time.Now()
	waited := func() time.Duration { return max(time.Since(start), 0) }
	if ctx == nil {
		ctx = context.Background()
	}
	if c == nil {
		return nil, 0, failure(abstract.ErrOther, false, "memgate: nil client")
	}
	if !unitRE.MatchString(unit) {
		return nil, 0, failure(abstract.ErrOther, false, "memgate: invalid scope unit name %q", unit)
	}
	if f := ctxFailure(ctx); f != nil {
		return nil, 0, f
	}
	claim := normalizeClaim(claimBytes)
	conn, err := c.dial(ctx)
	if err != nil {
		if f := ctxFailure(ctx); f != nil {
			return nil, waited(), f
		}
		return nil, waited(), failure(abstract.ErrOther, false, "%v", err)
	}
	msg, _ := json.Marshal(map[string]any{"op": "claim", "mem": claim, "unit": unit, "name": name})
	_ = conn.SetWriteDeadline(time.Now().Add(probeTimeout))
	if _, err := conn.Write(append(msg, '\n')); err != nil {
		_ = conn.Close()
		return nil, waited(), failure(abstract.ErrOther, false, "memgate: send claim: %v", err)
	}
	_ = conn.SetWriteDeadline(time.Time{})
	switch {
	case maxWait > 0:
		_ = conn.SetReadDeadline(start.Add(maxWait))
	case maxWait < 0:
		_ = conn.SetReadDeadline(time.Now().Add(probeTimeout))
	}
	stop := context.AfterFunc(ctx, func() { _ = conn.SetReadDeadline(time.Unix(1, 0)) })
	fail := func(f *abstract.Failure) (*Lease, time.Duration, *abstract.Failure) {
		stop()
		_ = conn.Close()
		return nil, waited(), f
	}
	r := bufio.NewReader(conn)
	wasQueued := false
	for {
		line, err := r.ReadBytes('\n')
		if err != nil {
			if f := ctxFailure(ctx); f != nil {
				return fail(f)
			}
			if errors.Is(err, os.ErrDeadlineExceeded) && maxWait != 0 {
				return fail(failure(abstract.ErrQueueTimedOut, true, "memgate: queue wait timed out after %s", waited().Round(time.Millisecond)))
			}
			return fail(failure(abstract.ErrOther, false, "memgate: daemon closed the connection before admitting the claim: %v", err))
		}
		var ev struct {
			Event    string `json:"event"`
			MaxClaim int64  `json:"max_claim"`
			Reserve  int64  `json:"reserve"`
		}
		if err := json.Unmarshal(line, &ev); err != nil {
			return fail(failure(abstract.ErrOther, false, "memgate: malformed event %q", strings.TrimSpace(string(line))))
		}
		switch ev.Event {
		case "admitted":
			if !stop() {
				_ = conn.Close()
				if f := ctxFailure(ctx); f != nil {
					return nil, waited(), f
				}
				return nil, waited(), failure(abstract.ErrCanceled, false, "memgate: canceled while waiting for claim")
			}
			_ = conn.SetDeadline(time.Time{})
			if !wasQueued {
				return &Lease{conn: conn, unit: unit}, 0, nil
			}
			return &Lease{conn: conn, unit: unit}, waited(), nil
		case "refused":
			return fail(failure(abstract.ErrTotalRamExceeded, false,
				"memgate: claim %d MiB exceeds memgated max claim %d MiB (reserve %d MiB)",
				claim>>20, ev.MaxClaim>>20, ev.Reserve>>20))
		case "queued":
			wasQueued = true
			if maxWait < 0 {
				return fail(failure(abstract.ErrQueueTimedOut, true, "memgate: queue wait budget exhausted"))
			}
		}
	}
}

// WrapUncappedScope wraps bin, args, and env in a transient memgate.slice
// scope with memory accounting enabled and no MemoryMax, preserving shared
// .olean page cache while callers enforce their own private-memory cap.
// It returns the systemd-run binary, arguments, and environment. Any user-bus
// variable captured by Discover that is absent or empty in env is added to
// the returned environment for systemd-run and cleared inside the scope with
// -E KEY=.
func (c *Client) WrapUncappedScope(unit, bin string, args, env []string) (string, []string, []string) {
	out := []string{
		"--user", "--scope", "--quiet", "--collect",
		"--slice=" + Slice,
		"--unit=" + strings.TrimSuffix(unit, ".scope"),
	}
	if c != nil && c.noExpandEnv {
		out = append(out, "--expand-environment=no")
	}
	// systemd-run --user needs the user-bus variables that env scrubbing
	// removed, but the scoped command must not inherit them. systemd-run has
	// no unset flag, so -E clears each restored variable inside the scope.
	runEnv := append([]string(nil), env...)
	if c != nil {
		for _, kv := range c.busEnv {
			k, _, _ := strings.Cut(kv, "=")
			if v, ok := lookupEnv(env, k); !ok || v == "" {
				runEnv = setEnv(runEnv, k, kv)
				out = append(out, "-E", k+"=")
			}
		}
	}
	out = append(out, "-p", "MemoryAccounting=yes", "--", bin)
	out = append(out, args...)
	runBin := "systemd-run"
	if c != nil && c.systemdRunBin != "" {
		runBin = c.systemdRunBin
	}
	return runBin, out, runEnv
}

// SetScopeProbeForTest makes Discover skip the systemd and cgroup probe and use
// bin as systemd-run. It returns a function that restores the real probe. Only
// tests call it.
func SetScopeProbeForTest(bin string, noExpandEnv bool) (restore func()) {
	prev := scopeProbe
	scopeProbe = func(context.Context, []string) (string, bool, error) { return bin, noExpandEnv, nil }
	return func() { scopeProbe = prev }
}

// SetSelfCgroupFileForTest makes InJob read path instead of /proc/self/cgroup.
// It returns a function that restores the real file. Only tests call it.
func SetSelfCgroupFileForTest(path string) (restore func()) {
	prev := selfCgroupFile
	selfCgroupFile = path
	return func() { selfCgroupFile = prev }
}

func (c *Client) dial(ctx context.Context) (net.Conn, error) {
	var d net.Dialer
	dctx, cancel := context.WithTimeout(ctx, probeTimeout)
	defer cancel()
	conn, err := d.DialContext(dctx, "unix", c.socket)
	if err != nil {
		return nil, fmt.Errorf("memgate: daemon unreachable at %s: %w", c.socket, err)
	}
	uid, err := peerUID(conn)
	if err != nil {
		_ = conn.Close()
		return nil, fmt.Errorf("memgate: read peer credentials: %w", err)
	}
	if uid != os.Getuid() {
		_ = conn.Close()
		return nil, fmt.Errorf("memgate: daemon at %s runs as uid %d, not %d", c.socket, uid, os.Getuid())
	}
	return conn, nil
}

func peerUID(conn net.Conn) (int, error) {
	uc, ok := conn.(*net.UnixConn)
	if !ok {
		return -1, errors.New("not a unix socket")
	}
	raw, err := uc.SyscallConn()
	if err != nil {
		return -1, err
	}
	var cred *syscall.Ucred
	var cerr error
	if err := raw.Control(func(fd uintptr) {
		cred, cerr = syscall.GetsockoptUcred(int(fd), syscall.SOL_SOCKET, syscall.SO_PEERCRED)
	}); err != nil {
		return -1, err
	}
	if cerr != nil {
		return -1, cerr
	}
	return int(cred.Uid), nil
}

func disabled(env []string) bool {
	v, _ := lookupEnv(env, EnvToggle)
	switch strings.ToLower(strings.TrimSpace(v)) {
	case "0", "false", "off", "no":
		return true
	}
	return false
}

// InJob reports whether this process is already running inside the
// memgate.slice scope named by MEMRUN_JOB.
func InJob(env []string) bool {
	unit, _ := lookupEnv(env, EnvJob)
	if !unitRE.MatchString(unit) {
		return false
	}
	data, err := os.ReadFile(selfCgroupFile)
	if err != nil {
		return false
	}
	for _, line := range strings.Split(string(data), "\n") {
		if rel, ok := strings.CutPrefix(line, "0::"); ok {
			return strings.HasSuffix(strings.TrimSpace(rel), "/"+Slice+"/"+unit)
		}
	}
	return false
}

func socketPath(env []string) string {
	if p, _ := lookupEnv(env, EnvSocket); p != "" {
		return p
	}
	if rt, _ := lookupEnv(env, "XDG_RUNTIME_DIR"); rt != "" {
		return filepath.Join(rt, "memgated.sock")
	}
	return ""
}

func lookupEnv(env []string, key string) (string, bool) {
	val, found := "", false
	prefix := key + "="
	for _, kv := range env {
		if strings.HasPrefix(kv, prefix) {
			val, found = kv[len(prefix):], true
		}
	}
	return val, found
}

func setEnv(env []string, key, kv string) []string {
	prefix := key + "="
	out := env[:0]
	replaced := false
	for _, entry := range env {
		if strings.HasPrefix(entry, prefix) {
			if !replaced {
				out = append(out, kv)
				replaced = true
			}
			continue
		}
		out = append(out, entry)
	}
	if !replaced {
		out = append(out, kv)
	}
	return out
}

var expandEnvCache sync.Map // systemd-run path -> bool

// probeScope finds systemd-run and systemctl in env's PATH, checks that the
// systemd user manager answers on the bus env names, that cgroup v2 delegates
// the memory controller to it, and detects --expand-environment support.
func probeScope(ctx context.Context, env []string) (string, bool, error) {
	pathEnv, ok := lookupEnv(env, "PATH")
	if !ok {
		pathEnv = os.Getenv("PATH")
	}
	bin, err := lookPath("systemd-run", pathEnv)
	if err != nil {
		return "", false, err
	}
	ctl, err := lookPath("systemctl", pathEnv)
	if err != nil {
		return "", false, err
	}
	if !hasMemoryController(filepath.Join(cgroupRoot, "cgroup.controllers")) {
		return "", false, errors.New("memgate: cgroup v2 memory controller unavailable")
	}
	hctx, cancel := context.WithTimeout(ctx, statusWait)
	defer cancel()
	cmd := exec.CommandContext(hctx, ctl, "--user", "show", "-p", "ControlGroup", "--value", "--", "-.slice")
	cmd.Env = env
	out, err := cmd.Output()
	if err != nil {
		return "", false, fmt.Errorf("memgate: systemd user manager unreachable: %w", err)
	}
	userRoot, ok := cgroupDir(strings.TrimSpace(string(out)))
	if !ok {
		return "", false, fmt.Errorf("memgate: unexpected user manager cgroup %q", strings.TrimSpace(string(out)))
	}
	if !hasMemoryController(filepath.Join(userRoot, "cgroup.controllers")) {
		return "", false, errors.New("memgate: memory controller not delegated to the systemd user manager")
	}
	if v, ok := expandEnvCache.Load(bin); ok {
		return bin, v.(bool), nil
	}
	out, err = exec.CommandContext(hctx, bin, "--help").CombinedOutput()
	if err != nil {
		return "", false, fmt.Errorf("memgate: probe systemd-run --help: %w", err)
	}
	noExpand := strings.Contains(string(out), "--expand-environment")
	expandEnvCache.Store(bin, noExpand)
	return bin, noExpand, nil
}

// cgroupDir maps an absolute cgroup path to its directory under cgroupRoot,
// rejecting relative paths and ".." segments.
func cgroupDir(rel string) (string, bool) {
	if !strings.HasPrefix(rel, "/") || strings.ContainsRune(rel, 0) || slices.Contains(strings.Split(rel, "/"), "..") {
		return "", false
	}
	root := filepath.Clean(cgroupRoot)
	dir := filepath.Join(root, rel)
	if dir != root && !strings.HasPrefix(dir, root+string(filepath.Separator)) {
		return "", false
	}
	return dir, true
}

func hasMemoryController(path string) bool {
	data, err := os.ReadFile(path)
	if err != nil {
		return false
	}
	for _, tok := range strings.Fields(string(data)) {
		if tok == "memory" {
			return true
		}
	}
	return false
}

func lookPath(name, pathEnv string) (string, error) {
	for _, dir := range filepath.SplitList(pathEnv) {
		if dir == "" || !filepath.IsAbs(dir) {
			continue
		}
		p := filepath.Join(dir, name)
		if fi, err := os.Stat(p); err == nil && fi.Mode().IsRegular() && fi.Mode()&0o111 != 0 {
			return p, nil
		}
	}
	return "", fmt.Errorf("memgate: %s not found in PATH", name)
}

func ctxFailure(ctx context.Context) *abstract.Failure {
	err := ctx.Err()
	if err == nil {
		return nil
	}
	if errors.Is(err, context.DeadlineExceeded) {
		return failure(abstract.ErrTimedOut, true, "memgate: context deadline exceeded while waiting for claim")
	}
	return failure(abstract.ErrCanceled, false, "memgate: canceled while waiting for claim")
}

func failure(kind abstract.ErrorKind, retryable bool, format string, a ...any) *abstract.Failure {
	return &abstract.Failure{Kind: kind, Message: fmt.Sprintf(format, a...), Retryable: retryable}
}
