//go:build linux

package memgate_test

import (
	"bufio"
	"context"
	"encoding/json"
	"net"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/memgate"
	"github.com/orbitingflea/lean-fast/internal/memgate/memgatetest"
)

const mib = int64(1 << 20)

var testBudget = memgate.Budget{
	MemTotal:     8192 * mib,
	MemAvailable: 6144 * mib,
	Reserve:      1024 * mib,
	MaxClaim:     4096 * mib,
}

func discoverMock(t *testing.T, d *memgatetest.Daemon) *memgate.Client {
	t.Helper()
	t.Cleanup(memgate.SetScopeProbeForTest("/bin/false", true))
	c := memgate.Discover(context.Background(), []string{
		memgate.EnvToggle + "=1",
		memgate.EnvSocket + "=" + d.Path,
	})
	if c == nil {
		t.Fatal("Discover returned nil for a live mock daemon")
	}
	return c
}

func failureKind(f *abstract.Failure) abstract.ErrorKind {
	if f == nil {
		return ""
	}
	return f.Kind
}

func TestDiscover(t *testing.T) {
	d := memgatetest.Start(t, testBudget)
	t.Cleanup(memgate.SetScopeProbeForTest("/bin/false", true))

	cases := []struct {
		name string
		env  []string
		want bool
	}{
		{"mock daemon", []string{memgate.EnvSocket + "=" + d.Path}, true},
		{"xdg runtime dir", []string{"XDG_RUNTIME_DIR=" + filepath.Dir(d.Path)}, true},
		{"socket absent", []string{memgate.EnvSocket + "=" + filepath.Join(t.TempDir(), "none.sock")}, false},
		{"no socket path", nil, false},
		{"disabled 0", []string{memgate.EnvToggle + "=0", memgate.EnvSocket + "=" + d.Path}, false},
		{"disabled OFF", []string{memgate.EnvToggle + "=OFF", memgate.EnvSocket + "=" + d.Path}, false},
		{"disabled false", []string{memgate.EnvToggle + "= False ", memgate.EnvSocket + "=" + d.Path}, false},
		{"disabled no", []string{memgate.EnvToggle + "=no", memgate.EnvSocket + "=" + d.Path}, false},
		{"enabled 1", []string{memgate.EnvToggle + "=1", memgate.EnvSocket + "=" + d.Path}, true},
		{"bad job name ignored", []string{memgate.EnvJob + "=not-a-unit", memgate.EnvSocket + "=" + d.Path}, true},
		{"job name outside its scope ignored", []string{memgate.EnvJob + "=memrun-1-deadbeef.scope", memgate.EnvSocket + "=" + d.Path}, true},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := memgate.Discover(context.Background(), tc.env) != nil; got != tc.want {
				t.Fatalf("Discover = %v, want %v", got, tc.want)
			}
		})
	}

	t.Run("not a daemon", func(t *testing.T) {
		p := filepath.Join(t.TempDir(), "plain")
		if err := os.WriteFile(p, nil, 0o600); err != nil {
			t.Fatal(err)
		}
		if memgate.Discover(context.Background(), []string{memgate.EnvSocket + "=" + p}) != nil {
			t.Fatal("Discover accepted a regular file")
		}
	})
}

func TestDiscoverProbesUnitNames(t *testing.T) {
	t.Cleanup(memgate.SetScopeProbeForTest("/bin/false", true))
	t.Run("older daemon accepting only memrun units", func(t *testing.T) {
		d := memgatetest.Start(t, testBudget)
		d.SetUnitRE(regexp.MustCompile(`^memrun-[0-9]+-[0-9a-f]{8}\.scope$`))
		c := memgate.Discover(context.Background(), []string{memgate.EnvSocket + "=" + d.Path})
		if c != nil {
			t.Fatal("Discover must fall back for a daemon that rejects lean-fast units")
		}
	})
	t.Run("current daemon", func(t *testing.T) {
		d := memgatetest.Start(t, testBudget)
		if memgate.Discover(context.Background(), []string{memgate.EnvSocket + "=" + d.Path}) == nil {
			t.Fatal("Discover returned nil for a daemon that accepts lean-fast units")
		}
		if len(d.Claims()) != 0 || d.Queued() != 0 || len(d.Released()) != 0 {
			t.Fatalf("probe left state: claims=%+v queued=%d released=%v", d.Claims(), d.Queued(), d.Released())
		}
	})
}

func TestDiscoverUsesDistinctProbeUnitNames(t *testing.T) {
	t.Cleanup(memgate.SetScopeProbeForTest("/bin/false", true))
	dir, err := os.MkdirTemp("", "lfmg")
	if err != nil {
		t.Fatalf("temp dir: %v", err)
	}
	t.Cleanup(func() { _ = os.RemoveAll(dir) })
	sock := filepath.Join(dir, "memgated.sock")
	ln, err := net.Listen("unix", sock)
	if err != nil {
		t.Fatalf("listen: %v", err)
	}
	var mu sync.Mutex
	seenUnits := make(map[string]int)
	var srvWG sync.WaitGroup
	srvWG.Add(1)
	go func() {
		defer srvWG.Done()
		for {
			conn, err := ln.Accept()
			if err != nil {
				return
			}
			srvWG.Add(1)
			go func(nc net.Conn) {
				defer srvWG.Done()
				defer nc.Close()
				line, err := bufio.NewReader(nc).ReadBytes('\n')
				if err != nil {
					return
				}
				var msg struct {
					Op   string `json:"op"`
					Unit string `json:"unit"`
				}
				if json.Unmarshal(line, &msg) != nil {
					return
				}
				if msg.Op == "status" {
					out, _ := json.Marshal(testBudget)
					_, _ = nc.Write(append(out, '\n'))
					return
				}
				if msg.Op != "claim" {
					return
				}
				mu.Lock()
				seenUnits[msg.Unit]++
				dup := seenUnits[msg.Unit] > 1
				mu.Unlock()
				if dup {
					return
				}
				out, _ := json.Marshal(map[string]any{"event": "refused", "max_claim": testBudget.MaxClaim, "reserve": testBudget.Reserve})
				_, _ = nc.Write(append(out, '\n'))
			}(conn)
		}
	}()
	t.Cleanup(func() {
		_ = ln.Close()
		srvWG.Wait()
	})

	const callers = 4
	env := []string{memgate.EnvSocket + "=" + sock}
	clients := make([]*memgate.Client, callers)
	var wg sync.WaitGroup
	for i := range callers {
		wg.Add(1)
		go func(idx int) {
			defer wg.Done()
			clients[idx] = memgate.Discover(context.Background(), env)
		}(i)
	}
	wg.Wait()

	for i, c := range clients {
		if c == nil {
			t.Fatalf("Discover caller %d returned nil", i)
		}
	}
	mu.Lock()
	defer mu.Unlock()
	if len(seenUnits) != callers {
		t.Fatalf("distinct probe units = %d, want %d (%v)", len(seenUnits), callers, seenUnits)
	}
	unitRE := regexp.MustCompile(`^lean-fast-[0-9]+-[0-9a-f]{8}\.scope$`)
	for unit := range seenUnits {
		if !unitRE.MatchString(unit) {
			t.Fatalf("probe unit %q has unexpected format", unit)
		}
	}
}

func TestDiscoverInsideMemrunJob(t *testing.T) {
	d := memgatetest.Start(t, testBudget)
	t.Cleanup(memgate.SetScopeProbeForTest("/bin/false", true))
	unit := "memrun-42-0123abcd.scope"
	memgatetest.FakeJobCgroup(t, unit)
	env := []string{memgate.EnvSocket + "=" + d.Path, memgate.EnvJob + "=" + unit}
	if !memgate.InJob(env) || memgate.Discover(context.Background(), env) != nil {
		t.Fatal("Discover inside a memrun job must return nil")
	}
	other := []string{memgate.EnvSocket + "=" + d.Path, memgate.EnvJob + "=memrun-42-ffffffff.scope"}
	if memgate.Discover(context.Background(), other) == nil {
		t.Fatal("Discover must ignore MEMRUN_JOB naming another scope")
	}
}

func TestStatus(t *testing.T) {
	d := memgatetest.Start(t, testBudget)
	c := discoverMock(t, d)
	b, err := c.Status(context.Background())
	if err != nil {
		t.Fatalf("Status: %v", err)
	}
	if b != testBudget {
		t.Fatalf("Status = %+v, want %+v", b, testBudget)
	}
	if got := memgate.DefaultCapMiB(b); got != 3686 {
		t.Fatalf("DefaultCapMiB = %d, want 3686 (90%% of 4096 MiB)", got)
	}
	if got := memgate.DefaultCapMiB(memgate.Budget{}); got != 16 {
		t.Fatalf("DefaultCapMiB(zero) = %d, want 16", got)
	}
}

func TestClaimImmediateAdmitAndRelease(t *testing.T) {
	d := memgatetest.Start(t, testBudget)
	c := discoverMock(t, d)
	lease, waited, f := c.Claim(context.Background(), 512*mib, 0, "job")
	if f != nil {
		t.Fatalf("Claim: %+v", f)
	}
	if waited != 0 {
		t.Fatalf("waited = %s, want 0 for an admission that never queued", waited)
	}
	if !regexp.MustCompile(`^lean-fast-[0-9]+-[0-9a-f]{8}\.scope$`).MatchString(lease.Unit()) {
		t.Fatalf("unit %q has the wrong form", lease.Unit())
	}
	claims := d.Claims()
	if len(claims) != 1 || claims[0].Mem != 512*mib || claims[0].Unit != lease.Unit() || claims[0].Name != "job" {
		t.Fatalf("claims = %+v", claims)
	}
	if err := lease.Release(); err != nil {
		t.Fatalf("Release: %v", err)
	}
	if err := lease.Release(); err != nil {
		t.Fatalf("second Release: %v", err)
	}
	var nilLease *memgate.Lease
	if nilLease.Release() != nil || nilLease.Unit() != "" {
		t.Fatal("nil lease must be inert")
	}
	memgatetest.WaitFor(t, 2*time.Second, "release", func() bool { return len(d.Released()) == 1 })
}

func TestClaimMinimumAndPageRounding(t *testing.T) {
	d := memgatetest.Start(t, testBudget)
	c := discoverMock(t, d)
	for _, req := range []int64{0, 1, 5 * mib, 16*mib + 1} {
		lease, _, f := c.Claim(context.Background(), req, 0, "")
		if f != nil {
			t.Fatalf("Claim(%d): %+v", req, f)
		}
		_ = lease.Release()
	}
	page := int64(os.Getpagesize())
	claims := d.Claims()
	for i, want := range []int64{16 * mib, 16 * mib, 16 * mib, 16*mib + page} {
		if claims[i].Mem != want {
			t.Fatalf("claim %d = %d, want %d", i, claims[i].Mem, want)
		}
	}
}

func TestClaimFIFOQueuedThenAdmitted(t *testing.T) {
	d := memgatetest.Start(t, testBudget)
	c := discoverMock(t, d)
	d.SetCapacity(1024 * mib)
	first, _, f := c.Claim(context.Background(), 1024*mib, 0, "first")
	if f != nil {
		t.Fatalf("first Claim: %+v", f)
	}
	type result struct {
		name   string
		lease  *memgate.Lease
		waited time.Duration
		f      *abstract.Failure
	}
	results := make(chan result, 2)
	for i, name := range []string{"second", "third"} {
		go func() {
			l, w, f := c.Claim(context.Background(), 600*mib, 0, name)
			results <- result{name, l, w, f}
		}()
		memgatetest.WaitFor(t, 2*time.Second, name+" queued", func() bool { return d.Queued() == i+1 })
	}
	time.Sleep(50 * time.Millisecond)
	if len(results) != 0 {
		t.Fatal("a queued claim was admitted while capacity was full")
	}
	_ = first.Release()
	secondRes := <-results
	if secondRes.f != nil {
		t.Fatalf("second queued Claim: %+v", secondRes.f)
	}
	if secondRes.name != "second" {
		t.Fatalf("first admitted queued claim = %q, want second (FIFO)", secondRes.name)
	}
	if secondRes.waited < 40*time.Millisecond {
		t.Fatalf("second queued claim waited only %s", secondRes.waited)
	}
	_ = secondRes.lease.Release()
	thirdRes := <-results
	if thirdRes.f != nil {
		t.Fatalf("third queued Claim: %+v", thirdRes.f)
	}
	if thirdRes.name != "third" {
		t.Fatalf("second admitted queued claim = %q, want third (FIFO)", thirdRes.name)
	}
	defer thirdRes.lease.Release()
}

func TestClaimRefused(t *testing.T) {
	d := memgatetest.Start(t, testBudget)
	c := discoverMock(t, d)
	lease, _, f := c.Claim(context.Background(), 8192*mib, 0, "big")
	if lease != nil || failureKind(f) != abstract.ErrTotalRamExceeded || f.Retryable {
		t.Fatalf("Claim above max_claim = (%v, %+v), want non-retryable ErrTotalRamExceeded", lease, f)
	}
	if !strings.Contains(f.Message, "4096 MiB") {
		t.Fatalf("refusal message %q lacks max claim", f.Message)
	}
}

func TestClaimQueueTimeout(t *testing.T) {
	d := memgatetest.Start(t, testBudget)
	c := discoverMock(t, d)
	d.SetCapacity(0)
	start := time.Now()
	lease, waited, f := c.Claim(context.Background(), 64*mib, 100*time.Millisecond, "slow")
	if lease != nil || failureKind(f) != abstract.ErrQueueTimedOut || !f.Retryable {
		t.Fatalf("Claim = (%v, %+v), want retryable ErrQueueTimedOut", lease, f)
	}
	if waited < 90*time.Millisecond || time.Since(start) > 2*time.Second {
		t.Fatalf("waited = %s, elapsed = %s", waited, time.Since(start))
	}
	memgatetest.WaitFor(t, 2*time.Second, "queue drop", func() bool { return d.Queued() == 0 })

	lease, _, f = c.Claim(context.Background(), 64*mib, -1, "try")
	if lease != nil || failureKind(f) != abstract.ErrQueueTimedOut || !f.Retryable {
		t.Fatalf("no-wait Claim = (%v, %+v), want retryable ErrQueueTimedOut", lease, f)
	}
	d.SetCapacity(1 << 40)
	lease, _, f = c.Claim(context.Background(), 64*mib, -1, "try")
	if f != nil {
		t.Fatalf("no-wait Claim with room: %+v", f)
	}
	_ = lease.Release()
}

func TestClaimContextCancelAndDeadline(t *testing.T) {
	d := memgatetest.Start(t, testBudget)
	c := discoverMock(t, d)
	d.SetCapacity(0)

	ctx, cancel := context.WithCancel(context.Background())
	go func() {
		memgatetest.WaitFor(t, 2*time.Second, "queued", func() bool { return d.Queued() == 1 })
		cancel()
	}()
	lease, _, f := c.Claim(ctx, 64*mib, 0, "cancel")
	if lease != nil || failureKind(f) != abstract.ErrCanceled {
		t.Fatalf("canceled Claim = (%v, %+v), want ErrCanceled", lease, f)
	}
	memgatetest.WaitFor(t, 2*time.Second, "queue drop", func() bool { return d.Queued() == 0 })

	dctx, dcancel := context.WithTimeout(context.Background(), 80*time.Millisecond)
	defer dcancel()
	lease, _, f = c.Claim(dctx, 64*mib, 0, "deadline")
	if lease != nil || failureKind(f) != abstract.ErrTimedOut || !f.Retryable {
		t.Fatalf("deadline Claim = (%v, %+v), want retryable ErrTimedOut", lease, f)
	}

	done, dcancel2 := context.WithCancel(context.Background())
	dcancel2()
	if _, _, f := c.Claim(done, 64*mib, 0, "pre"); failureKind(f) != abstract.ErrCanceled {
		t.Fatalf("pre-canceled Claim = %+v, want ErrCanceled", f)
	}
}

func TestClaimDaemonHangup(t *testing.T) {
	d := memgatetest.Start(t, testBudget)
	c := discoverMock(t, d)
	d.SetHangup(true)
	lease, _, f := c.Claim(context.Background(), 64*mib, 0, "eof")
	if lease != nil || failureKind(f) != abstract.ErrOther || f.Retryable {
		t.Fatalf("Claim after hangup = (%v, %+v), want non-retryable ErrOther", lease, f)
	}
}

func TestClaimRejectsBadUnit(t *testing.T) {
	d := memgatetest.Start(t, testBudget)
	c := discoverMock(t, d)
	if _, _, f := c.ClaimUnit(context.Background(), "Bad.scope", 64*mib, 0, ""); failureKind(f) != abstract.ErrOther {
		t.Fatalf("bad unit = %+v, want ErrOther", f)
	}
	if len(d.Claims()) != 0 {
		t.Fatal("bad unit reached the daemon")
	}
}

func TestWrapUncappedScope(t *testing.T) {
	d := memgatetest.Start(t, testBudget)
	for _, noExpand := range []bool{true, false} {
		restore := memgate.SetScopeProbeForTest("/opt/fake/systemd-run", noExpand)
		c := memgate.Discover(context.Background(), []string{memgate.EnvSocket + "=" + d.Path})
		restore()
		if c == nil {
			t.Fatal("Discover returned nil")
		}
		bin, args, env := c.WrapUncappedScope("lean-fast-7-0123abcd.scope", "/bin/worker", []string{"--out-fd", "3"}, []string{"PATH=/bin"})
		if bin != "/opt/fake/systemd-run" || !slices.Equal(env, []string{"PATH=/bin"}) {
			t.Fatalf("bin = %q, env = %q", bin, env)
		}
		want := []string{"--user", "--scope", "--quiet", "--collect", "--slice=memgate.slice", "--unit=lean-fast-7-0123abcd"}
		if noExpand {
			want = append(want, "--expand-environment=no")
		}
		want = append(want, "-p", "MemoryAccounting=yes", "--", "/bin/worker", "--out-fd", "3")
		if !slices.Equal(args, want) {
			t.Fatalf("args = %q, want %q", args, want)
		}
	}
}

// TestWrapUncappedScopeLive runs a command through the real systemd-run and
// checks it lands in memgate.slice with no memory.max limit.
func TestWrapUncappedScopeLive(t *testing.T) {
	bin, noExpand, err := memgate.ProbeScopeForTest(context.Background(), os.Environ())
	if err != nil {
		t.Skipf("systemd --user scopes unavailable: %v", err)
	}
	d := memgatetest.Start(t, testBudget)
	restore := memgate.SetScopeProbeForTest(bin, noExpand)
	discoverEnv := []string{memgate.EnvSocket + "=" + d.Path}
	for _, k := range []string{"XDG_RUNTIME_DIR", "DBUS_SESSION_BUS_ADDRESS"} {
		discoverEnv = append(discoverEnv, k+"="+os.Getenv(k))
	}
	c := memgate.Discover(context.Background(), discoverEnv)
	restore()
	if c == nil {
		t.Fatal("Discover returned nil")
	}
	unit := memgate.NewUnitName()
	// The scrubbed env lacks the user bus: systemd-run still reaches the user
	// manager, and the scoped shell sees the bus variables cleared.
	runBin, args, env := c.WrapUncappedScope(unit, "/bin/sh", []string{"-c",
		`cg=$(sed -n 's/^0:://p' /proc/self/cgroup); echo "$cg"; cat "/sys/fs/cgroup$cg/memory.max"; echo "bus=$XDG_RUNTIME_DIR$DBUS_SESSION_BUS_ADDRESS"`},
		[]string{"PATH=" + os.Getenv("PATH")})
	cmd := exec.Command(runBin, args...)
	cmd.Env = env
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("run: %v: %s", err, out)
	}
	lines := strings.Split(strings.TrimSpace(string(out)), "\n")
	if len(lines) != 3 || !strings.HasSuffix(lines[0], "/memgate.slice/"+unit) || lines[1] != "max" || lines[2] != "bus=" {
		t.Fatalf("scope output = %q, want memgate.slice/%s, memory.max=max and no bus", lines, unit)
	}
}

// TestWrapUncappedScopeBusEnv checks that systemd-run gets the user bus from
// the Discover env while the scoped command keeps its own bus values.
func TestWrapUncappedScopeBusEnv(t *testing.T) {
	d := memgatetest.Start(t, testBudget)
	t.Cleanup(memgate.SetScopeProbeForTest("/bin/false", true))
	t.Setenv("DBUS_SESSION_BUS_ADDRESS", "unix:path=/host/bus")
	c := memgate.Discover(context.Background(), []string{
		memgate.EnvSocket + "=" + d.Path,
		"XDG_RUNTIME_DIR=/run/user/test",
		"DBUS_SESSION_BUS_ADDRESS=unix:path=/test/bus",
	})
	if c == nil {
		t.Fatal("Discover returned nil")
	}
	cases := []struct {
		name      string
		env       []string
		wantEnv   []string
		wantClear []string
	}{
		{"missing", []string{"PATH=/bin"},
			[]string{"PATH=/bin", "XDG_RUNTIME_DIR=/run/user/test", "DBUS_SESSION_BUS_ADDRESS=unix:path=/test/bus"},
			[]string{"XDG_RUNTIME_DIR=", "DBUS_SESSION_BUS_ADDRESS="}},
		{"empty", []string{"XDG_RUNTIME_DIR="},
			[]string{"XDG_RUNTIME_DIR=/run/user/test", "DBUS_SESSION_BUS_ADDRESS=unix:path=/test/bus"},
			[]string{"XDG_RUNTIME_DIR=", "DBUS_SESSION_BUS_ADDRESS="}},
		{"empty dbus", []string{"PATH=/bin", "DBUS_SESSION_BUS_ADDRESS="},
			[]string{"PATH=/bin", "DBUS_SESSION_BUS_ADDRESS=unix:path=/test/bus", "XDG_RUNTIME_DIR=/run/user/test"},
			[]string{"XDG_RUNTIME_DIR=", "DBUS_SESSION_BUS_ADDRESS="}},
		{"forwarded", []string{"DBUS_SESSION_BUS_ADDRESS=unix:path=/mine"},
			[]string{"DBUS_SESSION_BUS_ADDRESS=unix:path=/mine", "XDG_RUNTIME_DIR=/run/user/test"},
			[]string{"XDG_RUNTIME_DIR="}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			_, args, env := c.WrapUncappedScope("lean-fast-7-0123abcd.scope", "/bin/worker", nil, tc.env)
			if !slices.Equal(env, tc.wantEnv) {
				t.Fatalf("systemd-run env = %q, want %q", env, tc.wantEnv)
			}
			var cleared []string
			for i, a := range args {
				if a == "--" {
					break
				}
				if a == "-E" {
					cleared = append(cleared, args[i+1])
				}
			}
			if !slices.Equal(cleared, tc.wantClear) {
				t.Fatalf("-E flags = %q, want %q in args %q", cleared, tc.wantClear, args)
			}
		})
	}
}

// TestDiscoverProbesUserBusFromEnv runs the real scope probe against a fake
// systemctl that answers only on the bus env names, so Discover never borrows
// bus variables from the host process.
func TestDiscoverProbesUserBusFromEnv(t *testing.T) {
	d := memgatetest.Start(t, testBudget)
	root := t.TempDir()
	t.Cleanup(memgate.SetCgroupRootForTest(root))
	userRel := "/user.slice/user-1.slice/user@1.service"
	for _, dir := range []string{root, filepath.Join(root, userRel)} {
		if err := os.MkdirAll(dir, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, "cgroup.controllers"), []byte("cpu io memory pids\n"), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	bin := t.TempDir()
	scripts := map[string]string{
		"systemd-run": "#!/bin/sh\necho '  --expand-environment=BOOL'\n",
		"systemctl": "#!/bin/sh\n" +
			"[ \"$DBUS_SESSION_BUS_ADDRESS\" = unix:path=/fake/bus ] || { echo 'Failed to connect to bus' >&2; exit 1; }\n" +
			"echo \"${FAKE_CGROUP-" + userRel + "}\"\n",
	}
	for name, body := range scripts {
		if err := os.WriteFile(filepath.Join(bin, name), []byte(body), 0o755); err != nil {
			t.Fatal(err)
		}
	}
	// The host bus must not leak into a probe whose env lacks it.
	t.Setenv("DBUS_SESSION_BUS_ADDRESS", "unix:path=/fake/bus")
	t.Setenv("XDG_RUNTIME_DIR", "/run/user/host")
	base := []string{"PATH=" + bin, memgate.EnvSocket + "=" + d.Path}
	bus := "DBUS_SESSION_BUS_ADDRESS=unix:path=/fake/bus"

	cases := []struct {
		name  string
		extra []string
		want  bool
	}{
		{"bus reachable", []string{bus}, true},
		{"bus missing", nil, false},
		{"bus empty", []string{"DBUS_SESSION_BUS_ADDRESS=", "XDG_RUNTIME_DIR="}, false},
		{"bus wrong", []string{"DBUS_SESSION_BUS_ADDRESS=unix:path=/other"}, false},
		{"relative cgroup", []string{bus, "FAKE_CGROUP=user.slice"}, false},
		{"cgroup traversal", []string{bus, "FAKE_CGROUP=/user.slice/../../etc"}, false},
		{"memory not delegated", []string{bus, "FAKE_CGROUP=/system.slice"}, false},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			c := memgate.Discover(context.Background(), append(slices.Clone(base), tc.extra...))
			if got := c != nil; got != tc.want {
				t.Fatalf("Discover = %v, want %v", got, tc.want)
			}
			if c == nil {
				return
			}
			if _, _, got := c.WrapUncappedScope("u", "/bin/true", nil, nil); !slices.Equal(got, []string{bus}) {
				t.Fatalf("systemd-run env = %q, want only the bus from env", got)
			}
		})
	}

	t.Run("missing systemctl", func(t *testing.T) {
		only := t.TempDir()
		if err := os.Symlink(filepath.Join(bin, "systemd-run"), filepath.Join(only, "systemd-run")); err != nil {
			t.Fatal(err)
		}
		if memgate.Discover(context.Background(), []string{"PATH=" + only, memgate.EnvSocket + "=" + d.Path, bus}) != nil {
			t.Fatal("Discover accepted a PATH without systemctl")
		}
	})
}
