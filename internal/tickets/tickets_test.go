//go:build linux || darwin || freebsd || openbsd || netbsd || dragonfly

package tickets

import (
	"bufio"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
)

func writeLimits(t *testing.T, dir string, jsonBody string) {
	t.Helper()
	if err := os.WriteFile(filepath.Join(dir, HostLimitsFile), []byte(jsonBody), 0o600); err != nil {
		t.Fatal(err)
	}
}

func listTicketNames(t *testing.T, cacheDir string) []string {
	t.Helper()
	entries, err := os.ReadDir(filepath.Join(cacheDir, ticketsSubdir))
	if errors.Is(err, os.ErrNotExist) {
		return nil
	}
	if err != nil {
		t.Fatal(err)
	}
	var out []string
	for _, e := range entries {
		if e.Name() == gateFileName {
			continue
		}
		out = append(out, e.Name())
	}
	return out
}

func waitForPrefix(t *testing.T, cacheDir, prefix string, timeout time.Duration) {
	t.Helper()
	deadline := time.Now().Add(timeout)
	for time.Now().Before(deadline) {
		for _, name := range listTicketNames(t, cacheDir) {
			if strings.HasPrefix(name, prefix) {
				return
			}
		}
		time.Sleep(5 * time.Millisecond)
	}
	t.Fatalf("timed out waiting for ticket with prefix %q; entries=%v", prefix, listTicketNames(t, cacheDir))
}

func TestHelperProcess(t *testing.T) {
	mode := os.Getenv("LEAN_FAST_TICKET_HELPER")
	if mode == "" {
		return
	}
	cacheDir := os.Getenv("LEAN_FAST_HELPER_DIR")
	ctx := context.Background()
	switch mode {
	case "hold-check":
		claim, err := strconv.ParseInt(os.Getenv("LEAN_FAST_HELPER_CLAIM"), 10, 64)
		if err != nil {
			os.Exit(2)
		}
		lease, _, f := AcquireCheck(ctx, cacheDir, abstract.MiB(claim), 0)
		if f != nil {
			fmt.Fprintf(os.Stderr, "acquire check failed: %+v\n", f)
			os.Exit(3)
		}
		_ = lease // deliberately held until SIGKILL
		fmt.Println("READY")
		for {
			time.Sleep(time.Hour)
		}
	case "hold-exec":
		lease, _, f := AcquireExclusive(ctx, cacheDir, 0)
		if f != nil {
			fmt.Fprintf(os.Stderr, "acquire exec failed: %+v\n", f)
			os.Exit(3)
		}
		_ = lease // deliberately held until SIGKILL
		fmt.Println("READY")
		for {
			time.Sleep(time.Hour)
		}
	case "cloexec-parent":
		lease, _, f := AcquireCheck(ctx, cacheDir, 1000, 0)
		if f != nil {
			fmt.Fprintf(os.Stderr, "acquire failed: %+v\n", f)
			os.Exit(3)
		}
		_ = lease // deliberately keep check-*.lock on disk & locked until parent exits!
		// Spawn a grandchild while holding the flock lease; keep stdio detached so
		// the parent's stdout pipe closes immediately when the parent exits.
		cmd := exec.Command(os.Args[0], "-test.run=^TestHelperProcess$")
		cmd.Env = append(os.Environ(), "LEAN_FAST_TICKET_HELPER=grandchild-sleep")
		cmd.Stdin, cmd.Stdout, cmd.Stderr = nil, nil, nil
		if err := cmd.Start(); err != nil {
			fmt.Fprintf(os.Stderr, "spawn grandchild failed: %v\n", err)
			os.Exit(4)
		}
		fmt.Printf("GRANDCHILD %d\n", cmd.Process.Pid)
		// Exit WITHOUT calling lease.Release() so the ticket file stays on disk:
		// if the grandchild had inherited the FD (missing O_CLOEXEC), the flock
		// would remain locked by the living grandchild.
		os.Exit(0)
	case "wait-exec":
		fmt.Println("WAITSTART")
		lease, _, f := AcquireExclusive(ctx, cacheDir, 0)
		if f != nil {
			os.Exit(3)
		}
		_ = lease.Release()
		os.Exit(0)
	case "grandchild-sleep":
		time.Sleep(30 * time.Second)
		os.Exit(0)
	}
	os.Exit(9)
}

func spawnHelper(t *testing.T, cacheDir, mode string, extraEnv ...string) (*exec.Cmd, string) {
	t.Helper()
	cmd := exec.Command(os.Args[0], "-test.run=^TestHelperProcess$")
	env := append(os.Environ(),
		"LEAN_FAST_TICKET_HELPER="+mode,
		"LEAN_FAST_HELPER_DIR="+cacheDir,
		EnvCacheDiskMiB+"=",
		EnvTotalRamMiB+"=",
		EnvMaxConcurrent+"=",
	)
	cmd.Env = append(env, extraEnv...)
	stdout, err := cmd.StdoutPipe()
	if err != nil {
		t.Fatal(err)
	}
	cmd.Stderr = os.Stderr
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() {
		if cmd.Process != nil {
			_ = cmd.Process.Kill()
		}
		_ = cmd.Wait()
	})
	lineCh := make(chan string, 1)
	go func() {
		sc := bufio.NewScanner(stdout)
		if sc.Scan() {
			lineCh <- sc.Text()
		} else {
			lineCh <- ""
		}
	}()
	select {
	case line := <-lineCh:
		if line == "" {
			t.Fatalf("helper %s exited before signaling ready", mode)
		}
		return cmd, line
	case <-time.After(10 * time.Second):
		t.Fatalf("helper %s timed out waiting for READY", mode)
		return nil, ""
	}
}

func TestAcquireValidationAndFailFast(t *testing.T) {
	clearLimitEnv(t)
	ctx := context.Background()

	// Nil context, negative claim, negative wait, empty cacheDir.
	if _, _, f := AcquireCheck(nil, t.TempDir(), 10, 0); f == nil || f.Kind != abstract.ErrInvalidInput {
		t.Fatalf("nil ctx: got %+v", f)
	}
	if _, _, f := AcquireExclusive(nil, t.TempDir(), 0); f == nil || f.Kind != abstract.ErrInvalidInput {
		t.Fatalf("nil ctx exec: got %+v", f)
	}
	if _, _, f := AcquireCheck(ctx, t.TempDir(), -1, 0); f == nil || f.Kind != abstract.ErrInvalidInput {
		t.Fatalf("negative claim: got %+v", f)
	}
	if _, _, f := AcquireCheck(ctx, t.TempDir(), 10, -time.Millisecond); f == nil || f.Kind != abstract.ErrInvalidInput {
		t.Fatalf("negative wait: got %+v", f)
	}
	if _, _, f := AcquireExclusive(ctx, t.TempDir(), -time.Millisecond); f == nil || f.Kind != abstract.ErrInvalidInput {
		t.Fatalf("negative wait exec: got %+v", f)
	}
	if _, _, f := AcquireCheck(ctx, "", 10, 0); f == nil || f.Kind != abstract.ErrInvalidInput {
		t.Fatalf("empty dir: got %+v", f)
	}
	if _, _, f := AcquireExclusive(ctx, "", 0); f == nil || f.Kind != abstract.ErrInvalidInput {
		t.Fatalf("empty dir exec: got %+v", f)
	}

	// Malformed host.json maps to ErrInvalidInput.
	badDir := t.TempDir()
	writeLimits(t, badDir, `{"unknown": 1}`)
	if _, _, f := AcquireCheck(ctx, badDir, 10, 0); f == nil || f.Kind != abstract.ErrInvalidInput || f.Retryable {
		t.Fatalf("bad host.json: got %+v", f)
	}

	// Fail fast when claimMiB > MaxTotalRamMiB: zero wait, zero ticket/dir left.
	dir := t.TempDir()
	writeLimits(t, dir, `{"max_total_ram_mib": 1000}`)
	t0 := time.Now()
	lease, waited, f := AcquireCheck(ctx, dir, 1001, 30*time.Second)
	elapsed := time.Since(t0)
	if lease != nil || waited != 0 || f == nil || f.Kind != abstract.ErrTotalRamExceeded || f.Retryable {
		t.Fatalf("fail-fast mismatch: lease=%v waited=%v failure=%+v", lease, waited, f)
	}
	if elapsed > 200*time.Millisecond {
		t.Fatalf("fail-fast slept too long: %s", elapsed)
	}
	if _, err := os.Stat(filepath.Join(dir, ticketsSubdir)); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("fail-fast must not create tickets dir, err=%v", err)
	}

	// Pre-canceled context returns ErrCanceled without creating tickets dir.
	cctx, cancel := context.WithCancel(ctx)
	cancel()
	absent := filepath.Join(t.TempDir(), "never-created")
	if _, _, f := AcquireCheck(cctx, absent, 10, 0); f == nil || f.Kind != abstract.ErrCanceled || f.Retryable {
		t.Fatalf("pre-canceled check: got %+v", f)
	}
	if _, err := os.Stat(absent); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("pre-canceled created dir: %v", err)
	}
}

func TestTicketJSONPayloadAndNilRelease(t *testing.T) {
	clearLimitEnv(t)
	var nilLease *Lease
	if err := nilLease.Release(); err != nil {
		t.Fatalf("nil release: %v", err)
	}
	if nilLease.ClaimMiB() != 0 {
		t.Fatal("nil lease claim must be zero")
	}

	dir := t.TempDir()
	writeLimits(t, dir, `{"max_total_ram_mib": 1000}`)
	lease, waited, f := AcquireCheck(context.Background(), dir, 400, time.Second)
	if f != nil || waited != 0 || lease == nil {
		t.Fatalf("acquire: lease=%v waited=%v f=%+v", lease, waited, f)
	}
	if lease.ClaimMiB() != 400 {
		t.Fatalf("unexpected lease claim: %d", lease.ClaimMiB())
	}
	names := listTicketNames(t, dir)
	if len(names) != 1 || !strings.HasPrefix(names[0], "check-") {
		t.Fatalf("expected 1 check ticket, got %v", names)
	}
	raw, err := os.ReadFile(filepath.Join(dir, ticketsSubdir, names[0]))
	if err != nil {
		t.Fatal(err)
	}
	var fields map[string]any
	if err := json.Unmarshal(raw, &fields); err != nil {
		t.Fatalf("ticket JSON invalid: %v (%q)", err, string(raw))
	}
	for _, k := range []string{"kind", "claim_mib", "pid", "started_unix"} {
		if _, ok := fields[k]; !ok {
			t.Fatalf("missing key %q in ticket JSON %s", k, string(raw))
		}
	}
	if fields["kind"] != "check" || int64(fields["claim_mib"].(float64)) != 400 || int(fields["pid"].(float64)) != os.Getpid() {
		t.Fatalf("unexpected ticket fields: %v", fields)
	}

	// Verify idempotent release and concurrent release safety under -race.
	var wg sync.WaitGroup
	for range 4 {
		wg.Add(1)
		go func() {
			defer wg.Done()
			if err := lease.Release(); err != nil {
				t.Errorf("concurrent release error: %v", err)
			}
		}()
	}
	wg.Wait()
	if rem := listTicketNames(t, dir); len(rem) != 0 {
		t.Fatalf("expected 0 ticket files after release, got %v", rem)
	}
}

func TestZeroClaimDefaultsToMaxTotalRamMiB(t *testing.T) {
	clearLimitEnv(t)
	dir := t.TempDir()
	writeLimits(t, dir, `{"max_total_ram_mib": 1000}`)
	ctx := context.Background()

	l1, waited, f := AcquireCheck(ctx, dir, 0, time.Second)
	if f != nil || waited != 0 || l1.ClaimMiB() != 1000 {
		t.Fatalf("l1: claim=%v waited=%v f=%+v", l1.ClaimMiB(), waited, f)
	}
	defer l1.Release()

	snap, err := Inspect(dir)
	if err != nil {
		t.Fatal(err)
	}
	if snap.ActiveChecks != 1 || snap.ReservedRamMiB != 1000 || snap.ExclusiveActive {
		t.Fatalf("unexpected snapshot: %+v", snap)
	}

	// Second check claiming even 1 MiB must block and time out.
	if l2, _, f := AcquireCheck(ctx, dir, 1, 80*time.Millisecond); f == nil || f.Kind != abstract.ErrQueueTimedOut || !f.Retryable {
		if l2 != nil {
			_ = l2.Release()
		}
		t.Fatalf("expected retryable ErrQueueTimedOut for 1 MiB, got %+v", f)
	}
	// Second check with claim 0 must also block and time out.
	if l2, _, f := AcquireCheck(ctx, dir, 0, 80*time.Millisecond); f == nil || f.Kind != abstract.ErrQueueTimedOut || !f.Retryable {
		if l2 != nil {
			_ = l2.Release()
		}
		t.Fatalf("expected retryable ErrQueueTimedOut for 0 claim, got %+v", f)
	}
}

func TestParallelCheckRAMMathAndFIFO(t *testing.T) {
	clearLimitEnv(t)
	dir := t.TempDir()
	writeLimits(t, dir, `{"max_total_ram_mib": 1000}`)
	ctx := context.Background()

	c1, w1, f := AcquireCheck(ctx, dir, 400, time.Second)
	if f != nil || w1 != 0 {
		t.Fatalf("c1: w=%v f=%+v", w1, f)
	}
	c2, w2, f := AcquireCheck(ctx, dir, 400, time.Second)
	if f != nil || w2 != 0 {
		t.Fatalf("c2: w=%v f=%+v", w2, f)
	}
	snap, err := Inspect(dir)
	if err != nil || snap.ActiveChecks != 2 || snap.ReservedRamMiB != 800 {
		t.Fatalf("snap after 2x400: %+v err=%v", snap, err)
	}

	// 3rd x 400 MiB blocks until c1 releases.
	var order []string
	var mu sync.Mutex
	record := func(s string) {
		mu.Lock()
		order = append(order, s)
		mu.Unlock()
	}
	c3Done := make(chan struct{})
	var c3Wait time.Duration
	go func() {
		l, w, fail := AcquireCheck(ctx, dir, 400, 5*time.Second)
		if fail != nil {
			t.Errorf("c3 failed: %+v", fail)
			close(c3Done)
			return
		}
		c3Wait = w
		record("c3-400")
		_ = l.Release()
		close(c3Done)
	}()
	waitForPrefix(t, dir, "wait-", 2*time.Second)

	// c4 requests 100 MiB (fits remaining 200 MiB!), but strict FIFO prevents it
	// from starving the older queued c3 (400 MiB).
	c4Done := make(chan struct{})
	go func() {
		l, _, fail := AcquireCheck(ctx, dir, 100, 5*time.Second)
		if fail != nil {
			t.Errorf("c4 failed: %+v", fail)
			close(c4Done)
			return
		}
		record("c4-100")
		_ = l.Release()
		close(c4Done)
	}()
	// Wait until both c3 and c4 are queued before releasing c1.
	deadline := time.Now().Add(2 * time.Second)
	for time.Now().Before(deadline) {
		waitCount := 0
		for _, n := range listTicketNames(t, dir) {
			if strings.HasPrefix(n, "wait-") {
				waitCount++
			}
		}
		if waitCount >= 2 {
			break
		}
		time.Sleep(5 * time.Millisecond)
	}
	mu.Lock()
	if len(order) != 0 {
		t.Fatalf("c3/c4 entered prematurely while c1+c2 held 800/1000: %v", order)
	}
	mu.Unlock()

	if err := c1.Release(); err != nil {
		t.Fatal(err)
	}
	<-c3Done
	<-c4Done
	if err := c2.Release(); err != nil {
		t.Fatal(err)
	}
	if c3Wait <= 0 {
		t.Fatalf("expected c3 queue wait > 0, got %v", c3Wait)
	}
	if len(order) != 2 || order[0] != "c3-400" || order[1] != "c4-100" {
		t.Fatalf("FIFO violated: got %v, want [c3-400 c4-100]", order)
	}
	if rem := listTicketNames(t, dir); len(rem) != 0 {
		t.Fatalf("leftover tickets: %v", rem)
	}
}

func TestMaxConcurrentChecksCap(t *testing.T) {
	clearLimitEnv(t)
	dir := t.TempDir()
	writeLimits(t, dir, `{"max_total_ram_mib": 10000, "max_concurrent_checks": 1}`)
	ctx := context.Background()

	l1, w1, f := AcquireCheck(ctx, dir, 1, time.Second)
	if f != nil || w1 != 0 {
		t.Fatalf("l1: w=%v f=%+v", w1, f)
	}
	defer l1.Release()

	if l2, _, f := AcquireCheck(ctx, dir, 1, 80*time.Millisecond); f == nil || f.Kind != abstract.ErrQueueTimedOut || !f.Retryable {
		if l2 != nil {
			_ = l2.Release()
		}
		t.Fatalf("expected ErrQueueTimedOut under max_concurrent_checks=1, got %+v", f)
	}
}

func TestExclusiveBarrierPriority(t *testing.T) {
	clearLimitEnv(t)
	dir := t.TempDir()
	writeLimits(t, dir, `{"max_total_ram_mib": 1000}`)
	ctx := context.Background()

	c1, _, f := AcquireCheck(ctx, dir, 100, time.Second)
	if f != nil {
		t.Fatalf("c1: %+v", f)
	}

	var mu sync.Mutex
	var order []string
	record := func(s string) {
		mu.Lock()
		order = append(order, s)
		mu.Unlock()
	}

	execReady := make(chan *Lease, 1)
	go func() {
		el, w, fail := AcquireExclusive(ctx, dir, 5*time.Second)
		if fail != nil {
			t.Errorf("exec failed: %+v", fail)
			return
		}
		if w <= 0 || el.ClaimMiB() != 0 {
			t.Errorf("unexpected exec lease: w=%v claim=%d", w, el.ClaimMiB())
		}
		record("exec")
		execReady <- el
	}()
	waitForPrefix(t, dir, "exec-wait-", 2*time.Second)

	// While exec is waiting, a second tiny check must queue BEHIND exec.
	c2Done := make(chan struct{})
	go func() {
		c2, w, fail := AcquireCheck(ctx, dir, 50, 5*time.Second)
		if fail != nil {
			t.Errorf("c2 failed: %+v", fail)
			close(c2Done)
			return
		}
		if w <= 0 {
			t.Errorf("expected c2 queue wait > 0, got %v", w)
		}
		record("check2")
		_ = c2.Release()
		close(c2Done)
	}()
	waitForPrefix(t, dir, "wait-", 2*time.Second)

	// Snap before c1 releases: exclusive is queued, NOT active yet.
	snap, err := Inspect(dir)
	if err != nil || snap.ActiveChecks != 1 || snap.ExclusiveActive {
		t.Fatalf("snap before c1 release: %+v err=%v", snap, err)
	}

	// Release c1 -> exec must win immediately while c2 stays blocked.
	if err := c1.Release(); err != nil {
		t.Fatal(err)
	}
	var el *Lease
	select {
	case el = <-execReady:
	case <-time.After(3 * time.Second):
		t.Fatal("timed out waiting for exclusive lease")
	}

	// Verify Inspect shows ExclusiveActive == true while exec holds the lock.
	snap, err = Inspect(dir)
	if err != nil || !snap.ExclusiveActive || snap.ActiveChecks != 0 || snap.ReservedRamMiB != 0 {
		t.Fatalf("snap during exec: %+v err=%v", snap, err)
	}
	time.Sleep(60 * time.Millisecond)
	mu.Lock()
	if len(order) != 1 || order[0] != "exec" {
		t.Fatalf("check2 sneaked in while exec active: %v", order)
	}
	mu.Unlock()

	if err := el.Release(); err != nil {
		t.Fatal(err)
	}
	<-c2Done

	if len(order) != 2 || order[0] != "exec" || order[1] != "check2" {
		t.Fatalf("got order %v, want [exec check2]", order)
	}
	if rem := listTicketNames(t, dir); len(rem) != 0 {
		t.Fatalf("leftover tickets: %v", rem)
	}
}

func TestTimeoutAndCancelCleanUpWaiters(t *testing.T) {
	clearLimitEnv(t)
	dir := t.TempDir()
	writeLimits(t, dir, `{"max_total_ram_mib": 100}`)
	ctx := context.Background()

	holder, _, f := AcquireCheck(ctx, dir, 100, time.Second)
	if f != nil {
		t.Fatalf("holder: %+v", f)
	}
	defer holder.Release()

	// Check queue timeout.
	if _, waited, f := AcquireCheck(ctx, dir, 50, 70*time.Millisecond); f == nil || f.Kind != abstract.ErrQueueTimedOut || !f.Retryable || waited <= 0 {
		t.Fatalf("check timeout: waited=%v f=%+v", waited, f)
	}
	// Exclusive queue timeout.
	if _, waited, f := AcquireExclusive(ctx, dir, 70*time.Millisecond); f == nil || f.Kind != abstract.ErrQueueTimedOut || !f.Retryable || waited <= 0 {
		t.Fatalf("exec timeout: waited=%v f=%+v", waited, f)
	}

	// Context cancel during check wait.
	cctx, cancel := context.WithCancel(ctx)
	errCh := make(chan *abstract.Failure, 1)
	go func() {
		_, _, fail := AcquireCheck(cctx, dir, 50, 10*time.Second)
		errCh <- fail
	}()
	waitForPrefix(t, dir, "wait-", 2*time.Second)
	cancel()
	if cf := <-errCh; cf == nil || cf.Kind != abstract.ErrCanceled || cf.Retryable {
		t.Fatalf("canceled check: got %+v", cf)
	}

	// Context cancel during exclusive wait.
	ectx, ecancel := context.WithCancel(ctx)
	go func() {
		_, _, fail := AcquireExclusive(ectx, dir, 10*time.Second)
		errCh <- fail
	}()
	waitForPrefix(t, dir, "exec-wait-", 2*time.Second)
	ecancel()
	if ef := <-errCh; ef == nil || ef.Kind != abstract.ErrCanceled || ef.Retryable {
		t.Fatalf("canceled exec: got %+v", ef)
	}

	// Context deadline during check wait returns ErrTimedOut.
	dctx, dcancel := context.WithTimeout(ctx, 70*time.Millisecond)
	defer dcancel()
	if _, _, df := AcquireCheck(dctx, dir, 50, 0); df == nil || df.Kind != abstract.ErrTimedOut || !df.Retryable {
		t.Fatalf("deadline check: got %+v", df)
	}

	// Only holder's check ticket must remain.
	names := listTicketNames(t, dir)
	if len(names) != 1 || !strings.HasPrefix(names[0], "check-") {
		t.Fatalf("orphaned waiter tickets left behind: %v", names)
	}
}

func TestInspectReadOnlyOnAbsentAnd0500Dir(t *testing.T) {
	clearLimitEnv(t)
	t.Setenv(EnvTotalRamMiB, "2048")

	// Absent cacheDir.
	absent := filepath.Join(t.TempDir(), "absent")
	snap, err := Inspect(absent)
	if err != nil {
		t.Fatalf("Inspect absent: %v", err)
	}
	if snap.ActiveChecks != 0 || snap.ReservedRamMiB != 0 || snap.ExclusiveActive || snap.Limits.MaxTotalRamMiB != 2048 {
		t.Fatalf("unexpected absent snap: %+v", snap)
	}
	if _, err := os.Stat(absent); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("Inspect created absent dir: %v", err)
	}

	// Existing read-only cacheDir (0o500) without tickets/.
	roCache := t.TempDir()
	if err := os.Chmod(roCache, 0o500); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = os.Chmod(roCache, 0o700) })
	snap, err = Inspect(roCache)
	if err != nil {
		t.Fatalf("Inspect read-only cacheDir: %v", err)
	}
	if snap.ActiveChecks != 0 || snap.Limits.MaxTotalRamMiB != 2048 {
		t.Fatalf("unexpected roCache snap: %+v", snap)
	}

	// Read-only tickets/ dir (0o500) containing BOTH a live ticket and a dead stale ticket.
	dir := t.TempDir()
	writeLimits(t, dir, `{"max_total_ram_mib": 1000}`)
	live, _, f := AcquireCheck(context.Background(), dir, 350, 0)
	if f != nil {
		t.Fatalf("acquire live: %+v", f)
	}
	tdir := filepath.Join(dir, ticketsSubdir)
	deadPath := filepath.Join(tdir, "check-00000000000000000001-0000000001-00000001-deadbeef.lock")
	if err := os.WriteFile(deadPath, []byte(`{"kind":"check","claim_mib":500,"pid":1,"started_unix":1}`), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.Chmod(tdir, 0o500); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() {
		_ = os.Chmod(tdir, 0o700)
		_ = live.Release()
	})
	snap, err = Inspect(dir)
	if err != nil {
		t.Fatalf("Inspect 0o500 tickets dir: %v", err)
	}
	if snap.ActiveChecks != 1 || snap.ReservedRamMiB != 350 || snap.ExclusiveActive || snap.Limits.MaxTotalRamMiB != 1000 {
		t.Fatalf("unexpected 0o500 snap: %+v", snap)
	}
	// Dead ticket file must NOT have been deleted by read-only Inspect.
	if _, err := os.Stat(deadPath); err != nil {
		t.Fatalf("Inspect mutated read-only dead file: %v", err)
	}
}

func TestSIGKILLChildReapedAutomatically(t *testing.T) {
	clearLimitEnv(t)
	dir := t.TempDir()
	writeLimits(t, dir, `{"max_total_ram_mib": 1000}`)
	ctx := context.Background()

	cmd, line := spawnHelper(t, dir, "hold-check", "LEAN_FAST_HELPER_CLAIM=1000")
	if line != "READY" {
		t.Fatalf("unexpected helper output: %q", line)
	}
	snap, err := Inspect(dir)
	if err != nil || snap.ActiveChecks != 1 || snap.ReservedRamMiB != 1000 {
		t.Fatalf("snap while child alive: %+v err=%v", snap, err)
	}
	if l, _, f := AcquireCheck(ctx, dir, 100, 60*time.Millisecond); f == nil || f.Kind != abstract.ErrQueueTimedOut {
		if l != nil {
			_ = l.Release()
		}
		t.Fatalf("expected conflict while child alive, got %+v", f)
	}
	childFiles := listTicketNames(t, dir)
	if len(childFiles) != 1 {
		t.Fatalf("expected 1 child ticket file, got %v", childFiles)
	}
	staleFile := filepath.Join(dir, ticketsSubdir, childFiles[0])

	// Kill child with SIGKILL (ungraceful, cannot run Release).
	if err := cmd.Process.Signal(syscall.SIGKILL); err != nil {
		t.Fatal(err)
	}
	_ = cmd.Wait()

	// File is still on disk immediately after SIGKILL.
	if _, err := os.Stat(staleFile); err != nil {
		t.Fatalf("expected stale file to remain until reaped: %v", err)
	}
	// Read-only Inspect already sees it is dead without deleting it.
	snap, err = Inspect(dir)
	if err != nil || snap.ActiveChecks != 0 || snap.ReservedRamMiB != 0 {
		t.Fatalf("Inspect after SIGKILL: %+v err=%v", snap, err)
	}
	if _, err := os.Stat(staleFile); err != nil {
		t.Fatalf("Inspect deleted stale file: %v", err)
	}

	// Conflicting acquire succeeds immediately on first try (queued == 0) and reaps stale file.
	l, waited, f := AcquireCheck(ctx, dir, 1000, time.Second)
	if f != nil || waited != 0 {
		t.Fatalf("expected immediate acquire after SIGKILL: waited=%v f=%+v", waited, f)
	}
	defer l.Release()
	if _, err := os.Stat(staleFile); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("expected stale ticket %s to be reaped, stat err=%v", staleFile, err)
	}

	// Also verify SIGKILL of a child holding an exclusive ticket.
	if err := l.Release(); err != nil {
		t.Fatal(err)
	}
	ecmd, line := spawnHelper(t, dir, "hold-exec")
	if line != "READY" {
		t.Fatalf("unexpected exec helper output: %q", line)
	}
	if snap, err := Inspect(dir); err != nil || !snap.ExclusiveActive {
		t.Fatalf("expected ExclusiveActive true, got %+v err=%v", snap, err)
	}
	if err := ecmd.Process.Signal(syscall.SIGKILL); err != nil {
		t.Fatal(err)
	}
	_ = ecmd.Wait()
	l2, waited, f := AcquireCheck(ctx, dir, 500, time.Second)
	if f != nil || waited != 0 {
		t.Fatalf("expected immediate acquire after exec SIGKILL: waited=%v f=%+v", waited, f)
	}
	_ = l2.Release()
}

func TestCloseOnExecPreventsGrandchildLeak(t *testing.T) {
	clearLimitEnv(t)
	dir := t.TempDir()
	writeLimits(t, dir, `{"max_total_ram_mib": 1000}`)

	// Check FD_CLOEXEC flag directly on an acquired lease.
	l, _, f := AcquireCheck(context.Background(), dir, 100, 0)
	if f != nil {
		t.Fatalf("acquire: %+v", f)
	}
	flags, _, errno := syscall.Syscall(syscall.SYS_FCNTL, l.file.Fd(), syscall.F_GETFD, 0)
	if errno != 0 {
		_ = l.Release()
		t.Fatalf("fcntl F_GETFD failed: %v", errno)
	}
	if flags&syscall.FD_CLOEXEC == 0 {
		_ = l.Release()
		t.Fatalf("expected FD_CLOEXEC bit set on ticket FD, flags=%#x", flags)
	}
	_ = l.Release()

	// Cross-process test: parent spawns sleeping grandchild while holding lease
	// and exits WITHOUT releasing (leaving check-*.lock on disk). The grandchild
	// stays alive and MUST NOT hold the ticket flock because the FD has O_CLOEXEC.
	cmd, line := spawnHelper(t, dir, "cloexec-parent")
	if !strings.HasPrefix(line, "GRANDCHILD ") {
		t.Fatalf("unexpected line: %q", line)
	}
	gcPID, err := strconv.Atoi(strings.TrimPrefix(line, "GRANDCHILD "))
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = syscall.Kill(gcPID, syscall.SIGKILL) })
	if err := cmd.Wait(); err != nil {
		t.Fatalf("cloexec-parent exited with error: %v", err)
	}
	if err := syscall.Kill(gcPID, 0); err != nil {
		t.Fatalf("expected grandchild pid %d to still be running: %v", gcPID, err)
	}
	left := listTicketNames(t, dir)
	if len(left) != 1 || !strings.HasPrefix(left[0], "check-") {
		t.Fatalf("expected parent ticket file left on disk to test reap, got %v", left)
	}
	snap, err := Inspect(dir)
	if err != nil || snap.ActiveChecks != 0 || snap.ReservedRamMiB != 0 {
		t.Fatalf("grandchild kept flock alive! snap=%+v err=%v", snap, err)
	}

	// Conflicting full-budget check must succeed immediately (queued == 0) and reap the parent's ticket.
	l2, waited, f := AcquireCheck(context.Background(), dir, 1000, time.Second)
	if f != nil || waited != 0 {
		t.Fatalf("grandchild appears to have inherited lock: waited=%v f=%+v", waited, f)
	}
	_ = l2.Release()
	if rem := listTicketNames(t, dir); len(rem) != 0 {
		t.Fatalf("expected 0 leftover tickets after reap+release, got %v", rem)
	}
}

func TestStaleTmpReapedAndSymlinkRejected(t *testing.T) {
	clearLimitEnv(t)
	dir := t.TempDir()
	tdir := filepath.Join(dir, ticketsSubdir)
	if err := os.MkdirAll(tdir, 0o700); err != nil {
		t.Fatal(err)
	}
	staleTmp := filepath.Join(tdir, ".tmp-00000000000000000001-0001-00000001-deadbeef.lock")
	if err := os.WriteFile(staleTmp, []byte("partial"), 0o600); err != nil {
		t.Fatal(err)
	}
	l, w, f := AcquireCheck(context.Background(), dir, 10, 0)
	if f != nil || w != 0 {
		t.Fatalf("acquire with stale tmp: w=%v f=%+v", w, f)
	}
	_ = l.Release()
	if _, err := os.Stat(staleTmp); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("expected stale .tmp file to be reaped, err=%v", err)
	}

	// Unrelated files outside ticket naming are ignored.
	note := filepath.Join(tdir, "README.txt")
	if err := os.WriteFile(note, []byte("ok"), 0o600); err != nil {
		t.Fatal(err)
	}
	if _, err := Inspect(dir); err != nil {
		t.Fatalf("Inspect failed with unrelated file: %v", err)
	}

	// Symlink masquerading as a ticket must be rejected (O_NOFOLLOW).
	badLink := filepath.Join(tdir, "check-symlink.lock")
	if err := os.Symlink(note, badLink); err != nil {
		t.Fatal(err)
	}
	if _, err := Inspect(dir); err == nil {
		t.Fatal("expected Inspect to reject symlinked ticket")
	}
	_ = os.Remove(badLink)

	// Releasing after tickets/ was deleted externally must return nil without recreating.
	l2, _, f := AcquireCheck(context.Background(), dir, 10, 0)
	if f != nil {
		t.Fatalf("acquire l2: %+v", f)
	}
	if err := os.RemoveAll(tdir); err != nil {
		t.Fatal(err)
	}
	if err := l2.Release(); err != nil {
		t.Fatalf("release after dir deletion: %v", err)
	}
	if _, err := os.Stat(tdir); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("Release must not recreate deleted tickets dir: %v", err)
	}
}

func TestCorruptLiveTicketFailsClosed(t *testing.T) {
	clearLimitEnv(t)
	dir := t.TempDir()
	writeLimits(t, dir, `{"max_total_ram_mib": 1000}`)
	tdir := filepath.Join(dir, ticketsSubdir)
	if err := os.MkdirAll(tdir, 0o700); err != nil {
		t.Fatal(err)
	}
	corruptPath := filepath.Join(tdir, "check-corrupt.lock")
	cf, err := openNoFollow(corruptPath, modeCreateExcl)
	if err != nil {
		t.Fatal(err)
	}
	defer func() {
		_ = os.Remove(corruptPath)
		_ = cf.Close()
	}()
	if _, err := flockOp(cf, true, false); err != nil {
		t.Fatal(err)
	}
	if _, err := cf.Write([]byte("{not-json")); err != nil {
		t.Fatal(err)
	}
	if _, _, f := AcquireCheck(context.Background(), dir, 100, time.Second); f == nil || f.Kind != abstract.ErrOther {
		t.Fatalf("expected ErrOther on corrupt live ticket, got %+v", f)
	}
	if _, err := Inspect(dir); err == nil {
		t.Fatal("expected Inspect error on corrupt live ticket")
	}
}

func TestConcurrentInvariantsStress(t *testing.T) {
	clearLimitEnv(t)
	dir := t.TempDir()
	writeLimits(t, dir, `{"max_total_ram_mib": 1000, "max_concurrent_checks": 3}`)
	ctx := context.Background()

	var (
		activeChecks atomic.Int64
		activeRAM    atomic.Int64
		activeExecs  atomic.Int64
		errMu        sync.Mutex
		errs         []string
	)
	recordErr := func(format string, a ...any) {
		errMu.Lock()
		errs = append(errs, fmt.Sprintf(format, a...))
		errMu.Unlock()
	}

	var wg sync.WaitGroup
	claims := []abstract.MiB{200, 300, 400, 250, 350, 150, 400, 300}
	for _, claim := range claims {
		claim := claim
		wg.Add(1)
		go func() {
			defer wg.Done()
			for range 2 {
				l, _, f := AcquireCheck(ctx, dir, claim, 10*time.Second)
				if f != nil {
					recordErr("check %d failed: %+v", claim, f)
					return
				}
				cc := activeChecks.Add(1)
				rm := activeRAM.Add(int64(claim))
				ex := activeExecs.Load()
				if ex > 0 {
					recordErr("check ran concurrently with exclusive lock (ex=%d)", ex)
				}
				if cc > 3 {
					recordErr("activeChecks %d > 3", cc)
				}
				if rm > 1000 {
					recordErr("activeRAM %d > 1000", rm)
				}
				time.Sleep(10 * time.Millisecond)
				activeRAM.Add(-int64(claim))
				activeChecks.Add(-1)
				if err := l.Release(); err != nil {
					recordErr("release check: %v", err)
				}
			}
		}()
	}
	for range 2 {
		wg.Add(1)
		go func() {
			defer wg.Done()
			l, _, f := AcquireExclusive(ctx, dir, 10*time.Second)
			if f != nil {
				recordErr("exec failed: %+v", f)
				return
			}
			ex := activeExecs.Add(1)
			if ex != 1 {
				recordErr("activeExecs %d != 1", ex)
			}
			if cc := activeChecks.Load(); cc != 0 {
				recordErr("exec ran while %d checks active", cc)
			}
			time.Sleep(15 * time.Millisecond)
			activeExecs.Add(-1)
			if err := l.Release(); err != nil {
				recordErr("release exec: %v", err)
			}
		}()
	}
	wg.Wait()
	if len(errs) > 0 {
		t.Fatalf("invariant violations:\n%s", strings.Join(errs, "\n"))
	}
	if rem := listTicketNames(t, dir); len(rem) != 0 {
		t.Fatalf("leftover ticket files after stress: %v", rem)
	}
}

func TestSIGKILLQueuedExclusiveWaiterReaped(t *testing.T) {
	clearLimitEnv(t)
	dir := t.TempDir()
	writeLimits(t, dir, `{"max_total_ram_mib": 1000}`)
	ctx := context.Background()

	c1, _, f := AcquireCheck(ctx, dir, 200, 0)
	if f != nil {
		t.Fatalf("c1: %+v", f)
	}
	defer c1.Release()

	wcmd, line := spawnHelper(t, dir, "wait-exec")
	if line != "WAITSTART" {
		t.Fatalf("unexpected waiter output: %q", line)
	}
	waitForPrefix(t, dir, "exec-wait-", 5*time.Second)

	// While child waiter is alive, another check MUST NOT cut ahead of exec-wait-.
	if l, _, f := AcquireCheck(ctx, dir, 100, 60*time.Millisecond); f == nil || f.Kind != abstract.ErrQueueTimedOut {
		if l != nil {
			_ = l.Release()
		}
		t.Fatalf("expected check blocked behind live exec-wait, got %+v", f)
	}

	// SIGKILL the queued exclusive waiter.
	if err := wcmd.Process.Signal(syscall.SIGKILL); err != nil {
		t.Fatal(err)
	}
	_ = wcmd.Wait()

	// New check now acquires IMMEDIATELY (queued == 0) and reaps the dead exec-wait-*.lock.
	c2, waited, f := AcquireCheck(ctx, dir, 100, time.Second)
	if f != nil || waited != 0 {
		t.Fatalf("expected immediate check after SIGKILL of exec waiter: waited=%v f=%+v", waited, f)
	}
	_ = c2.Release()
	for _, n := range listTicketNames(t, dir) {
		if strings.HasPrefix(n, "exec-wait-") {
			t.Fatalf("dead exec-wait ticket was not reaped: %s", n)
		}
	}
}

func TestBoundaryRAMAndUnlimitedConcurrency(t *testing.T) {
	clearLimitEnv(t)
	ctx := context.Background()

	// Exact RAM boundary: 400 + 400 + 200 == 1000 allowed, +1 blocked.
	dir := t.TempDir()
	writeLimits(t, dir, `{"max_total_ram_mib": 1000}`)
	l1, _, f := AcquireCheck(ctx, dir, 400, 0)
	if f != nil {
		t.Fatalf("l1: %+v", f)
	}
	defer l1.Release()
	l2, _, f := AcquireCheck(ctx, dir, 400, 0)
	if f != nil {
		t.Fatalf("l2: %+v", f)
	}
	defer l2.Release()
	l3, w3, f := AcquireCheck(ctx, dir, 200, 0)
	if f != nil || w3 != 0 {
		t.Fatalf("l3: w=%v f=%+v", w3, f)
	}
	defer l3.Release()
	snap, err := Inspect(dir)
	if err != nil || snap.ActiveChecks != 3 || snap.ReservedRamMiB != 1000 {
		t.Fatalf("snap at exact cap: %+v err=%v", snap, err)
	}
	if l4, _, f := AcquireCheck(ctx, dir, 1, 60*time.Millisecond); f == nil || f.Kind != abstract.ErrQueueTimedOut {
		if l4 != nil {
			_ = l4.Release()
		}
		t.Fatalf("expected timeout at 1000+1, got %+v", f)
	}

	// Unlimited (host.json absent, env empty): multiple zero-claim checks run concurrently.
	unlim := t.TempDir()
	var held []*Lease
	for range 4 {
		l, w, f := AcquireCheck(ctx, unlim, 0, 0)
		if f != nil || w != 0 {
			t.Fatalf("unlimited acquire failed: w=%v f=%+v", w, f)
		}
		held = append(held, l)
	}
	for _, l := range held {
		_ = l.Release()
	}
}

func TestMultipleExclusiveWaitersFIFO(t *testing.T) {
	clearLimitEnv(t)
	dir := t.TempDir()
	ctx := context.Background()

	e1, w1, f := AcquireExclusive(ctx, dir, time.Second)
	if f != nil || w1 != 0 {
		t.Fatalf("e1: w=%v f=%+v", w1, f)
	}
	var order []string
	var mu sync.Mutex
	record := func(s string) {
		mu.Lock()
		order = append(order, s)
		mu.Unlock()
	}
	e2Done := make(chan struct{})
	go func() {
		l, _, fail := AcquireExclusive(ctx, dir, 5*time.Second)
		if fail != nil {
			t.Errorf("e2: %+v", fail)
			close(e2Done)
			return
		}
		record("e2")
		time.Sleep(30 * time.Millisecond)
		_ = l.Release()
		close(e2Done)
	}()
	waitForPrefix(t, dir, "exec-wait-", 2*time.Second)

	e3Done := make(chan struct{})
	go func() {
		l, _, fail := AcquireExclusive(ctx, dir, 5*time.Second)
		if fail != nil {
			t.Errorf("e3: %+v", fail)
			close(e3Done)
			return
		}
		record("e3")
		_ = l.Release()
		close(e3Done)
	}()
	// Wait until both exec-wait-* files are registered so ordering is deterministic.
	deadline := time.Now().Add(2 * time.Second)
	for time.Now().Before(deadline) {
		n := 0
		for _, name := range listTicketNames(t, dir) {
			if strings.HasPrefix(name, "exec-wait-") {
				n++
			}
		}
		if n == 2 {
			break
		}
		time.Sleep(5 * time.Millisecond)
	}
	if err := e1.Release(); err != nil {
		t.Fatal(err)
	}
	<-e2Done
	<-e3Done
	if len(order) != 2 || order[0] != "e2" || order[1] != "e3" {
		t.Fatalf("exclusive FIFO order mismatch: got %v, want [e2 e3]", order)
	}
}

func TestLoadHostLimitsFIFOAndUnreadableUnix(t *testing.T) {
	clearLimitEnv(t)
	// FIFO host.json must reject immediately without blocking open.
	dirFIFO := t.TempDir()
	if err := syscall.Mkfifo(filepath.Join(dirFIFO, HostLimitsFile), 0o600); err != nil {
		t.Fatalf("mkfifo: %v", err)
	}
	if _, err := LoadHostLimits(dirFIFO); !errors.Is(err, ErrInvalidInput) {
		t.Fatalf("FIFO host.json: expected ErrInvalidInput, got %v", err)
	}

	if os.Geteuid() == 0 {
		return
	}
	dir := t.TempDir()
	p := filepath.Join(dir, HostLimitsFile)
	if err := os.WriteFile(p, []byte(`{"max_total_ram_mib": 512}`), 0o000); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = os.Chmod(p, 0o600) })
	_, err := LoadHostLimits(dir)
	if err == nil || errors.Is(err, ErrInvalidInput) {
		t.Fatalf("unreadable host.json must fail with non-ErrInvalidInput error, got %v", err)
	}
	if _, _, f := AcquireCheck(context.Background(), dir, 10, 0); f == nil || f.Kind != abstract.ErrOther {
		t.Fatalf("unreadable host.json must map to ErrOther, got %+v", f)
	}
}

func TestSessionSplitLocksAndExclusiveDrainNoDeadlock(t *testing.T) {
	clearLimitEnv(t)
	dir := t.TempDir()
	ctx := context.Background()
	writeLimits(t, dir, `{"max_total_ram_mib": 1024, "max_concurrent_checks": 1}`)

	// Active session consumes 0 RAM / 0 active checks in Inspect, yet blocks AcquireExclusive.
	s1, w, f := AcquireSession(ctx, dir, time.Second)
	if f != nil || w != 0 {
		t.Fatalf("AcquireSession s1: w=%v f=%+v", w, f)
	}
	defer func() { _ = s1.Release() }()
	snap, err := Inspect(dir)
	if err != nil {
		t.Fatalf("Inspect with session: %v", err)
	}
	if snap.ActiveChecks != 0 || snap.ReservedRamMiB != 0 || snap.ExclusiveActive {
		t.Fatalf("session alone must not count as active check/RAM, got %+v", snap)
	}

	// Acquire a RAM slot inside s1, then queue both a standalone AcquireCheck
	// waiter ("wait-") AND an exclusive waiter ("exec-wait-").
	slot1, w, f := s1.AcquireCheck(ctx, 1024, time.Second)
	if f != nil || w != 0 {
		t.Fatalf("s1.AcquireCheck slot1: w=%v f=%+v", w, f)
	}

	standaloneDone := make(chan *abstract.Failure, 1)
	go func() {
		l, _, sf := AcquireCheck(ctx, dir, 512, 5*time.Second)
		if l != nil {
			_ = l.Release()
		}
		standaloneDone <- sf
	}()
	waitForPrefix(t, dir, "wait-", 2*time.Second)

	exclAcquired := make(chan struct{})
	exclRelease := make(chan struct{})
	exclDone := make(chan *abstract.Failure, 1)
	go func() {
		ex, _, ef := AcquireExclusive(ctx, dir, 5*time.Second)
		if ef != nil {
			exclDone <- ef
			return
		}
		close(exclAcquired)
		<-exclRelease
		_ = ex.Release()
		exclDone <- nil
	}()
	waitForPrefix(t, dir, "exec-wait-", 2*time.Second)

	// New sessions must block while exec-wait is queued (no exclusive starvation).
	if _, _, nf := AcquireSession(ctx, dir, 60*time.Millisecond); nf == nil || nf.Kind != abstract.ErrQueueTimedOut {
		t.Fatalf("new AcquireSession must block behind exec-wait, got %+v", nf)
	}

	// Release slot1 and acquire slot2 INSIDE existing session s1. This must
	// succeed without deadlocking behind either exec-wait or the paused
	// standalone wait- ticket!
	if err := slot1.Release(); err != nil {
		t.Fatal(err)
	}
	slot2, _, f2 := s1.AcquireCheck(ctx, 1024, 2*time.Second)
	if f2 != nil {
		t.Fatalf("in-session AcquireCheck must drain without deadlocking behind exec-wait/standalone wait: %+v", f2)
	}
	select {
	case <-exclAcquired:
		t.Fatal("AcquireExclusive must not run while s1 still holds session")
	default:
	}
	if err := slot2.Release(); err != nil {
		t.Fatal(err)
	}
	if err := s1.Release(); err != nil {
		t.Fatal(err)
	}

	// Released session must reject further AcquireCheck/TryAcquireCheck calls.
	if _, _, rf := s1.AcquireCheck(ctx, 512, 0); rf == nil || rf.Kind != abstract.ErrInvalidInput {
		t.Fatalf("released session AcquireCheck: want ErrInvalidInput, got %+v", rf)
	}
	if _, rf := s1.TryAcquireCheck(ctx, 512); rf == nil || rf.Kind != abstract.ErrInvalidInput {
		t.Fatalf("released session TryAcquireCheck: want ErrInvalidInput, got %+v", rf)
	}

	// Now exclusive acquires cleanly; once released, standalone waiter finishes.
	select {
	case <-exclAcquired:
	case ef := <-exclDone:
		t.Fatalf("AcquireExclusive failed unexpectedly: %+v", ef)
	case <-time.After(3 * time.Second):
		t.Fatal("AcquireExclusive did not acquire after s1 released")
	}
	close(exclRelease)
	if ef := <-exclDone; ef != nil {
		t.Fatalf("AcquireExclusive error: %+v", ef)
	}
	if sf := <-standaloneDone; sf != nil {
		t.Fatalf("standalone AcquireCheck error after exclusive finished: %+v", sf)
	}
}

func TestSessionAndStandaloneWaitersRespectChronologicalFIFO(t *testing.T) {
	clearLimitEnv(t)
	dir := t.TempDir()
	ctx := context.Background()
	writeLimits(t, dir, `{"max_total_ram_mib": 1024, "max_concurrent_checks": 1}`)

	s, _, f := AcquireSession(ctx, dir, time.Second)
	if f != nil {
		t.Fatalf("AcquireSession: %+v", f)
	}
	defer func() { _ = s.Release() }()

	holder, _, f := s.AcquireCheck(ctx, 1024, time.Second)
	if f != nil {
		t.Fatalf("holder: %+v", f)
	}

	var mu sync.Mutex
	var order []string
	record := func(tag string) {
		mu.Lock()
		order = append(order, tag)
		mu.Unlock()
	}

	// Enqueue standalone "wait-" FIRST, then in-session "slot-wait-" SECOND.
	// Comparing by timestamp ID (not kind prefix) must grant standalone first.
	w1Done := make(chan struct{})
	go func() {
		defer close(w1Done)
		l, _, lf := AcquireCheck(ctx, dir, 1024, 5*time.Second)
		if lf != nil {
			t.Errorf("standalone waiter: %+v", lf)
			return
		}
		record("standalone")
		time.Sleep(30 * time.Millisecond)
		_ = l.Release()
	}()
	waitForPrefix(t, dir, "wait-", 2*time.Second)
	time.Sleep(5 * time.Millisecond)

	w2Done := make(chan struct{})
	go func() {
		defer close(w2Done)
		l, _, lf := s.AcquireCheck(ctx, 1024, 5*time.Second)
		if lf != nil {
			t.Errorf("session slot waiter: %+v", lf)
			return
		}
		record("slot")
		_ = l.Release()
	}()
	waitForPrefix(t, dir, "slot-wait-", 2*time.Second)

	if err := holder.Release(); err != nil {
		t.Fatal(err)
	}
	<-w1Done
	<-w2Done
	if len(order) != 2 || order[0] != "standalone" || order[1] != "slot" {
		t.Fatalf("cross-kind FIFO order mismatch: got %v, want [standalone slot]", order)
	}
}

func TestStaleSessionAndSlotWaitTicketsReaped(t *testing.T) {
	clearLimitEnv(t)
	dir := t.TempDir()
	ctx := context.Background()
	tdir := filepath.Join(dir, ticketsSubdir)
	if err := os.MkdirAll(tdir, 0o700); err != nil {
		t.Fatal(err)
	}
	staleSession := filepath.Join(tdir, "session-00000000000000000001-0000000001-00000001-deadbeef.lock")
	staleSlotWait := filepath.Join(tdir, "slot-wait-00000000000000000002-0000000001-00000002-deadbeef.lock")
	for _, p := range []string{staleSession, staleSlotWait} {
		if err := os.WriteFile(p, []byte("{}\n"), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	ex, w, f := AcquireExclusive(ctx, dir, time.Second)
	if f != nil || w != 0 {
		t.Fatalf("AcquireExclusive should reap stale session/slot-wait: w=%v f=%+v", w, f)
	}
	_ = ex.Release()
	for _, p := range []string{staleSession, staleSlotWait} {
		if _, err := os.Stat(p); !os.IsNotExist(err) {
			t.Fatalf("stale ticket %s was not reaped, stat err=%v", p, err)
		}
	}
}

func TestSessionConcurrencySlotIgnoresRamLimit(t *testing.T) {
	ctx := context.Background()
	dir := t.TempDir()
	t.Setenv(EnvTotalRamMiB, "")
	t.Setenv(EnvMaxConcurrent, "")
	writeLimits(t, dir, `{"max_total_ram_mib": 64, "max_concurrent_checks": 2}`)

	s, _, f := AcquireSession(ctx, dir, time.Second)
	if f != nil {
		t.Fatalf("AcquireSession: %+v", f)
	}
	defer s.Release()

	// A RAM-sized check slot above max_total_ram_mib fails fast, but
	// concurrency slots ignore the RAM limit and record a zero claim.
	if _, _, f := s.AcquireCheck(ctx, 128, time.Second); f == nil || f.Kind != abstract.ErrTotalRamExceeded {
		t.Fatalf("AcquireCheck(128) = %+v, want ErrTotalRamExceeded", f)
	}
	l1, _, f := s.AcquireConcurrencySlot(ctx, time.Second)
	if f != nil {
		t.Fatalf("AcquireConcurrencySlot 1: %+v", f)
	}
	l2, f := s.TryAcquireConcurrencySlot(ctx)
	if f != nil {
		t.Fatalf("TryAcquireConcurrencySlot 2: %+v", f)
	}
	if l1.ClaimMiB() != 0 || l2.ClaimMiB() != 0 {
		t.Fatalf("claims = %d, %d, want 0", l1.ClaimMiB(), l2.ClaimMiB())
	}
	snap, err := Inspect(dir)
	if err != nil {
		t.Fatal(err)
	}
	if snap.ActiveChecks != 2 || snap.ReservedRamMiB != 0 {
		t.Fatalf("snapshot = %+v, want 2 checks and 0 MiB", snap)
	}

	// max_concurrent_checks still applies.
	if _, f := s.TryAcquireConcurrencySlot(ctx); f == nil || f.Kind != abstract.ErrQueueTimedOut || !f.Retryable {
		t.Fatalf("third TryAcquireConcurrencySlot = %+v, want retryable ErrQueueTimedOut", f)
	}
	if _, w, f := s.AcquireConcurrencySlot(ctx, 60*time.Millisecond); f == nil || f.Kind != abstract.ErrQueueTimedOut || w < 30*time.Millisecond {
		t.Fatalf("third AcquireConcurrencySlot = (%s, %+v), want ErrQueueTimedOut after the wait", w, f)
	}

	// FIFO: a queued slot is granted when one is released.
	got := make(chan *abstract.Failure, 1)
	go func() {
		l3, _, f := s.AcquireConcurrencySlot(ctx, 2*time.Second)
		if f == nil {
			_ = l3.Release()
		}
		got <- f
	}()
	waitForPrefix(t, dir, "slot-wait-", 2*time.Second)
	_ = l1.Release()
	if f := <-got; f != nil {
		t.Fatalf("queued AcquireConcurrencySlot: %+v", f)
	}
	_ = l2.Release()

	_ = s.Release()
	if _, _, f := s.AcquireConcurrencySlot(ctx, 0); f == nil || f.Kind != abstract.ErrInvalidInput {
		t.Fatalf("released session = %+v, want ErrInvalidInput", f)
	}
}

func TestTryAcquireExclusive(t *testing.T) {
	ctx := context.Background()
	dir := t.TempDir()

	lease, f := TryAcquireExclusive(ctx, dir)
	if f != nil {
		t.Fatalf("TryAcquireExclusive on an idle cache: %+v", f)
	}
	if _, f := TryAcquireExclusive(ctx, dir); f == nil || f.Kind != abstract.ErrQueueTimedOut || !f.Retryable {
		t.Fatalf("second TryAcquireExclusive = %+v, want retryable ErrQueueTimedOut", f)
	}
	_ = lease.Release()

	s, _, f := AcquireSession(ctx, dir, time.Second)
	if f != nil {
		t.Fatalf("AcquireSession: %+v", f)
	}
	start := time.Now()
	if _, f := TryAcquireExclusive(ctx, dir); f == nil || f.Kind != abstract.ErrQueueTimedOut || !f.Retryable {
		t.Fatalf("TryAcquireExclusive with a session = %+v, want retryable ErrQueueTimedOut", f)
	}
	if time.Since(start) > time.Second {
		t.Fatal("TryAcquireExclusive waited")
	}
	if names := listTicketNames(t, dir); len(names) != 1 || !strings.HasPrefix(names[0], "session-") {
		t.Fatalf("tickets = %v, want only the session (no exec-wait left behind)", names)
	}
	_ = s.Release()

	canceled, cancel := context.WithCancel(ctx)
	cancel()
	if _, f := TryAcquireExclusive(canceled, dir); f == nil || f.Kind != abstract.ErrCanceled {
		t.Fatalf("canceled TryAcquireExclusive = %+v, want ErrCanceled", f)
	}
}

func TestSessionTryUpgradeExclusive(t *testing.T) {
	ctx := context.Background()
	dir := t.TempDir()

	// Solo session upgrades atomically to exclusive and marks session released.
	s1, _, f := AcquireSession(ctx, dir, time.Second)
	if f != nil {
		t.Fatalf("AcquireSession s1: %+v", f)
	}
	excl, f := s1.TryUpgradeExclusive(ctx)
	if f != nil || excl == nil {
		t.Fatalf("TryUpgradeExclusive solo session = (%v, %+v), want grant", excl, f)
	}
	if names := listTicketNames(t, dir); len(names) != 1 || !strings.HasPrefix(names[0], "exec-") {
		t.Fatalf("tickets after upgrade = %v, want single exec ticket", names)
	}
	if _, f := s1.TryUpgradeExclusive(ctx); f == nil || f.Kind != abstract.ErrInvalidInput {
		t.Fatalf("second upgrade on upgraded session = %+v, want ErrInvalidInput", f)
	}
	_ = s1.Release() // idempotent after upgrade
	if names := listTicketNames(t, dir); len(names) != 1 || !strings.HasPrefix(names[0], "exec-") {
		t.Fatalf("session.Release() affected upgraded exec ticket: %v", names)
	}
	_ = excl.Release()

	// Concurrent session blocks upgrade and leaves caller's session intact.
	s2, _, f := AcquireSession(ctx, dir, time.Second)
	if f != nil {
		t.Fatalf("AcquireSession s2: %+v", f)
	}
	defer func() { _ = s2.Release() }()
	s3, _, f := AcquireSession(ctx, dir, time.Second)
	if f != nil {
		t.Fatalf("AcquireSession s3: %+v", f)
	}
	if l, f := s2.TryUpgradeExclusive(ctx); l != nil || f == nil || f.Kind != abstract.ErrQueueTimedOut || !f.Retryable {
		t.Fatalf("TryUpgradeExclusive with second session = (%v, %+v), want retryable ErrQueueTimedOut", l, f)
	}
	if names := listTicketNames(t, dir); len(names) != 2 {
		t.Fatalf("expected both sessions intact after failed upgrade, got %v", names)
	}
	_ = s3.Release()

	// Standalone check blocks upgrade and leaves session intact.
	chk, _, f := AcquireCheck(ctx, dir, 0, time.Second)
	if f != nil {
		t.Fatalf("AcquireCheck: %+v", f)
	}
	if l, f := s2.TryUpgradeExclusive(ctx); l != nil || f == nil || f.Kind != abstract.ErrQueueTimedOut || !f.Retryable {
		t.Fatalf("TryUpgradeExclusive with active check = (%v, %+v), want retryable ErrQueueTimedOut", l, f)
	}
	_ = chk.Release()

	// Canceled context fails without releasing the session.
	canceled, cancel := context.WithCancel(ctx)
	cancel()
	if l, f := s2.TryUpgradeExclusive(canceled); l != nil || f == nil || f.Kind != abstract.ErrCanceled {
		t.Fatalf("canceled TryUpgradeExclusive = (%v, %+v), want ErrCanceled", l, f)
	}
	if excl2, f := s2.TryUpgradeExclusive(ctx); f != nil || excl2 == nil {
		t.Fatalf("TryUpgradeExclusive after blockers cleared = (%v, %+v), want grant", excl2, f)
	} else {
		_ = excl2.Release()
	}

	var nilSess *Session
	if l, f := nilSess.TryUpgradeExclusive(ctx); l != nil || f == nil || f.Kind != abstract.ErrInvalidInput {
		t.Fatalf("nil session TryUpgradeExclusive = (%v, %+v), want ErrInvalidInput", l, f)
	}
}

// TestJobSessionPassesQueuedExclusive checks that a session for a memrun job
// is not blocked by a queued exclusive waiter (which may itself wait on a check
// that waits for the job's RAM), but still waits for a granted exclusive lease.
func TestJobSessionPassesQueuedExclusive(t *testing.T) {
	ctx := context.Background()
	dir := t.TempDir()

	outer, _, f := AcquireSession(ctx, dir, time.Second)
	if f != nil {
		t.Fatalf("AcquireSession: %+v", f)
	}
	execDone := make(chan *abstract.Failure, 1)
	go func() {
		l, _, f := AcquireExclusive(ctx, dir, 5*time.Second)
		if f == nil {
			_ = l.Release()
		}
		execDone <- f
	}()
	waitForPrefix(t, dir, "exec-wait-", 2*time.Second)

	if _, _, f := AcquireSession(ctx, dir, 50*time.Millisecond); f == nil || f.Kind != abstract.ErrQueueTimedOut {
		t.Fatalf("plain AcquireSession behind exec-wait = %+v, want ErrQueueTimedOut", f)
	}
	job, _, f := AcquireJobSession(ctx, dir, 50*time.Millisecond)
	if f != nil {
		t.Fatalf("AcquireJobSession behind exec-wait: %+v", f)
	}
	_ = job.Release()
	_ = outer.Release()
	if f := <-execDone; f != nil {
		t.Fatalf("queued AcquireExclusive: %+v", f)
	}

	excl, _, f := AcquireExclusive(ctx, dir, time.Second)
	if f != nil {
		t.Fatalf("AcquireExclusive: %+v", f)
	}
	defer excl.Release()
	if _, _, f := AcquireJobSession(ctx, dir, 50*time.Millisecond); f == nil || f.Kind != abstract.ErrQueueTimedOut {
		t.Fatalf("AcquireJobSession under a granted exclusive = %+v, want ErrQueueTimedOut", f)
	}
}

func TestOpenNoFollowRejectsFIFOAndClearsNonblock(t *testing.T) {
	clearLimitEnv(t)
	dir := t.TempDir()
	tdir := filepath.Join(dir, ticketsSubdir)
	if err := os.MkdirAll(tdir, 0o700); err != nil {
		t.Fatal(err)
	}

	// FIFO masquerading as a ticket file must fail immediately without blocking.
	fifoTicket := filepath.Join(tdir, "check-fifo.lock")
	if err := syscall.Mkfifo(fifoTicket, 0o600); err != nil {
		t.Fatalf("mkfifo ticket: %v", err)
	}
	if _, err := openNoFollow(fifoTicket, modeRO); err == nil {
		t.Fatal("openNoFollow(modeRO) must reject FIFO")
	}
	if _, err := Inspect(dir); err == nil {
		t.Fatal("Inspect must reject FIFO ticket")
	}
	if err := os.Remove(fifoTicket); err != nil {
		t.Fatal(err)
	}

	// FIFO masquerading as checkin.lock must fail immediately without blocking.
	fifoGate := filepath.Join(tdir, gateFileName)
	if err := syscall.Mkfifo(fifoGate, 0o600); err != nil {
		t.Fatalf("mkfifo gate: %v", err)
	}
	if _, err := openNoFollow(fifoGate, modeRWCreate); err == nil {
		t.Fatal("openNoFollow(modeRWCreate) must reject FIFO")
	}
	if _, _, f := AcquireCheck(context.Background(), dir, 10, time.Second); f == nil || f.Kind != abstract.ErrOther {
		t.Fatalf("AcquireCheck on FIFO gate = %+v, want ErrOther", f)
	}
	if err := os.Remove(fifoGate); err != nil {
		t.Fatal(err)
	}

	// Directory masquerading as a ticket file must be rejected.
	dirTicket := filepath.Join(tdir, "check-dir.lock")
	if err := os.Mkdir(dirTicket, 0o700); err != nil {
		t.Fatal(err)
	}
	if _, err := openNoFollow(dirTicket, modeRO); err == nil {
		t.Fatal("openNoFollow(modeRO) must reject directory")
	}
	if err := os.Remove(dirTicket); err != nil {
		t.Fatal(err)
	}

	// Regular files opened in every mode must keep FD_CLOEXEC and clear O_NONBLOCK.
	regPath := filepath.Join(tdir, "regular.lock")
	for _, tc := range []struct {
		name string
		mode openMode
	}{
		{"modeCreateExcl", modeCreateExcl},
		{"modeRO", modeRO},
		{"modeRW", modeRW},
		{"modeRWCreate", modeRWCreate},
	} {
		f, err := openNoFollow(regPath, tc.mode)
		if err != nil {
			t.Fatalf("openNoFollow(%s): %v", tc.name, err)
		}
		rc, err := f.SyscallConn()
		if err != nil {
			_ = f.Close()
			t.Fatalf("%s SyscallConn: %v", tc.name, err)
		}
		var fdFlags, flFlags uintptr
		var fdErrno, flErrno syscall.Errno
		if err := rc.Control(func(fd uintptr) {
			fdFlags, _, fdErrno = syscall.Syscall(syscall.SYS_FCNTL, fd, syscall.F_GETFD, 0)
			flFlags, _, flErrno = syscall.Syscall(syscall.SYS_FCNTL, fd, syscall.F_GETFL, 0)
		}); err != nil {
			_ = f.Close()
			t.Fatalf("%s Control: %v", tc.name, err)
		}
		_ = f.Close()
		if fdErrno != 0 || fdFlags&syscall.FD_CLOEXEC == 0 {
			t.Fatalf("%s: expected FD_CLOEXEC set, flags=%#x errno=%v", tc.name, fdFlags, fdErrno)
		}
		if flErrno != 0 || flFlags&syscall.O_NONBLOCK != 0 {
			t.Fatalf("%s: expected O_NONBLOCK cleared, flags=%#x errno=%v", tc.name, flFlags, flErrno)
		}
	}
}

type cancelOnNthErr struct {
	context.Context
	cancel context.CancelFunc
	n      int
	calls  atomic.Int32
}

func (c *cancelOnNthErr) Err() error {
	if int(c.calls.Add(1)) >= c.n {
		c.cancel()
	}
	return c.Context.Err()
}

func TestGateLockRespectsContextDeadlineAndNeverGrantsExpired(t *testing.T) {
	clearLimitEnv(t)
	dir := t.TempDir()
	tdir := filepath.Join(dir, ticketsSubdir)
	if err := os.MkdirAll(tdir, 0o700); err != nil {
		t.Fatal(err)
	}
	gateFile, err := os.Create(filepath.Join(tdir, gateFileName))
	if err != nil {
		t.Fatal(err)
	}
	defer gateFile.Close()
	if err := syscall.Flock(int(gateFile.Fd()), syscall.LOCK_EX); err != nil {
		t.Fatal(err)
	}

	ctx, cancel := context.WithTimeout(context.Background(), 40*time.Millisecond)
	defer cancel()
	unlock := time.AfterFunc(300*time.Millisecond, func() { _ = syscall.Flock(int(gateFile.Fd()), syscall.LOCK_UN) })
	defer unlock.Stop()

	start := time.Now()
	l, waited, f := AcquireExclusive(ctx, dir, 200*time.Millisecond)
	if l != nil {
		_ = l.Release()
	}
	if l != nil || f == nil || f.Kind != abstract.ErrTimedOut || !f.Retryable || time.Since(start) >= 200*time.Millisecond {
		t.Fatalf("got lease=%v waited=%s elapsed=%s failure=%+v, want retryable ErrTimedOut under 200ms", l, waited, time.Since(start), f)
	}

	_ = syscall.Flock(int(gateFile.Fd()), syscall.LOCK_UN)
	cctx, ccancel := context.WithCancel(context.Background())
	defer ccancel()
	l2, _, f2 := AcquireExclusive(&cancelOnNthErr{Context: cctx, cancel: ccancel, n: 4}, dir, 200*time.Millisecond)
	if l2 != nil {
		_ = l2.Release()
	}
	if l2 != nil || f2 == nil || f2.Kind != abstract.ErrCanceled || len(listTicketNames(t, dir)) != 0 {
		t.Fatalf("got lease=%v failure=%+v tickets=%v, want nil/ErrCanceled/empty", l2, f2, listTicketNames(t, dir))
	}
}

func TestGateLockBoundedByTryOnceAndMaxQueueWait(t *testing.T) {
	clearLimitEnv(t)
	dir := t.TempDir()
	writeLimits(t, dir, `{"max_total_ram_mib": 1000, "max_concurrent_checks": 2}`)
	ctx := context.Background()

	sess, _, fs := AcquireSession(ctx, dir, time.Second)
	if fs != nil {
		t.Fatalf("AcquireSession: %+v", fs)
	}
	defer sess.Release()

	// Lock checkin.lock exclusively to simulate a busy/stalled gate holder.
	gatePath := filepath.Join(dir, ticketsSubdir, gateFileName)
	gateFile, err := os.OpenFile(gatePath, os.O_RDWR|os.O_CREATE, 0o600)
	if err != nil {
		t.Fatal(err)
	}
	defer gateFile.Close()
	if err := syscall.Flock(int(gateFile.Fd()), syscall.LOCK_EX); err != nil {
		t.Fatal(err)
	}
	defer syscall.Flock(int(gateFile.Fd()), syscall.LOCK_UN)

	// Try-once calls with context.Background() must fail immediately without blocking.
	for _, tc := range []struct {
		name string
		fn   func() (*Lease, *abstract.Failure)
	}{
		{"TryAcquireExclusive", func() (*Lease, *abstract.Failure) { return TryAcquireExclusive(ctx, dir) }},
		{"TryAcquireCheck", func() (*Lease, *abstract.Failure) { return sess.TryAcquireCheck(ctx, 100) }},
		{"TryAcquireConcurrencySlot", func() (*Lease, *abstract.Failure) { return sess.TryAcquireConcurrencySlot(ctx) }},
	} {
		t0 := time.Now()
		l, f := tc.fn()
		elapsed := time.Since(t0)
		if l != nil {
			_ = l.Release()
		}
		if l != nil || f == nil || f.Kind != abstract.ErrQueueTimedOut || !f.Retryable || elapsed > 100*time.Millisecond {
			t.Fatalf("%s under locked gate: lease=%v elapsed=%s f=%+v, want immediate retryable ErrQueueTimedOut", tc.name, l, elapsed, f)
		}
	}

	// Bounded MaxQueueWait with context.Background() must time out promptly when gate stays locked.
	for _, tc := range []struct {
		name string
		fn   func(time.Duration) (func() error, time.Duration, *abstract.Failure)
	}{
		{"AcquireCheck", func(w time.Duration) (func() error, time.Duration, *abstract.Failure) {
			l, d, f := AcquireCheck(ctx, dir, 100, w)
			return l.Release, d, f
		}},
		{"AcquireExclusive", func(w time.Duration) (func() error, time.Duration, *abstract.Failure) {
			l, d, f := AcquireExclusive(ctx, dir, w)
			return l.Release, d, f
		}},
		{"AcquireSession", func(w time.Duration) (func() error, time.Duration, *abstract.Failure) {
			s, d, f := AcquireSession(ctx, dir, w)
			return s.Release, d, f
		}},
		{"Session.AcquireCheck", func(w time.Duration) (func() error, time.Duration, *abstract.Failure) {
			l, d, f := sess.AcquireCheck(ctx, 100, w)
			return l.Release, d, f
		}},
		{"Session.AcquireConcurrencySlot", func(w time.Duration) (func() error, time.Duration, *abstract.Failure) {
			l, d, f := sess.AcquireConcurrencySlot(ctx, w)
			return l.Release, d, f
		}},
	} {
		t0 := time.Now()
		rel, waited, f := tc.fn(35 * time.Millisecond)
		elapsed := time.Since(t0)
		_ = rel()
		if f == nil || f.Kind != abstract.ErrQueueTimedOut || !f.Retryable || elapsed > 200*time.Millisecond || waited < 20*time.Millisecond {
			t.Fatalf("%s bounded gate wait: waited=%s elapsed=%s f=%+v, want retryable ErrQueueTimedOut ~35ms", tc.name, waited, elapsed, f)
		}
	}

	// Uncontended first probe with tiny MaxQueueWait=1ns still succeeds once gate is unlocked.
	if err := syscall.Flock(int(gateFile.Fd()), syscall.LOCK_UN); err != nil {
		t.Fatal(err)
	}
	l, w, f := AcquireCheck(ctx, dir, 100, time.Nanosecond)
	if f != nil || l == nil || w != 0 {
		if l != nil {
			_ = l.Release()
		}
		t.Fatalf("uncontended 1ns probe: lease=%v waited=%s f=%+v, want immediate grant", l, w, f)
	}
	_ = l.Release()

	// Retry under bounded MaxQueueWait: waiter is queued on attempt 0, then gate locks before retry.
	holder, _, fh := AcquireCheck(ctx, dir, 1000, 0)
	if fh != nil {
		t.Fatalf("holder: %+v", fh)
	}
	defer holder.Release()

	done := make(chan struct {
		elapsed time.Duration
		f       *abstract.Failure
	}, 1)
	go func() {
		t0 := time.Now()
		l2, _, f2 := AcquireCheck(ctx, dir, 100, 60*time.Millisecond)
		if l2 != nil {
			_ = l2.Release()
		}
		done <- struct {
			elapsed time.Duration
			f       *abstract.Failure
		}{time.Since(t0), f2}
	}()
	waitForPrefix(t, dir, "wait-", 2*time.Second)
	if err := syscall.Flock(int(gateFile.Fd()), syscall.LOCK_EX); err != nil {
		t.Fatal(err)
	}
	res := <-done
	_ = syscall.Flock(int(gateFile.Fd()), syscall.LOCK_UN)
	if res.f == nil || res.f.Kind != abstract.ErrQueueTimedOut || !res.f.Retryable || res.elapsed > 250*time.Millisecond {
		t.Fatalf("retry under locked gate: elapsed=%s f=%+v, want retryable ErrQueueTimedOut <= 250ms", res.elapsed, res.f)
	}
	for _, name := range listTicketNames(t, dir) {
		if strings.HasPrefix(name, "wait-") {
			t.Fatalf("leaked waiter ticket after bounded gate timeout: %s", name)
		}
	}
}

func TestLockedCheckTicketRequiresExplicitClaimMiB(t *testing.T) {
	clearLimitEnv(t)
	ctx := context.Background()

	// Missing and null claim_mib in locked check tickets must be rejected,
	// whereas explicit claim_mib: 0 (concurrency slot) must be accepted.
	for _, tc := range []struct {
		name    string
		payload string
		wantErr bool
	}{
		{"missing_claim_mib", `{"kind":"check","pid":1,"started_unix":1}`, true},
		{"null_claim_mib", `{"kind":"check","claim_mib":null,"pid":1,"started_unix":1}`, true},
		{"negative_claim_mib", `{"kind":"check","claim_mib":-1,"pid":1,"started_unix":1}`, true},
		{"explicit_zero_claim_mib", `{"kind":"check","claim_mib":0,"pid":1,"started_unix":1}`, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			writeLimits(t, dir, `{"max_total_ram_mib": 1000, "max_concurrent_checks": 2}`)
			tdir := filepath.Join(dir, ticketsSubdir)
			if err := os.MkdirAll(tdir, 0o700); err != nil {
				t.Fatal(err)
			}
			tp := filepath.Join(tdir, "check-00000000000000000001-0000000001-00000001-cafebabe.lock")
			f, err := openNoFollow(tp, modeCreateExcl)
			if err != nil {
				t.Fatal(err)
			}
			defer func() {
				_ = os.Remove(tp)
				_ = f.Close()
			}()
			if _, err := flockOp(f, true, false); err != nil {
				t.Fatal(err)
			}
			if _, err := f.Write([]byte(tc.payload + "\n")); err != nil {
				t.Fatal(err)
			}

			snap, iErr := Inspect(dir)
			l, _, af := AcquireCheck(ctx, dir, 100, time.Second)
			if l != nil {
				_ = l.Release()
			}
			if tc.wantErr {
				if iErr == nil {
					t.Fatalf("Inspect accepted malformed ticket %s: %+v", tc.payload, snap)
				}
				if af == nil || af.Kind != abstract.ErrOther {
					t.Fatalf("AcquireCheck accepted malformed ticket %s: %+v", tc.payload, af)
				}
				return
			}
			if iErr != nil || snap.ActiveChecks != 1 || snap.ReservedRamMiB != 0 {
				t.Fatalf("Inspect explicit zero claim = (%+v, %v), want 1 active check / 0 MiB", snap, iErr)
			}
			if af != nil || l == nil {
				t.Fatalf("AcquireCheck alongside explicit zero claim failed: %+v", af)
			}
		})
	}
}

func TestDefaultExecRamMiBConfigAndClamping(t *testing.T) {
	dir := t.TempDir()
	t.Setenv(EnvCacheDiskMiB, "")
	t.Setenv(EnvTotalRamMiB, "")
	t.Setenv(EnvMaxConcurrent, "")
	t.Setenv(EnvDynamicRamMultiplier, "")
	t.Setenv(EnvDefaultExecRamMiB, "3072")

	cfg, err := LoadHostConfig(dir)
	if err != nil {
		t.Fatalf("LoadHostConfig env: %v", err)
	}
	if eff, err := EffectiveDefaultExecRamMiB(cfg); err != nil || cfg.DefaultExecRamMiB != 3072 || eff != 3072 {
		t.Fatalf("env default_exec_ram_mib = (%d, eff=%d, err=%v), want (3072, 3072, nil)", cfg.DefaultExecRamMiB, eff, err)
	}

	writeLimits(t, dir, `{"max_total_ram_mib": 16384, "default_exec_ram_mib": 2048}`)
	cfg, err = LoadHostConfig(dir)
	if err != nil {
		t.Fatalf("LoadHostConfig host.json: %v", err)
	}
	if eff, err := EffectiveDefaultExecRamMiB(cfg); err != nil || cfg.DefaultExecRamMiB != 2048 || eff != 2048 {
		t.Fatalf("host.json default_exec_ram_mib = (%d, eff=%d, err=%v), want (2048, 2048, nil)", cfg.DefaultExecRamMiB, eff, err)
	}

	for _, tc := range []struct {
		name string
		cfg  HostConfig
		want abstract.MiB
	}{
		{"unbounded", HostConfig{}, 0},
		{"bounded_default_4096", HostConfig{Limits: abstract.HostLimits{MaxTotalRamMiB: 16384}}, DefaultExecRamMiB},
		{"bounded_clamped_below_4096", HostConfig{Limits: abstract.HostLimits{MaxTotalRamMiB: 2048}}, 2048},
		{"explicit_clamped_to_total", HostConfig{Limits: abstract.HostLimits{MaxTotalRamMiB: 2048}, DefaultExecRamMiB: 8192}, 2048},
		{"explicit_under_total", HostConfig{Limits: abstract.HostLimits{MaxTotalRamMiB: 16384}, DefaultExecRamMiB: 8192}, 8192},
		{"explicit_without_total", HostConfig{DefaultExecRamMiB: 2048}, 2048},
	} {
		if got, err := EffectiveDefaultExecRamMiB(tc.cfg); err != nil || got != tc.want {
			t.Errorf("%s: EffectiveDefaultExecRamMiB = (%d, %v), want (%d, nil)", tc.name, got, err, tc.want)
		}
	}
}

func TestAcquireExecConcurrentWithCheckAndFIFONoStarvation(t *testing.T) {
	ctx := context.Background()
	dir := t.TempDir()
	writeLimits(t, dir, `{"max_total_ram_mib": 1000, "max_concurrent_checks": 1}`)

	if _, _, f := AcquireExec(ctx, dir, 0, time.Second); f == nil || f.Kind != abstract.ErrInvalidInput {
		t.Fatalf("AcquireExec(0) = %+v, want ErrInvalidInput", f)
	}
	if _, _, f := AcquireExec(ctx, dir, 1001, time.Second); f == nil || f.Kind != abstract.ErrTotalRamExceeded {
		t.Fatalf("AcquireExec(1001) = %+v, want ErrTotalRamExceeded", f)
	}

	sess, _, f := AcquireSession(ctx, dir, time.Second)
	if f != nil {
		t.Fatalf("AcquireSession: %+v", f)
	}
	defer sess.Release()

	chk, _, f := sess.AcquireCheck(ctx, 400, time.Second)
	if f != nil {
		t.Fatalf("AcquireCheck(400): %+v", f)
	}

	// Shared exec runs concurrently even when max_concurrent_checks=1 is full,
	// sharing max_total_ram_mib and appearing in Inspect.
	ex1, _, f := AcquireExec(ctx, dir, 500, time.Second)
	if f != nil {
		_ = chk.Release()
		t.Fatalf("AcquireExec(500) alongside check(400): %+v", f)
	}

	snap, err := Inspect(dir)
	if err != nil {
		t.Fatalf("Inspect: %v", err)
	}
	if snap.ActiveChecks != 1 || snap.ActiveExecs != 1 || snap.ReservedRamMiB != 900 || snap.ExclusiveActive {
		t.Fatalf("Inspect = %+v, want ActiveChecks=1 ActiveExecs=1 ReservedRamMiB=900 ExclusiveActive=false", snap)
	}

	// TryUpgradeExclusive must fail while a shared exec is active.
	if _, f := sess.TryUpgradeExclusive(ctx); f == nil || f.Kind != abstract.ErrQueueTimedOut {
		t.Fatalf("TryUpgradeExclusive with active shared exec = %+v, want ErrQueueTimedOut", f)
	}

	// Larger exec(600) queues behind active check(400)+exec(500); once check(400)
	// releases (leaving 500 used), a later small check(100) must NOT jump ahead
	// of the queued exec(600).
	order := make(chan string, 2)
	ex2Done := make(chan *abstract.Failure, 1)
	go func() {
		l, _, af := AcquireExec(ctx, dir, 600, 3*time.Second)
		if af == nil {
			order <- "exec600"
			_ = l.Release()
		}
		ex2Done <- af
	}()
	waitForPrefix(t, dir, "wait-", 2*time.Second)

	_ = chk.Release()

	chk2Done := make(chan *abstract.Failure, 1)
	go func() {
		l, _, af := AcquireCheck(ctx, dir, 100, 3*time.Second)
		if af == nil {
			order <- "check100"
			_ = l.Release()
		}
		chk2Done <- af
	}()
	time.Sleep(80 * time.Millisecond)
	select {
	case got := <-order:
		t.Fatalf("smaller check jumped ahead of queued exec: %s", got)
	default:
	}

	_ = ex1.Release()
	if af := <-ex2Done; af != nil {
		t.Fatalf("queued exec600 failed: %+v", af)
	}
	if af := <-chk2Done; af != nil {
		t.Fatalf("queued check100 failed: %+v", af)
	}
	if a, b := <-order, <-order; a != "exec600" || b != "check100" {
		t.Fatalf("FIFO order = [%s %s], want [exec600 check100]", a, b)
	}

	// Exclusive lease must wait for active shared exec to finish.
	exHold, _, f := AcquireExec(ctx, dir, 200, time.Second)
	if f != nil {
		t.Fatalf("AcquireExec(200): %+v", f)
	}
	_ = sess.Release()
	if _, f := TryAcquireExclusive(ctx, dir); f == nil || f.Kind != abstract.ErrQueueTimedOut {
		_ = exHold.Release()
		t.Fatalf("TryAcquireExclusive with active shared exec = %+v, want ErrQueueTimedOut", f)
	}
	_ = exHold.Release()
	excl, f := TryAcquireExclusive(ctx, dir)
	if f != nil {
		t.Fatalf("TryAcquireExclusive after shared exec release: %+v", f)
	}
	_ = excl.Release()
}

func TestAcquireJobExecAndExecSlotCoordination(t *testing.T) {
	ctx := context.Background()
	dir := t.TempDir()
	writeLimits(t, dir, `{"max_total_ram_mib": 128, "max_concurrent_checks": 1}`)

	sess, _, f := AcquireSession(ctx, dir, time.Second)
	if f != nil {
		t.Fatalf("AcquireSession: %+v", f)
	}
	defer sess.Release()

	// Queue an exclusive waiter behind the active session.
	exclDone := make(chan *abstract.Failure, 1)
	go func() {
		l, _, af := AcquireExclusive(ctx, dir, 3*time.Second)
		if l != nil {
			_ = l.Release()
		}
		exclDone <- af
	}()
	waitForPrefix(t, dir, "exec-wait-", 2*time.Second)

	// Regular AcquireExec blocks behind exec-wait, while AcquireJobExec bypasses
	// exec-wait so nested MEMRUN_JOB shared exec runs cannot deadlock.
	if _, _, f := AcquireExec(ctx, dir, 64, 50*time.Millisecond); f == nil || f.Kind != abstract.ErrQueueTimedOut {
		t.Fatalf("AcquireExec behind exec-wait = %+v, want ErrQueueTimedOut", f)
	}
	jobExec, _, f := AcquireJobExec(ctx, dir, 64, time.Second)
	if f != nil {
		t.Fatalf("AcquireJobExec behind exec-wait: %+v", f)
	}
	_ = jobExec.Release()

	// Zero-RAM AcquireExecSlot also waits behind exec-wait, then runs concurrently
	// with full max_total_ram_mib once exec-wait clears.
	if _, f := TryAcquireExecSlot(ctx, dir); f == nil || f.Kind != abstract.ErrQueueTimedOut {
		t.Fatalf("TryAcquireExecSlot behind exec-wait = %+v, want ErrQueueTimedOut", f)
	}
	_ = sess.Release()
	if af := <-exclDone; af != nil {
		t.Fatalf("queued exclusive failed: %+v", af)
	}

	fullChk, _, f := AcquireCheck(ctx, dir, 128, time.Second)
	if f != nil {
		t.Fatalf("AcquireCheck(128): %+v", f)
	}
	defer fullChk.Release()
	slot, _, f := AcquireExecSlot(ctx, dir, time.Second)
	if f != nil {
		t.Fatalf("AcquireExecSlot alongside full check: %+v", f)
	}
	defer slot.Release()
	snap, err := Inspect(dir)
	if err != nil || snap.ActiveChecks != 1 || snap.ActiveExecs != 1 || snap.ReservedRamMiB != 128 {
		t.Fatalf("Inspect = (%+v, %v), want ActiveChecks=1 ActiveExecs=1 ReservedRamMiB=128", snap, err)
	}
}
