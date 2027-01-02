package check

import (
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync/atomic"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/procutil"
)

func TestModuleTimeoutWithDetachedOutputPipes(t *testing.T) {
	if _, err := exec.LookPath("setsid"); err != nil {
		t.Skip("setsid unavailable")
	}
	proj, cache, env := makeFakeProject(t, map[string]string{"Demo/A.lean": "def a := 1\n"})
	bin := filepath.Join(proj, "worker")
	script := `#!/bin/sh
setsid -f sh -c '
  echo detached > detached
  i=0
  while test -f worker && test $i -lt 100; do
    sleep 0.05
    i=$((i + 1))
  done
  echo done > done
' 3>&- </dev/null || exit 1
echo ready > ready
exec sleep 30
`
	if err := os.WriteFile(bin, []byte(script), 0700); err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithTimeout(t.Context(), 15*time.Second)
	defer cancel()
	var firedAt atomic.Int64
	res := Check(ctx,
		abstract.Config{ProjectDir: abstract.DirPath(proj), CacheDir: abstract.DirPath(cache)},
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, ModuleTimeout: 50 * time.Millisecond, SkipReverseDeps: true},
		WithBaseEnv(env), withWorkerBinary(bin), withTimeoutAfterFiles(&firedAt, filepath.Join(proj, "ready"), filepath.Join(proj, "detached")),
	)
	elapsed := time.Since(time.Unix(0, firedAt.Load()))
	if err := os.Remove(bin); err != nil {
		t.Fatal(err)
	}
	if firedAt.Load() == 0 || res.Failure == nil || res.Failure.Kind != abstract.ErrTimedOut {
		t.Fatalf("expected module timeout after detached child started, got %+v", res)
	}
	if !waitForFiles(ctx, nil, filepath.Join(proj, "done")) {
		t.Fatal("detached process did not finish")
	}
	if elapsed > 2*time.Second {
		t.Fatalf("worker output pipes delayed timeout by %s", elapsed)
	}
}

func TestWorkerProcWatchCancelHoldsReapUntilKillFinishes(t *testing.T) {
	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()

	// Start a worker subprocess that ignores stdin and exits as soon as its stdin closes.
	cmd := exec.Command("sh", "-c", "cat >/dev/null")
	procutil.ConfigureChildProc(cmd)
	stdinR, stdinW, err := os.Pipe()
	if err != nil {
		t.Fatal(err)
	}
	respR, respW, err := os.Pipe()
	if err != nil {
		_ = stdinR.Close()
		_ = stdinW.Close()
		t.Fatal(err)
	}
	cmd.Stdin = stdinR
	if err := cmd.Start(); err != nil {
		_ = stdinR.Close()
		_ = stdinW.Close()
		_ = respR.Close()
		_ = respW.Close()
		t.Fatal(err)
	}
	_ = stdinR.Close()
	_ = respW.Close()

	killEntered := make(chan struct{})
	releaseKill := make(chan struct{})
	var killCount atomic.Int32
	var reapedDuringKill atomic.Bool
	origKill := workerKillPGID
	workerKillPGID = func(pgid, pid int) error {
		killCount.Add(1)
		close(killEntered)
		<-releaseKill
		return origKill(pgid, pid)
	}
	t.Cleanup(func() { workerKillPGID = origKill })

	p := &workerProc{
		ctx:             ctx,
		runCtx:          ctx,
		pid:             cmd.Process.Pid,
		pgid:            procutil.ChildPGID(cmd.Process.Pid),
		procDone:        make(chan struct{}),
		monExited:       make(chan struct{}),
		respR:           respR,
		stdinW:          stdinW,
		stopCancelWatch: make(chan struct{}),
		cancelWatchDone: make(chan struct{}),
	}
	p.mon = startMemWatchdog(p.pid, p.pgid, 0, time.Hour, func(int, int) int64 { return 0 }, origKill, p.monExited)

	// Force sendControlAndClose in watchCancel to fail so watchCancel calls killTree immediately.
	p.closeStdin()
	go func() {
		_ = procutil.WaitAndSweep(cmd, p.pid, p.pgid, func() {
			close(p.monExited)
			_, _ = p.mon.stop(false)
			p.reapMu.Lock()
			p.reaping = true
			p.reapMu.Unlock()
		})
		close(p.procDone)
	}()
	go p.watchCancel()

	// Cancel before WaitAndSweep completes; WaitAndSweep MUST block before reaping
	// until watchCancel's killTree releases reapMu.
	cancel()
	select {
	case <-killEntered:
	case <-p.procDone:
		// Child exited and WaitAndSweep set reaping=true before watchCancel called killTree.
		// Verify watchCancel did not invoke killPGID on the reaped PID.
		close(releaseKill)
		<-p.cancelWatchDone
		p.closeResp()
		if got := killCount.Load(); got != 0 {
			t.Fatalf("watchCancel invoked killPGID %d times after reaping started", got)
		}
		return
	case <-time.After(3 * time.Second):
		close(releaseKill)
		t.Fatal("timed out waiting for watchCancel kill or procDone")
	}

	// While killTree is blocked, procDone must NOT close (WaitAndSweep must not reap pid).
	select {
	case <-p.procDone:
		reapedDuringKill.Store(true)
	case <-time.After(80 * time.Millisecond):
	}
	close(releaseKill)
	<-p.cancelWatchDone
	<-p.procDone
	p.closeResp()

	if reapedDuringKill.Load() {
		t.Fatal("worker PID was reaped while watchCancel killTree was still in progress")
	}

	// Subsequent killTree after reap must be a no-op.
	before := killCount.Load()
	p.killTree()
	if got := killCount.Load(); got != before {
		t.Fatalf("killTree after reap invoked killPGID (%d -> %d)", before, got)
	}
}

func TestEffectiveWorkerBuildTimeout(t *testing.T) {
	if got := effectiveWorkerBuildTimeout(workerRunSpec{}); got != defaultWorkerBuildTimeout {
		t.Fatalf("default = %s, want %s", got, defaultWorkerBuildTimeout)
	}
	if got := effectiveWorkerBuildTimeout(workerRunSpec{Timeout: 5 * time.Second}); got != defaultWorkerBuildTimeout {
		t.Fatalf("short ModuleTimeout = %s, want %s", got, defaultWorkerBuildTimeout)
	}
	if got := effectiveWorkerBuildTimeout(workerRunSpec{Timeout: 10 * time.Minute}); got != 10*time.Minute {
		t.Fatalf("long ModuleTimeout = %s, want 10m", got)
	}
	if got := effectiveWorkerBuildTimeout(workerRunSpec{Timeout: 10 * time.Minute, BuildTimeout: 250 * time.Millisecond}); got != 250*time.Millisecond {
		t.Fatalf("explicit BuildTimeout = %s, want 250ms", got)
	}
}

func TestColdWorkerBuildTimesOutCleanly(t *testing.T) {
	proj, cache, env := makeFakeProject(t, map[string]string{"Demo/A.lean": "def a := 1\n"})
	leanBin := filepath.Join(filepath.Dir(proj), "elan", "toolchains", "leanprover--lean4---v4.99.0-test", "bin", "lean")
	if err := os.WriteFile(leanBin, []byte("#!/bin/sh\nexec sleep 30\n"), 0o755); err != nil {
		t.Fatal(err)
	}

	start := time.Now()
	res := Check(context.Background(),
		abstract.Config{ProjectDir: abstract.DirPath(proj), CacheDir: abstract.DirPath(cache)},
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, SkipReverseDeps: true},
		WithBaseEnv(env),
		withWorkerBuildTimeout(150*time.Millisecond),
	)
	elapsed := time.Since(start)
	if res.Passed || res.Failure == nil || res.Failure.Kind != abstract.ErrTimedOut || !res.Failure.Retryable {
		t.Fatalf("expected retryable ErrTimedOut on hung cold worker build, got %+v", res)
	}
	if !strings.Contains(res.Failure.Message, "worker binary build") {
		t.Fatalf("expected worker binary build timeout message, got %q", res.Failure.Message)
	}
	if elapsed > 4*time.Second {
		t.Fatalf("cold worker build timeout took %s, want prompt cancellation", elapsed)
	}
}

func TestShortModuleTimeoutDoesNotAbortColdWorkerBuild(t *testing.T) {
	proj, cache, env := makeFakeProject(t, map[string]string{"Demo/A.lean": "def a := 1\n"})
	fakeWorker := makeFakeWorker(t, fakeWorkerSpec{})
	tcBinDir := filepath.Join(filepath.Dir(proj), "elan", "toolchains", "leanprover--lean4---v4.99.0-test", "bin")

	leanScript := `#!/bin/sh
out_c=""
src=""
while [ $# -gt 0 ]; do
  case "$1" in
    -c) out_c="$2"; shift 2 ;;
    -o) touch "$2"; shift 2 ;;
    *) src="$1"; shift ;;
  esac
done
case "$src" in
  */Crypto.lean) sleep 0.65 ;;
esac
[ -n "$out_c" ] && touch "$out_c"
exit 0
`
	leancScript := fmt.Sprintf(`#!/bin/sh
compile=0
out=""
while [ $# -gt 0 ]; do
  case "$1" in
    -c) compile=1; shift ;;
    -o) out="$2"; shift 2 ;;
    *) shift ;;
  esac
done
if [ "$compile" -eq 1 ]; then
  touch "$out"
else
  printf '#!/bin/sh\nexec %%s "$@"\n' %q > "$out"
  chmod 0755 "$out"
fi
exit 0
`, fakeWorker)
	if err := os.WriteFile(filepath.Join(tcBinDir, "lean"), []byte(leanScript), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(tcBinDir, "leanc"), []byte(leancScript), 0o755); err != nil {
		t.Fatal(err)
	}

	res := Check(context.Background(),
		abstract.Config{ProjectDir: abstract.DirPath(proj), CacheDir: abstract.DirPath(cache)},
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, ModuleTimeout: 500 * time.Millisecond, SkipReverseDeps: true},
		WithBaseEnv(env),
		withWorkerBuildTimeout(5*time.Second),
	)
	if !res.Passed || res.Failure != nil || len(res.Modules) != 1 || !res.Modules[0].Passed {
		t.Fatalf("expected cold worker build exceeding 500ms ModuleTimeout to succeed under build timeout, got failure=%+v res=%+v", res.Failure, res)
	}
}
