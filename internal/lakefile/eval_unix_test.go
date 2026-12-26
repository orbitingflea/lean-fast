//go:build unix

package lakefile

import (
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"syscall"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

func isProcStatRunning(stat string) bool {
	closeP := strings.LastIndexByte(stat, ')')
	if closeP <= 0 || closeP+2 >= len(stat) {
		return true
	}
	fields := strings.Fields(stat[closeP+1:])
	if len(fields) == 0 {
		return true
	}
	return fields[0] != "Z" && fields[0] != "X" && fields[0] != "x"
}

func isPIDRunning(pid int) bool {
	if err := syscall.Kill(pid, 0); errors.Is(err, syscall.ESRCH) {
		return false
	}
	if runtime.GOOS == "linux" {
		data, err := os.ReadFile(fmt.Sprintf("/proc/%d/stat", pid))
		if err != nil {
			if errors.Is(err, os.ErrNotExist) || errors.Is(err, syscall.ESRCH) {
				return false
			}
			return true
		}
		return isProcStatRunning(string(data))
	}
	out, err := exec.Command("ps", "-o", "state=", "-p", strconv.Itoa(pid)).Output()
	if err != nil {
		return !errors.Is(syscall.Kill(pid, 0), syscall.ESRCH)
	}
	state := strings.TrimSpace(string(out))
	if state == "" {
		return false
	}
	return !strings.HasPrefix(state, "Z") && !strings.HasPrefix(state, "X")
}

func waitPIDDead(t *testing.T, pid int, timeout time.Duration) {
	t.Helper()
	deadline := time.Now().Add(timeout)
	for time.Now().Before(deadline) {
		if !isPIDRunning(pid) {
			return
		}
		time.Sleep(20 * time.Millisecond)
	}
	if !isPIDRunning(pid) {
		return
	}
	t.Fatalf("grandchild pid %d still alive after %s", pid, timeout)
}

func TestIsProcStatRunning(t *testing.T) {
	cases := []struct {
		name string
		stat string
		want bool
	}{
		{name: "sleeping", stat: "123 (sleep) S 1 2 3", want: true},
		{name: "zombie", stat: "123 (sleep) Z 1 2 3", want: false},
		{name: "dead_upper", stat: "123 (sleep) X 1 2 3", want: false},
		{name: "dead_lower", stat: "123 (sleep) x 1 2 3", want: false},
		{name: "comm_with_parens_zombie", stat: "123 (a (b) c) Z 1 2 3", want: false},
		{name: "comm_with_parens_running", stat: "123 (a (b) c) R 1 2 3", want: true},
	}
	for _, tc := range cases {
		if got := isProcStatRunning(tc.stat); got != tc.want {
			t.Errorf("%s: isProcStatRunning(%q) = %v, want %v", tc.name, tc.stat, got, tc.want)
		}
	}
}

func TestWaitPIDDeadTreatsZombieAsDead(t *testing.T) {
	cmd := exec.Command("/bin/sh", "-c", "exit 0")
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	reaped := false
	t.Cleanup(func() {
		if !reaped {
			_ = cmd.Wait()
		}
	})
	waitPIDDead(t, cmd.Process.Pid, 2*time.Second)
	reaped = true
	if err := cmd.Wait(); err != nil {
		t.Fatalf("expected unreaped zombie child to reap cleanly: %v", err)
	}
}

func TestEvalViaLeanProcessGroupTeardownAndPreReap(t *testing.T) {
	t.Run("sweeps leaked grandchild holding stdout on exit and runs finish pre-reap", func(t *testing.T) {
		proj := t.TempDir()
		lakePath := filepath.Join(proj, "lakefile.lean")
		if err := os.WriteFile(lakePath, []byte("import Lake\n-- pg teardown\n"), 0o600); err != nil {
			t.Fatal(err)
		}
		pidFile := filepath.Join(t.TempDir(), "grandchild.pid")
		var finishSawProcStat bool
		var trackedPID, trackedPGID int
		hooks := &EvalHooks{
			WrapCommand: func(bin string, args, env []string) (string, []string, []string) {
				script := fmt.Sprintf(`sleep 30 &
echo $! > '%s'
printf 'LF_LAKEVAL_JSON={"pkg_name":"pgtest"}\n'
exit 0`, pidFile)
				return "/bin/sh", []string{"-c", script}, env
			},
			TrackProcess: func(pid, pgid int, _ string) func() error {
				trackedPID = pid
				trackedPGID = pgid
				return func() error {
					if runtime.GOOS == "linux" {
						_, err := os.Stat(fmt.Sprintf("/proc/%d/stat", pid))
						finishSawProcStat = err == nil
					}
					return nil
				}
			},
		}

		start := time.Now()
		cfg, err := evalViaLean(context.Background(), toolchain.Toolchain{}, proj, lakePath, nil, hooks)
		elapsed := time.Since(start)
		if err != nil {
			t.Fatalf("evalViaLean failed: %v", err)
		}
		if cfg.PkgName != "pgtest" {
			t.Fatalf("PkgName = %q, want pgtest", cfg.PkgName)
		}
		if trackedPID <= 0 || trackedPGID != trackedPID {
			t.Fatalf("tracked pid=%d pgid=%d, want equal > 0", trackedPID, trackedPGID)
		}
		if elapsed > 5*time.Second {
			t.Fatalf("evalViaLean hung waiting on grandchild pipe (took %s)", elapsed)
		}
		if runtime.GOOS == "linux" && !finishSawProcStat {
			t.Fatalf("expected TrackProcess finish() to run before reaping leader pid %d", trackedPID)
		}

		rawPID, err := os.ReadFile(pidFile)
		if err != nil {
			t.Fatalf("read grandchild pid: %v", err)
		}
		gcPID, err := strconv.Atoi(strings.TrimSpace(string(rawPID)))
		if err != nil || gcPID <= 0 {
			t.Fatalf("invalid grandchild pid %q: %v", string(rawPID), err)
		}
		waitPIDDead(t, gcPID, 2*time.Second)
	})

	t.Run("context cancel kills process group including grandchild", func(t *testing.T) {
		proj := t.TempDir()
		lakePath := filepath.Join(proj, "lakefile.lean")
		if err := os.WriteFile(lakePath, []byte("import Lake\n-- pg cancel\n"), 0o600); err != nil {
			t.Fatal(err)
		}
		pidFile := filepath.Join(t.TempDir(), "grandchild.pid")
		readyFile := filepath.Join(t.TempDir(), "ready")
		ctx, cancel := context.WithCancel(context.Background())
		defer cancel()

		go func() {
			deadline := time.Now().Add(5 * time.Second)
			for time.Now().Before(deadline) {
				if _, err := os.Stat(readyFile); err == nil {
					cancel()
					return
				}
				time.Sleep(10 * time.Millisecond)
			}
			cancel()
		}()

		hooks := &EvalHooks{
			WrapCommand: func(bin string, args, env []string) (string, []string, []string) {
				script := fmt.Sprintf(`sleep 30 &
echo $! > '%s'
: > '%s'
wait`, pidFile, readyFile)
				return "/bin/sh", []string{"-c", script}, env
			},
		}

		start := time.Now()
		_, err := evalViaLean(ctx, toolchain.Toolchain{}, proj, lakePath, nil, hooks)
		elapsed := time.Since(start)
		if err == nil {
			t.Fatal("expected canceled evalViaLean to fail")
		}
		if elapsed > 5*time.Second {
			t.Fatalf("canceled evalViaLean took too long (%s)", elapsed)
		}

		rawPID, err := os.ReadFile(pidFile)
		if err != nil {
			t.Fatalf("read grandchild pid: %v", err)
		}
		gcPID, err := strconv.Atoi(strings.TrimSpace(string(rawPID)))
		if err != nil || gcPID <= 0 {
			t.Fatalf("invalid grandchild pid %q: %v", string(rawPID), err)
		}
		waitPIDDead(t, gcPID, 2*time.Second)
	})
}
