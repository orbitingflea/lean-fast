//go:build unix

package runner

import (
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"sync"
	"sync/atomic"
	"syscall"

	"github.com/orbitingflea/lean-fast/abstract"
)

const accessExecBit uint32 = 1 // POSIX X_OK

func checkExecutablePerm(path string, info os.FileInfo) error {
	if info.Mode().Perm()&0o111 == 0 {
		return os.ErrPermission
	}
	return syscall.Access(path, accessExecBit)
}

func isNotDirErr(err error) bool {
	return errors.Is(err, syscall.ENOTDIR)
}

func classifyStartErr(err error) (code int, kind abstract.ErrorKind, retryable bool) {
	if errors.Is(err, os.ErrNotExist) || errors.Is(err, syscall.ENOENT) || errors.Is(err, syscall.ENOTDIR) {
		return exitCodeNotFound, abstract.ErrInvalidInput, false
	}
	if errors.Is(err, os.ErrPermission) || errors.Is(err, syscall.EACCES) || errors.Is(err, syscall.ENOEXEC) || errors.Is(err, syscall.EISDIR) {
		return exitCodeNoExec, abstract.ErrInvalidInput, false
	}
	return exitCodeInfra, abstract.ErrOther, errors.Is(err, syscall.EAGAIN)
}

func exitCodeFromProcessState(ps *os.ProcessState) (int, bool) {
	if ps == nil {
		return 0, false
	}
	if ws, ok := ps.Sys().(syscall.WaitStatus); ok {
		if ws.Signaled() {
			return 128 + int(ws.Signal()), true
		}
		if ws.Exited() {
			return ws.ExitStatus(), true
		}
	}
	return ps.ExitCode(), true
}

func exitCodeFromWaitErr(err error) (code int, isExitErr bool) {
	if err == nil {
		return 0, false
	}
	var ee *exec.ExitError
	if !errors.As(err, &ee) {
		return exitCodeInfra, false
	}
	if c, ok := exitCodeFromProcessState(ee.ProcessState); ok {
		return c, true
	}
	return ee.ExitCode(), true
}

func killedBySIGKILL(err error, ps *os.ProcessState) bool {
	var ee *exec.ExitError
	if errors.As(err, &ee) && ee.ProcessState != nil {
		ps = ee.ProcessState
	}
	if ps == nil {
		return false
	}
	ws, ok := ps.Sys().(syscall.WaitStatus)
	return ok && ws.Signaled() && ws.Signal() == syscall.SIGKILL
}

func maxRSSBytes(ps *os.ProcessState) int64 {
	if ps == nil {
		return 0
	}
	ru, ok := ps.SysUsage().(*syscall.Rusage)
	if !ok {
		return 0
	}
	return rusageMaxRSSBytes(ru)
}

func killProcessGroup(pgid int) error {
	if pgid <= 0 {
		return nil
	}
	err := syscall.Kill(-pgid, syscall.SIGKILL)
	if errors.Is(err, syscall.ESRCH) {
		return os.ErrProcessDone
	}
	return err
}

// runUncappedUnix runs the command directly in its own process group without a
// memory cap so cancellation or timeout can still kill the entire process tree.
func runUncappedUnix(ctx context.Context, p runParams) abstract.ExecResult {
	var ttyFile *os.File
	var ownPGID int
	var useJobControl bool
	if !p.captureOutput {
		ttyFile, ownPGID, useJobControl = foregroundTTYFile(p.stdin, p.stdout, p.stderr)
	}
	if useJobControl {
		return runUncappedUnixTTY(ctx, p, ttyFile, ownPGID)
	}

	killCtx, triggerKill := context.WithCancel(context.Background())
	defer triggerKill()

	cmd := exec.CommandContext(killCtx, p.resolvedCmd, p.args...)
	cmd.Dir = p.workDir
	cmd.Env = p.childEnv
	cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
	cmd.WaitDelay = pipeWaitDelay

	stdoutBuf, stderrBuf := attachStdio(cmd, p)

	var reason atomic.Int32
	var killInvoked atomic.Bool
	cmd.Cancel = func() error {
		if cmd.Process == nil {
			return os.ErrProcessDone
		}
		err := killProcessGroup(cmd.Process.Pid)
		if errors.Is(err, os.ErrProcessDone) {
			return os.ErrProcessDone
		}
		if err != nil {
			kerr := cmd.Process.Kill()
			if errors.Is(kerr, os.ErrProcessDone) {
				return os.ErrProcessDone
			}
			if kerr == nil {
				killInvoked.Store(true)
			}
			return kerr
		}
		killInvoked.Store(true)
		return nil
	}

	if err := cmd.Start(); err != nil {
		code, kind, retryable := classifyStartErr(err)
		return failedResult(code, kind, fmt.Sprintf("start %q: %v", p.resolvedCmd, err), retryable)
	}

	waitDone := make(chan struct{})
	watchDone := startWatchdog(ctx, p.timeout, waitDone, &reason, triggerKill)

	waitErr := cmd.Wait()
	close(waitDone)
	<-watchDone

	// Best-effort cleanup of any surviving descendants in the same process group.
	_ = killProcessGroup(cmd.Process.Pid)

	res := abstract.ExecResult{
		PeakRamMiB: bytesToMiB(maxRSSBytes(cmd.ProcessState)),
	}
	if p.captureOutput {
		res.Stdout = stdoutBuf.bytesCopy()
		res.Stderr = stderrBuf.bytesCopy()
	}

	if waitErr == nil {
		res.ExitCode = 0
		return res
	}

	if killInvoked.Load() {
		if cancelRes, ok := canceledResult(cancelKind(reason.Load()), p.timeout, res); ok {
			return cancelRes
		}
	}

	// A child that exited 0 while a descendant kept stdout/stderr open causes
	// cmd.Wait to return exec.ErrWaitDelay; preserve its real exit status.
	if errors.Is(waitErr, exec.ErrWaitDelay) {
		if code, ok := exitCodeFromProcessState(cmd.ProcessState); ok {
			res.ExitCode = code
			return res
		}
	}

	code, isExit := exitCodeFromWaitErr(waitErr)
	res.ExitCode = code
	if !isExit {
		res.Failure = &abstract.Failure{
			Kind:      abstract.ErrOther,
			Message:   fmt.Sprintf("command wait failed: %v", waitErr),
			Retryable: false,
		}
	}
	return res
}

// runUncappedUnixTTY runs an interactive foreground child directly attached to
// raw stdio files using syscall.Wait4(WUNTRACED) so Ctrl-Z (SIGTSTP) propagates
// back to the parent shell instead of deadlocking the controlling terminal.
func runUncappedUnixTTY(ctx context.Context, p runParams, ttyFile *os.File, ownPGID int) abstract.ExecResult {
	cmd := exec.Command(p.resolvedCmd, p.args...)
	cmd.Dir = p.workDir
	cmd.Env = p.childEnv
	cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
	cmd.Stdin = p.stdin
	cmd.Stdout = p.stdout
	cmd.Stderr = p.stderr

	if err := cmd.Start(); err != nil {
		code, kind, retryable := classifyStartErr(err)
		return failedResult(code, kind, fmt.Sprintf("start %q: %v", p.resolvedCmd, err), retryable)
	}
	pid := cmd.Process.Pid
	defer func() { _ = cmd.Process.Release() }()

	restoreTTY, _ := handoffForegroundTTY(ttyFile, ownPGID, pid)
	defer restoreTTY()

	var (
		reapMu      sync.Mutex
		reaped      bool
		reason      atomic.Int32
		killInvoked atomic.Bool
	)
	triggerKill := func() {
		reapMu.Lock()
		defer reapMu.Unlock()
		if reaped {
			return
		}
		err := killProcessGroup(pid)
		if err == nil {
			killInvoked.Store(true)
			return
		}
		if !errors.Is(err, os.ErrProcessDone) {
			if syscall.Kill(pid, syscall.SIGKILL) == nil {
				killInvoked.Store(true)
			}
		}
	}

	waitDone := make(chan struct{})
	watchDone := startWatchdog(ctx, p.timeout, waitDone, &reason, triggerKill)

	ws, ru, waitErr := waitPIDWithJobControl(ttyFile.Fd(), ownPGID, pid, &reapMu, &reaped)
	close(waitDone)
	<-watchDone
	restoreTTY()

	// Tear down any lingering descendants that stayed in the child process group.
	_ = killProcessGroup(pid)

	res := abstract.ExecResult{
		PeakRamMiB: bytesToMiB(rusageMaxRSSBytes(&ru)),
	}
	if waitErr != nil {
		res.ExitCode = exitCodeInfra
		res.Failure = &abstract.Failure{
			Kind:      abstract.ErrOther,
			Message:   fmt.Sprintf("wait for child pid %d: %v", pid, waitErr),
			Retryable: false,
		}
		return res
	}
	code := waitStatusExitCode(ws)
	if code == 0 && ws.Exited() {
		res.ExitCode = 0
		return res
	}
	if killInvoked.Load() {
		if cancelRes, ok := canceledResult(cancelKind(reason.Load()), p.timeout, res); ok {
			return cancelRes
		}
	}
	res.ExitCode = code
	return res
}
