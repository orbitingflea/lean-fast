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
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/fsutil"
)

const accessExecBit uint32 = 1 // POSIX X_OK

type procExit struct {
	pid          int
	exitCode     int
	hasExitCode  bool
	sigkilled    bool
	rusageRSS    int64
	waitErr      error
	killInvoked  bool
	cancelReason cancelKind
	stdout       *limitedBuffer
	stderr       *limitedBuffer
}

type superviseConfig struct {
	bin         string
	args        []string
	env         []string
	params      runParams
	beforeStart func()
	onStart     func(pid int) (stop func())
	killTree    func(proc *os.Process) bool
}

func checkExecutablePerm(path string, info os.FileInfo) error {
	if info.Mode().Perm()&0o111 == 0 {
		return os.ErrPermission
	}
	return syscall.Access(path, accessExecBit)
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

var killProcessGroupFn = killProcessGroup

func killUncappedTree(proc *os.Process) bool {
	if proc == nil {
		return false
	}
	if err := proc.Signal(syscall.Signal(0)); errors.Is(err, os.ErrProcessDone) {
		return false
	}
	err := killProcessGroupFn(proc.Pid)
	if err == nil {
		return true
	}
	if errors.Is(err, os.ErrProcessDone) {
		return false
	}
	return proc.Kill() == nil
}

func attachStdio(cmd *exec.Cmd, p runParams) (stdoutBuf, stderrBuf *limitedBuffer) {
	if p.captureOutput {
		if !isControllingTTY(p.stdin) {
			cmd.Stdin = p.stdin
		}
		stdoutBuf = &limitedBuffer{maxBytes: p.maxCaptureBytes}
		stderrBuf = &limitedBuffer{maxBytes: p.maxCaptureBytes}
		cmd.Stdout = stdoutBuf
		cmd.Stderr = stderrBuf
		return stdoutBuf, stderrBuf
	}
	cmd.Stdin = p.stdin
	cmd.Stdout = p.stdout
	cmd.Stderr = p.stderr
	return nil, nil
}

func superviseUnix(ctx context.Context, sc superviseConfig) (procExit, error) {
	p := sc.params
	var ttyFile *os.File
	var ownPGID int
	var useJobControl bool
	if !p.captureOutput {
		ttyFile, ownPGID, useJobControl = foregroundTTYFile(p.stdin, p.stdout, p.stderr)
	}

	var reason atomic.Int32
	var killInvoked atomic.Bool
	var cmd *exec.Cmd
	var triggerKill context.CancelFunc
	if useJobControl {
		cmd = exec.Command(sc.bin, sc.args...)
	} else {
		var killCtx context.Context
		killCtx, triggerKill = context.WithCancel(context.Background())
		defer triggerKill()
		cmd = exec.CommandContext(killCtx, sc.bin, sc.args...)
		cmd.WaitDelay = pipeWaitDelay
		cmd.Cancel = func() error {
			if sc.killTree(cmd.Process) {
				killInvoked.Store(true)
				return nil
			}
			return os.ErrProcessDone
		}
	}
	cmd.Dir = p.workDir
	cmd.Env = sc.env
	cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}

	stdoutBuf, stderrBuf := attachStdio(cmd, p)
	if sc.beforeStart != nil {
		sc.beforeStart()
	}
	if err := cmd.Start(); err != nil {
		return procExit{}, err
	}

	pid := cmd.Process.Pid
	var stopHook func()
	if sc.onStart != nil {
		stopHook = sc.onStart(pid)
	}

	var exit procExit
	if useJobControl {
		exit = waitWithJobControl(ctx, p.timeout, cmd, ttyFile, ownPGID, sc.killTree, &reason, &killInvoked)
	} else {
		exit = waitPiped(ctx, p.timeout, cmd, triggerKill, &reason)
	}
	if stopHook != nil {
		stopHook()
	}

	exit.pid = pid
	exit.killInvoked = killInvoked.Load()
	exit.cancelReason = cancelKind(reason.Load())
	exit.stdout, exit.stderr = stdoutBuf, stderrBuf
	return exit, nil
}

func waitWithJobControl(ctx context.Context, timeout time.Duration, cmd *exec.Cmd, ttyFile *os.File, ownPGID int, killTree func(*os.Process) bool, reason *atomic.Int32, killInvoked *atomic.Bool) procExit {
	pid := cmd.Process.Pid
	defer func() { _ = cmd.Process.Release() }()
	restoreTTY := handoffForegroundTTY(ttyFile, ownPGID, pid)
	defer restoreTTY()

	var reapMu sync.Mutex
	var reaped bool
	waitDone := make(chan struct{})
	watchDone := startWatchdog(ctx, timeout, waitDone, reason, func() {
		reapMu.Lock()
		defer reapMu.Unlock()
		if reaped {
			return
		}
		if killTree(cmd.Process) {
			killInvoked.Store(true)
		}
	})
	ws, ru, werr := waitPIDWithJobControl(ttyFile.Fd(), ownPGID, pid, &reapMu, &reaped)
	close(waitDone)
	<-watchDone
	restoreTTY()

	exit := procExit{rusageRSS: rusageMaxRSSBytes(&ru)}
	if werr != nil {
		exit.waitErr = werr
		return exit
	}
	exit.exitCode = waitStatusExitCode(ws)
	exit.hasExitCode = true
	exit.sigkilled = ws.Signaled() && ws.Signal() == syscall.SIGKILL
	return exit
}

func waitPiped(ctx context.Context, timeout time.Duration, cmd *exec.Cmd, triggerKill context.CancelFunc, reason *atomic.Int32) procExit {
	waitDone := make(chan struct{})
	watchDone := startWatchdog(ctx, timeout, waitDone, reason, triggerKill)
	waitErr := cmd.Wait()
	close(waitDone)
	<-watchDone

	exit := procExit{rusageRSS: maxRSSBytes(cmd.ProcessState)}
	switch {
	case waitErr == nil:
		exit.exitCode = 0
		exit.hasExitCode = true
	case errors.Is(waitErr, exec.ErrWaitDelay):
		if c, ok := exitCodeFromProcessState(cmd.ProcessState); ok {
			exit.exitCode = c
			exit.hasExitCode = true
			exit.sigkilled = killedBySIGKILL(waitErr, cmd.ProcessState)
		} else {
			exit.waitErr = waitErr
		}
	default:
		if c, isExit := exitCodeFromWaitErr(waitErr); isExit {
			exit.exitCode = c
			exit.hasExitCode = true
			exit.sigkilled = killedBySIGKILL(waitErr, cmd.ProcessState)
		} else {
			exit.waitErr = waitErr
		}
	}
	return exit
}

func runUncappedUnix(ctx context.Context, p runParams) abstract.ExecResult {
	exit, err := superviseUnix(ctx, superviseConfig{
		bin:      p.resolvedCmd,
		args:     p.args,
		env:      p.childEnv,
		params:   p,
		killTree: killUncappedTree,
	})
	if err != nil {
		code, kind, retryable := classifyStartErr(err)
		return failedResult(code, kind, fmt.Sprintf("start %q: %v", p.resolvedCmd, err), retryable)
	}

	_ = killProcessGroup(exit.pid)

	res := abstract.ExecResult{
		PeakRamMiB: abstract.MiB(fsutil.BytesToMiBCeil(exit.rusageRSS)),
	}
	if p.captureOutput {
		res.Stdout = exit.stdout.bytesCopy()
		res.Stderr = exit.stderr.bytesCopy()
	}

	if exit.hasExitCode && exit.exitCode == 0 {
		res.ExitCode = 0
		return res
	}
	if exit.killInvoked {
		if cancelRes, ok := canceledResult(exit.cancelReason, p.timeout, res); ok {
			return cancelRes
		}
	}
	if !exit.hasExitCode {
		res.ExitCode = exitCodeInfra
		res.Failure = &abstract.Failure{
			Kind:      abstract.ErrOther,
			Message:   fmt.Sprintf("command wait failed: %v", exit.waitErr),
			Retryable: false,
		}
		return res
	}
	res.ExitCode = exit.exitCode
	return res
}
