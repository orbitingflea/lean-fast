//go:build !unix

package runner

import (
	"context"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"sync/atomic"

	"github.com/orbitingflea/lean-fast/abstract"
)

func checkExecutablePerm(_ string, _ os.FileInfo) error {
	return nil
}

func isNotDirErr(_ error) bool {
	return false
}

func isControllingTTY(_ io.Reader) bool {
	return false
}

func runPlatform(ctx context.Context, p runParams) abstract.ExecResult {
	if p.maxRamMiB > 0 {
		return failedResult(exitCodeInfra, abstract.ErrMemoryCapMissing, unsupportedMemoryCapMessage(), false)
	}

	killCtx, triggerKill := context.WithCancel(context.Background())
	defer triggerKill()

	cmd := exec.CommandContext(killCtx, p.resolvedCmd, p.args...)
	cmd.Dir = p.workDir
	cmd.Env = p.childEnv
	cmd.WaitDelay = pipeWaitDelay

	stdoutBuf, stderrBuf := attachStdio(cmd, p)

	var killInvoked atomic.Bool
	cmd.Cancel = func() error {
		if cmd.Process == nil {
			return os.ErrProcessDone
		}
		err := cmd.Process.Kill()
		if errors.Is(err, os.ErrProcessDone) {
			return os.ErrProcessDone
		}
		if err == nil {
			killInvoked.Store(true)
		}
		return err
	}

	if err := cmd.Start(); err != nil {
		code := exitCodeInfra
		kind := abstract.ErrOther
		if errors.Is(err, os.ErrNotExist) {
			code = exitCodeNotFound
			kind = abstract.ErrInvalidInput
		} else if errors.Is(err, os.ErrPermission) {
			code = exitCodeNoExec
			kind = abstract.ErrInvalidInput
		}
		return failedResult(code, kind, fmt.Sprintf("start %q: %v", p.resolvedCmd, err), false)
	}

	var reason atomic.Int32
	waitDone := make(chan struct{})
	watchDone := startWatchdog(ctx, p.timeout, waitDone, &reason, triggerKill)

	waitErr := cmd.Wait()
	close(waitDone)
	<-watchDone

	res := abstract.ExecResult{}
	if p.captureOutput {
		res.Stdout = stdoutBuf.bytesCopy()
		res.Stderr = stderrBuf.bytesCopy()
	}
	if waitErr == nil {
		return res
	}
	if killInvoked.Load() {
		if cancelRes, ok := canceledResult(cancelKind(reason.Load()), p.timeout, res); ok {
			return cancelRes
		}
	}

	if errors.Is(waitErr, exec.ErrWaitDelay) && cmd.ProcessState != nil {
		res.ExitCode = cmd.ProcessState.ExitCode()
		return res
	}

	var ee *exec.ExitError
	if errors.As(waitErr, &ee) {
		res.ExitCode = ee.ExitCode()
		return res
	}
	res.ExitCode = exitCodeInfra
	res.Failure = &abstract.Failure{
		Kind:      abstract.ErrOther,
		Message:   fmt.Sprintf("command wait failed: %v", waitErr),
		Retryable: false,
	}
	return res
}
