//go:build unix && !linux && !darwin && !dragonfly && !freebsd && !netbsd && !openbsd

package procutil

import (
	"errors"
	"os/exec"
	"syscall"
)

// WaitAndSweep waits for cmd to exit and sweeps leftover process-group
// descendants on Unix targets without waitid(WNOWAIT) or kqueue.
func WaitAndSweep(cmd *exec.Cmd, _ int, pgid int, beforeReap func()) error {
	if cmd == nil {
		return nil
	}
	err := cmd.Wait()
	if pgid > 0 && pgid != syscall.Getpgrp() {
		_ = syscall.Kill(-pgid, syscall.SIGKILL)
	}
	if beforeReap != nil {
		beforeReap()
	}
	if errors.Is(err, exec.ErrWaitDelay) && cmd.ProcessState != nil && cmd.ProcessState.Success() {
		return nil
	}
	return err
}
