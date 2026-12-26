//go:build unix && !linux

package check

import (
	"errors"
	"os/exec"
	"syscall"
)

func configureChildProc(cmd *exec.Cmd) {
	if cmd == nil {
		return
	}
	cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
}

func killPGID(pgid, pid int) error {
	if pgid > 0 && pgid != syscall.Getpgrp() {
		err := syscall.Kill(-pgid, syscall.SIGKILL)
		if pid > 0 && (pid != pgid || errors.Is(err, syscall.ESRCH)) {
			if kErr := syscall.Kill(pid, syscall.SIGKILL); err == nil || errors.Is(err, syscall.ESRCH) {
				err = kErr
			}
		}
		return err
	}
	if pid > 0 {
		return syscall.Kill(pid, syscall.SIGKILL)
	}
	return nil
}

func readProcessTreeAnonBytesWithGroup(int, int, bool) int64 {
	return 0
}

// waitWorkerAndSweep waits for the worker leader to exit and sweeps any
// leftover process-group descendants via kill(-pgid, SIGKILL). Non-Linux Unix
// targets lack portable waitid(WNOWAIT) without stop quirks, so the group
// sweep runs immediately after cmd.Wait returns.
func waitWorkerAndSweep(cmd *exec.Cmd, _ int, pgid int, beforeReap func()) {
	if cmd == nil {
		return
	}
	_ = cmd.Wait()
	if pgid > 0 && pgid != syscall.Getpgrp() {
		_ = syscall.Kill(-pgid, syscall.SIGKILL)
	}
	if beforeReap != nil {
		beforeReap()
	}
}
