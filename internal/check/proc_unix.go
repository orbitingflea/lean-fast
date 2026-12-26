//go:build unix && !linux

package check

import (
	"errors"
	"syscall"
)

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
