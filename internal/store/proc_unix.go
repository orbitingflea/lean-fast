//go:build unix

package store

import "syscall"

func isSameUserProcessAlive(pid int) bool {
	return pid > 0 && syscall.Kill(pid, 0) == nil
}
