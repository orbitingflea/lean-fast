//go:build unix && !linux

package check

import (
	"errors"
	"syscall"
)

func isPIDAlive(pid int) bool {
	err := syscall.Kill(pid, 0)
	return err == nil || errors.Is(err, syscall.EPERM)
}
