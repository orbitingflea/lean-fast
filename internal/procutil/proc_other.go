//go:build !unix

package procutil

import (
	"os"
	"os/exec"
)

// ConfigureChildProc is a no-op on non-Unix platforms.
func ConfigureChildProc(*exec.Cmd) {}

// ChildPGID returns 0 on non-Unix platforms without POSIX process groups.
func ChildPGID(int) int { return 0 }

// KillGroup terminates p on non-Unix platforms.
func KillGroup(p *os.Process) error {
	if p == nil {
		return os.ErrProcessDone
	}
	return p.Kill()
}

// WaitAndSweep waits for cmd to exit and runs beforeReap afterwards.
func WaitAndSweep(cmd *exec.Cmd, _, _ int, beforeReap func()) error {
	if cmd == nil {
		return nil
	}
	err := cmd.Wait()
	if beforeReap != nil {
		beforeReap()
	}
	return err
}
