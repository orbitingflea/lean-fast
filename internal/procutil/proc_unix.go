//go:build unix && !linux

package procutil

import (
	"errors"
	"os"
	"os/exec"
	"syscall"
)

// ConfigureChildProc places cmd in its own process group.
func ConfigureChildProc(cmd *exec.Cmd) {
	if cmd == nil {
		return
	}
	cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
}

// ChildPGID returns the process group ID for a child started with ConfigureChildProc.
func ChildPGID(pid int) int {
	if pid <= 0 {
		return 0
	}
	return pid
}

// KillGroup sends SIGKILL to the process group led by p without touching the
// caller's own process group or signaling an already-reaped process.
func KillGroup(p *os.Process) error {
	if p == nil || p.Pid <= 0 {
		return os.ErrProcessDone
	}
	if err := p.Signal(syscall.Signal(0)); errors.Is(err, os.ErrProcessDone) {
		return os.ErrProcessDone
	}
	if p.Pid == syscall.Getpgrp() {
		return p.Kill()
	}
	if err := syscall.Kill(-p.Pid, syscall.SIGKILL); err != nil {
		if errors.Is(err, syscall.ESRCH) {
			return os.ErrProcessDone
		}
		return err
	}
	return nil
}
