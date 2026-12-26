//go:build linux

package procutil

import (
	"errors"
	"fmt"
	"os"
	"os/exec"
	"syscall"
	"unsafe"
)

// ConfigureChildProc places cmd in its own process group and arranges for the
// kernel to send SIGKILL if the parent thread exits.
func ConfigureChildProc(cmd *exec.Cmd) {
	if cmd == nil {
		return
	}
	cmd.SysProcAttr = &syscall.SysProcAttr{
		Setpgid:   true,
		Pdeathsig: syscall.SIGKILL,
	}
}

// ChildPGID returns the process group ID for a child started with ConfigureChildProc.
func ChildPGID(pid int) int {
	if pid <= 0 {
		return 0
	}
	return pid
}

// KillGroup sends SIGKILL to the process group led by p without touching the
// caller's own process group.
func KillGroup(p *os.Process) error {
	if p == nil || p.Pid <= 0 {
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

var waitidNoWait = func(pid int) syscall.Errno {
	const pPID = 1
	var siginfo [16]uint64
	flags := uintptr(syscall.WEXITED | syscall.WNOWAIT)
	for {
		_, _, errno := syscall.Syscall6(
			syscall.SYS_WAITID,
			pPID,
			uintptr(pid),
			uintptr(unsafe.Pointer(&siginfo[0])),
			flags,
			0,
			0,
		)
		if errno == syscall.EINTR {
			continue
		}
		return errno
	}
}

// WaitAndSweep waits for cmd to exit and kills any surviving descendants in
// process group -pgid before reaping cmd, running beforeReap before cmd.Wait
// so watchdogs stop before the leader PID can be reused. On waitid failure it
// still kills the process group (unless ECHILD) and runs beforeReap before
// reaping.
func WaitAndSweep(cmd *exec.Cmd, pid, pgid int, beforeReap func()) error {
	if cmd == nil {
		return nil
	}
	if cmd.Process == nil || cmd.ProcessState != nil {
		if beforeReap != nil {
			beforeReap()
		}
		return cmd.Wait()
	}
	var waitidErr error
	if pid > 0 {
		errno := waitidNoWait(pid)
		if errno != 0 {
			waitidErr = errno
		}
		if errno != syscall.ECHILD {
			if pgid > 0 && pgid != syscall.Getpgrp() {
				_ = syscall.Kill(-pgid, syscall.SIGKILL)
			} else if errno != 0 && cmd.Process != nil {
				_ = cmd.Process.Kill()
			}
		}
		if beforeReap != nil {
			beforeReap()
		}
	}
	err := cmd.Wait()
	if pid <= 0 && beforeReap != nil {
		beforeReap()
	}
	if err != nil {
		return err
	}
	if waitidErr != nil {
		return fmt.Errorf("waitid pid %d: %w", pid, waitidErr)
	}
	return nil
}
