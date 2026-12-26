//go:build linux

package procutil

import (
	"errors"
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
// process group -pgid before reaping cmd. Using waitid(P_PID, pid, ...,
// WEXITED|WNOWAIT) holds the leader as an unreaped zombie until the -pgid
// SIGKILL and beforeReap callback complete, preventing PID/PGID reuse races,
// post-reap watchdog races, and cmd.Wait pipe-drain hangs from leaked children.
func WaitAndSweep(cmd *exec.Cmd, pid, pgid int, beforeReap func()) error {
	if cmd == nil {
		return nil
	}
	waited := false
	if pid > 0 && pgid > 0 && pgid != syscall.Getpgrp() {
		waited = waitidNoWait(pid) == 0
		if waited {
			_ = syscall.Kill(-pgid, syscall.SIGKILL)
			if beforeReap != nil {
				beforeReap()
			}
		}
	}
	err := cmd.Wait()
	if !waited && beforeReap != nil {
		beforeReap()
	}
	return err
}
