//go:build darwin || dragonfly || freebsd || netbsd || openbsd

package procutil

import (
	"errors"
	"fmt"
	"os/exec"
	"syscall"
)

var waitExitNoReap = func(pid int) error {
	kq, err := syscall.Kqueue()
	if err != nil {
		return err
	}
	syscall.CloseOnExec(kq)
	defer syscall.Close(kq)

	var change [1]syscall.Kevent_t
	syscall.SetKevent(&change[0], pid, syscall.EVFILT_PROC, syscall.EV_ADD|syscall.EV_ONESHOT)
	change[0].Fflags = syscall.NOTE_EXIT

	for {
		_, err = syscall.Kevent(kq, change[:], nil, nil)
		if errors.Is(err, syscall.EINTR) {
			continue
		}
		break
	}
	if err != nil {
		if errors.Is(err, syscall.ESRCH) {
			return nil
		}
		return err
	}

	var events [1]syscall.Kevent_t
	for {
		n, err := syscall.Kevent(kq, nil, events[:], nil)
		if errors.Is(err, syscall.EINTR) {
			continue
		}
		if err != nil {
			return err
		}
		if n == 0 {
			continue
		}
		if events[0].Flags&syscall.EV_ERROR != 0 {
			if events[0].Data != 0 {
				e := syscall.Errno(events[0].Data)
				if e == syscall.ESRCH {
					return nil
				}
				return e
			}
			continue
		}
		if events[0].Fflags&syscall.NOTE_EXIT != 0 || events[0].Flags&syscall.EV_EOF != 0 {
			return nil
		}
	}
}

// WaitAndSweep waits for cmd to exit without reaping via kqueue, kills
// surviving descendants in process group -pgid while the leader PID stays
// reserved, runs beforeReap, and then reaps cmd with cmd.Wait.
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
	var waitErr error
	if pid > 0 {
		waitErr = waitExitNoReap(pid)
		if !errors.Is(waitErr, syscall.ECHILD) {
			if pgid > 0 && pgid != syscall.Getpgrp() {
				_ = syscall.Kill(-pgid, syscall.SIGKILL)
			} else if waitErr != nil {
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
	if waitErr != nil {
		return fmt.Errorf("wait exit pid %d: %w", pid, waitErr)
	}
	return nil
}
