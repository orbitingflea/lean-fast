//go:build unix

package runner

import (
	"errors"
	"io"
	"os"
	"os/signal"
	"runtime"
	"sync"
	"syscall"
	"unsafe"
)

var (
	ttySigMu     sync.Mutex
	ttySigActive int
)

func isControllingTTY(r io.Reader) bool {
	f, ok := r.(*os.File)
	if !ok || f == nil {
		return false
	}
	_, ok = tcgetpgrp(f.Fd())
	return ok
}

func isFileOrNil(w io.Writer) bool {
	if w == nil {
		return true
	}
	f, ok := w.(*os.File)
	return ok && f != nil
}

// foregroundTTYFile returns stdin's *os.File and the caller's own pgid when
// stdin is a controlling terminal currently owned by our process group and
// stdout/stderr are raw files (no pipe copier goroutines). Only in that case
// do we transfer terminal ownership to the child via tcsetpgrp and monitor
// stops with WUNTRACED so Ctrl-Z (SIGTSTP) never deadlocks the terminal.
func foregroundTTYFile(stdin io.Reader, stdout, stderr io.Writer) (*os.File, int, bool) {
	f, ok := stdin.(*os.File)
	if !ok || f == nil {
		return nil, 0, false
	}
	if !isFileOrNil(stdout) || !isFileOrNil(stderr) {
		return nil, 0, false
	}
	savedPGID, ok := tcgetpgrp(f.Fd())
	if !ok {
		return nil, 0, false
	}
	ownPGID := syscall.Getpgrp()
	if savedPGID != ownPGID {
		return nil, 0, false
	}
	return f, ownPGID, true
}

// handoffForegroundTTY transfers the controlling terminal's foreground process
// group to childPGID when stdin is a live TTY currently owned by ownPGID. It
// avoids SIGTTIN stops when Setpgid puts an interactive subprocess in its own
// process group, returning an idempotent restore callback.
func handoffForegroundTTY(stdin *os.File, ownPGID, childPGID int) (func(), bool) {
	if stdin == nil || childPGID <= 0 {
		return func() {}, false
	}
	fd := stdin.Fd()
	savedPGID, ok := tcgetpgrp(fd)
	if !ok || savedPGID != ownPGID {
		// Do not steal foreground ownership when running in the background.
		return func() {}, false
	}

	acquireSIGTTOUIgnore()
	if !tcsetpgrp(fd, childPGID) {
		releaseSIGTTOUIgnore()
		return func() {}, false
	}
	// Wake the child in case it already stopped on SIGTTIN between fork and
	// tcsetpgrp.
	_ = syscall.Kill(-childPGID, syscall.SIGCONT)

	var once sync.Once
	restore := func() {
		once.Do(func() {
			defer releaseSIGTTOUIgnore()
			// Only restore terminal ownership if childPGID is still foreground;
			// after Ctrl-Z + bg the user's shell or another job owns the TTY.
			if fg, ok := tcgetpgrp(fd); ok && fg == childPGID {
				_ = tcsetpgrp(fd, ownPGID)
			}
		})
	}
	return restore, true
}

// waitPIDWithJobControl waits for pid using WUNTRACED so a stopped foreground
// child (e.g. from Ctrl-Z / SIGTSTP) returns terminal control to ownPGID and
// suspends the runner via SIGSTOP instead of freezing the calling shell. When
// the caller resumes with SIGCONT, ownership returns to pid (if we own the
// foreground terminal again) and the child group is resumed.
func waitPIDWithJobControl(fd uintptr, ownPGID, pid int, reapMu *sync.Mutex, reaped *bool) (syscall.WaitStatus, syscall.Rusage, error) {
	var ws syscall.WaitStatus
	var ru syscall.Rusage
	for {
		wpid, err := syscall.Wait4(pid, &ws, syscall.WUNTRACED, &ru)
		if errors.Is(err, syscall.EINTR) {
			continue
		}
		if err != nil {
			reapMu.Lock()
			*reaped = true
			reapMu.Unlock()
			return ws, ru, err
		}
		if wpid == pid && ws.Stopped() {
			if fg, ok := tcgetpgrp(fd); ok && fg == pid {
				_ = tcsetpgrp(fd, ownPGID)
			}
			// Register for SIGCONT before sending SIGSTOP so a multithreaded Go
			// runtime cannot resume past the kill syscall before suspension ends.
			contCh := make(chan os.Signal, 1)
			signal.Notify(contCh, syscall.SIGCONT)
			// Use SIGSTOP so the runner stops reliably even if SIGTSTP is caught,
			// ignored, or dropped for an orphaned process group.
			if kerr := syscall.Kill(os.Getpid(), syscall.SIGSTOP); kerr == nil {
				<-contCh
			}
			signal.Stop(contCh)
			if fg, ok := tcgetpgrp(fd); ok && fg == ownPGID {
				_ = tcsetpgrp(fd, pid)
			}
			_ = syscall.Kill(-pid, syscall.SIGCONT)
			continue
		}
		reapMu.Lock()
		*reaped = true
		reapMu.Unlock()
		return ws, ru, nil
	}
}

func waitStatusExitCode(ws syscall.WaitStatus) int {
	if ws.Signaled() {
		return 128 + int(ws.Signal())
	}
	if ws.Exited() {
		return ws.ExitStatus()
	}
	return exitCodeInfra
}

func rusageMaxRSSBytes(ru *syscall.Rusage) int64 {
	if ru == nil || ru.Maxrss <= 0 {
		return 0
	}
	// macOS reports ru_maxrss in bytes; Linux and BSDs report KiB.
	if runtime.GOOS == "darwin" {
		return int64(ru.Maxrss)
	}
	return int64(ru.Maxrss) * 1024
}

func acquireSIGTTOUIgnore() {
	ttySigMu.Lock()
	defer ttySigMu.Unlock()
	if ttySigActive == 0 {
		// Writing tcsetpgrp from a backgrounded process group raises SIGTTOU;
		// ignore it around the handoff so restoring the parent never stops Go.
		signal.Ignore(syscall.SIGTTOU)
	}
	ttySigActive++
}

func releaseSIGTTOUIgnore() {
	ttySigMu.Lock()
	defer ttySigMu.Unlock()
	if ttySigActive <= 0 {
		return
	}
	ttySigActive--
	if ttySigActive == 0 {
		signal.Reset(syscall.SIGTTOU)
	}
}

func tcgetpgrp(fd uintptr) (int, bool) {
	var pgrp int32
	_, _, errno := syscall.Syscall(syscall.SYS_IOCTL, fd, uintptr(syscall.TIOCGPGRP), uintptr(unsafe.Pointer(&pgrp)))
	if errno != 0 {
		return 0, false
	}
	return int(pgrp), true
}

func tcsetpgrp(fd uintptr, pgid int) bool {
	pgrp := int32(pgid)
	_, _, errno := syscall.Syscall(syscall.SYS_IOCTL, fd, uintptr(syscall.TIOCSPGRP), uintptr(unsafe.Pointer(&pgrp)))
	return errno == 0
}
