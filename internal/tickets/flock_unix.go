//go:build linux || darwin || freebsd || openbsd || netbsd || dragonfly

package tickets

import (
	"fmt"
	"os"
	"path/filepath"
	"syscall"
)

const flockSupported = true

var openFlags = [...]int{
	modeRO:         syscall.O_RDONLY | syscall.O_NONBLOCK,
	modeRW:         syscall.O_RDWR | syscall.O_NONBLOCK,
	modeRWCreate:   syscall.O_RDWR | syscall.O_CREAT | syscall.O_NONBLOCK,
	modeCreateExcl: syscall.O_RDWR | syscall.O_CREAT | syscall.O_EXCL,
}

func openNoFollow(path string, mode openMode) (*os.File, error) {
	flags := openFlags[mode] | syscall.O_CLOEXEC | syscall.O_NOFOLLOW
	perm := uint32(0)
	if mode >= modeRWCreate {
		perm = 0o600
	}
	for {
		fd, err := syscall.Open(path, flags, perm)
		if err == syscall.EINTR {
			continue
		}
		if err != nil {
			return nil, &os.PathError{Op: "open", Path: path, Err: err}
		}
		f := os.NewFile(uintptr(fd), path)
		fi, serr := f.Stat()
		if serr != nil || !fi.Mode().IsRegular() {
			_ = f.Close()
			if serr != nil {
				return nil, serr
			}
			return nil, fmt.Errorf("tickets: %s is not a regular file", filepath.Base(path))
		}
		return f, nil
	}
}

func flockOp(f *os.File, exclusive, nonBlock bool) (bool, error) {
	how := syscall.LOCK_SH
	if exclusive {
		how = syscall.LOCK_EX
	}
	if nonBlock {
		how |= syscall.LOCK_NB
	}
	rc, err := f.SyscallConn()
	if err != nil {
		return false, err
	}
	var opErr error
	if err := rc.Control(func(fd uintptr) {
		for {
			opErr = syscall.Flock(int(fd), how)
			if opErr != syscall.EINTR {
				return
			}
		}
	}); err != nil {
		return false, err
	}
	if nonBlock && (opErr == syscall.EWOULDBLOCK || opErr == syscall.EAGAIN) {
		return true, nil
	}
	return false, opErr
}
