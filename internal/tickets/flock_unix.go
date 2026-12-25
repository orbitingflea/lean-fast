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
		var st syscall.Stat_t
		for {
			err = syscall.Fstat(fd, &st)
			if err != syscall.EINTR {
				break
			}
		}
		if err != nil {
			_ = syscall.Close(fd)
			return nil, &os.PathError{Op: "stat", Path: path, Err: err}
		}
		if st.Mode&syscall.S_IFMT != syscall.S_IFREG {
			_ = syscall.Close(fd)
			return nil, fmt.Errorf("tickets: %s is not a regular file", filepath.Base(path))
		}
		// Clear O_NONBLOCK before os.NewFile so Go does not try to register
		// regular files with epoll/kqueue (failing with EPERM on Linux).
		if flags&syscall.O_NONBLOCK != 0 {
			if err := syscall.SetNonblock(fd, false); err != nil {
				_ = syscall.Close(fd)
				return nil, &os.PathError{Op: "fcntl", Path: path, Err: err}
			}
		}
		return os.NewFile(uintptr(fd), path), nil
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
