//go:build linux || darwin || freebsd || openbsd || netbsd || dragonfly

package tickets

import (
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"syscall"
)

const flockSupported = true

var openFlags = [...]int{
	modeRO:         syscall.O_RDONLY,
	modeRW:         syscall.O_RDWR,
	modeRWCreate:   syscall.O_RDWR | syscall.O_CREAT,
	modeCreateExcl: syscall.O_RDWR | syscall.O_CREAT | syscall.O_EXCL,
}

type gateLock struct {
	fd int
}

func (g *gateLock) Close() error {
	if g == nil || g.fd < 0 {
		return nil
	}
	fd := g.fd
	g.fd = -1
	return syscall.Close(fd)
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
		if serr := fstatFD(fd, &st); serr != nil {
			_ = syscall.Close(fd)
			return nil, &os.PathError{Op: "stat", Path: path, Err: serr}
		}
		if uint32(st.Mode)&syscall.S_IFMT != syscall.S_IFREG {
			_ = syscall.Close(fd)
			return nil, fmt.Errorf("tickets: %s is not a regular file", filepath.Base(path))
		}
		return os.NewFile(uintptr(fd), path), nil
	}
}

// openRegularFD opens a regular file without wrapping it in *os.File so Go's
// netpoller never emits failing epoll_ctl syscalls. O_NONBLOCK protects against
// blocking if a FIFO was planted at path.
func openRegularFD(path string, mode openMode) (int, syscall.Stat_t, error) {
	flags := openFlags[mode] | syscall.O_CLOEXEC | syscall.O_NOFOLLOW
	if mode != modeCreateExcl {
		flags |= syscall.O_NONBLOCK
	}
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
			return -1, syscall.Stat_t{}, &os.PathError{Op: "open", Path: path, Err: err}
		}
		var st syscall.Stat_t
		if serr := fstatFD(fd, &st); serr != nil {
			_ = syscall.Close(fd)
			return -1, syscall.Stat_t{}, &os.PathError{Op: "stat", Path: path, Err: serr}
		}
		if uint32(st.Mode)&syscall.S_IFMT != syscall.S_IFREG {
			_ = syscall.Close(fd)
			return -1, syscall.Stat_t{}, fmt.Errorf("tickets: %s is not a regular file", filepath.Base(path))
		}
		return fd, st, nil
	}
}

func fstatFD(fd int, st *syscall.Stat_t) error {
	for {
		err := syscall.Fstat(fd, st)
		if err != syscall.EINTR {
			return err
		}
	}
}

func lstatPath(path string, st *syscall.Stat_t) error {
	for {
		err := syscall.Lstat(path, st)
		if err != syscall.EINTR {
			return err
		}
	}
}

func samePathFD(path string, st syscall.Stat_t) bool {
	var cur syscall.Stat_t
	return lstatPath(path, &cur) == nil && cur.Dev == st.Dev && cur.Ino == st.Ino
}

func removeHeldFD(path string, fd int, st syscall.Stat_t) error {
	var remErr error
	if samePathFD(path, st) {
		if err := os.Remove(path); err != nil && !errors.Is(err, os.ErrNotExist) {
			remErr = err
		}
	}
	if cerr := syscall.Close(fd); cerr != nil && remErr == nil {
		return cerr
	}
	return remErr
}

func flockFD(fd int, exclusive, nonBlock bool) (bool, error) {
	how := syscall.LOCK_SH
	if exclusive {
		how = syscall.LOCK_EX
	}
	if nonBlock {
		how |= syscall.LOCK_NB
	}
	for {
		err := syscall.Flock(fd, how)
		if err == syscall.EINTR {
			continue
		}
		if nonBlock && (err == syscall.EWOULDBLOCK || err == syscall.EAGAIN) {
			return true, nil
		}
		return false, err
	}
}

func readAllFD(fd int, buf []byte) ([]byte, error) {
	n := 0
	for n < len(buf) {
		r, err := syscall.Read(fd, buf[n:])
		if r > 0 {
			n += r
		}
		if err == syscall.EINTR {
			continue
		}
		if err != nil {
			return nil, err
		}
		if r == 0 {
			break
		}
	}
	return buf[:n], nil
}

// readHostFileNoPoll opens and reads a regular file (following symlinks as
// validated by the caller) without wrapping in *os.File, avoiding epoll_ctl.
func readHostFileNoPoll(path string, maxBytes int) ([]byte, error) {
	var fd int
	var err error
	for {
		fd, err = syscall.Open(path, syscall.O_RDONLY|syscall.O_NONBLOCK|syscall.O_CLOEXEC, 0)
		if err != syscall.EINTR {
			break
		}
	}
	if err != nil {
		return nil, fmt.Errorf("tickets: open %s: %w", HostLimitsFile, &os.PathError{Op: "open", Path: path, Err: err})
	}
	defer syscall.Close(fd)
	var st syscall.Stat_t
	if serr := fstatFD(fd, &st); serr != nil {
		return nil, fmt.Errorf("tickets: stat %s: %w", HostLimitsFile, &os.PathError{Op: "stat", Path: path, Err: serr})
	}
	if uint32(st.Mode)&syscall.S_IFMT != syscall.S_IFREG {
		return nil, invalidf("%s must be a regular file", HostLimitsFile)
	}
	limit := maxBytes + 1
	var small [4096]byte
	if st.Size >= 0 && st.Size < int64(len(small)) {
		b, rerr := readAllFD(fd, small[:])
		if rerr != nil {
			return nil, fmt.Errorf("tickets: read %s: %w", HostLimitsFile, rerr)
		}
		if len(b) < len(small) {
			return b, nil
		}
		out := make([]byte, len(b), min(limit, len(b)*2))
		copy(out, b)
		return readHostRest(fd, out, limit)
	}
	initCap := 4096
	if st.Size > int64(initCap) {
		initCap = min(int(st.Size)+1, limit)
	}
	return readHostRest(fd, make([]byte, 0, initCap), limit)
}

func readHostRest(fd int, out []byte, limit int) ([]byte, error) {
	for len(out) < limit {
		if len(out) == cap(out) {
			nextCap := min(cap(out)*2, limit)
			if nextCap <= cap(out) {
				nextCap = limit
			}
			grown := make([]byte, len(out), nextCap)
			copy(grown, out)
			out = grown
		}
		r, err := syscall.Read(fd, out[len(out):min(cap(out), limit)])
		if r > 0 {
			out = out[:len(out)+r]
		}
		if err == syscall.EINTR {
			continue
		}
		if err != nil {
			return nil, fmt.Errorf("tickets: read %s: %w", HostLimitsFile, err)
		}
		if r == 0 {
			break
		}
	}
	return out, nil
}

func lockGate(dir string, mode openMode) (*gateLock, error) {
	path := filepath.Join(dir, gateFileName)
	for range 8 {
		fd, st, err := openRegularFD(path, mode)
		if err != nil {
			return nil, err
		}
		if _, err := flockFD(fd, mode != modeRO, false); err != nil {
			_ = syscall.Close(fd)
			return nil, err
		}
		if samePathFD(path, st) {
			return &gateLock{fd: fd}, nil
		}
		_ = syscall.Close(fd)
	}
	return nil, errors.New("tickets: gate lock path changed concurrently")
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

func renameTicket(oldpath, newpath string) error {
	for {
		err := syscall.Rename(oldpath, newpath)
		if err == syscall.EINTR {
			continue
		}
		if err != nil {
			return &os.LinkError{Op: "rename", Old: oldpath, New: newpath, Err: err}
		}
		return nil
	}
}

func probeTicketFile(path string, reap, readBody bool, buf []byte) (live bool, data []byte, err error) {
	fd, st, err := openRegularFD(path, modeRO)
	if err != nil {
		return false, nil, err
	}
	live, err = flockFD(fd, reap, true)
	if err != nil {
		_ = syscall.Close(fd)
		return false, nil, err
	}
	if !live {
		if reap {
			err = removeHeldFD(path, fd, st)
		} else {
			err = syscall.Close(fd)
		}
		return false, nil, err
	}
	if readBody {
		data, err = readAllFD(fd, buf)
		_ = syscall.Close(fd)
		return true, data, err
	}
	_ = syscall.Close(fd)
	return true, nil, nil
}
