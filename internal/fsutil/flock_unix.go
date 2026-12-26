//go:build linux || darwin || freebsd || openbsd || netbsd || dragonfly

package fsutil

import (
	"context"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"syscall"
	"time"
)

// AcquireFileLock takes an advisory exclusive flock on lockPath, polling until
// acquired or ctx is canceled.
func AcquireFileLock(ctx context.Context, lockPath string) (func(), error) {
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	if err := os.MkdirAll(filepath.Dir(lockPath), 0o700); err != nil {
		return nil, err
	}
	f, err := os.OpenFile(lockPath, os.O_CREATE|os.O_RDWR, 0o600)
	if err != nil {
		return nil, err
	}
	return flockOpenFile(ctx, f, lockPath)
}

// AcquireDirLock takes an advisory exclusive flock on an existing non-symlink
// directory without creating lock files inside it, polling until acquired or
// ctx is canceled.
func AcquireDirLock(ctx context.Context, dirPath string) (func(), error) {
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	lfi, err := os.Lstat(dirPath)
	if err != nil {
		return nil, err
	}
	if lfi.Mode()&os.ModeSymlink != 0 {
		return nil, fmt.Errorf("dir lock %s: path must not be a symlink", dirPath)
	}
	if !lfi.IsDir() {
		return nil, fmt.Errorf("dir lock %s: not a directory", dirPath)
	}
	f, err := os.Open(dirPath)
	if err != nil {
		return nil, err
	}
	fi, sErr := f.Stat()
	if sErr != nil {
		_ = f.Close()
		return nil, sErr
	}
	if !fi.IsDir() || !os.SameFile(lfi, fi) {
		_ = f.Close()
		return nil, fmt.Errorf("dir lock %s: directory changed during open", dirPath)
	}
	return flockOpenFile(ctx, f, dirPath)
}

func flockOpenFile(ctx context.Context, f *os.File, path string) (func(), error) {
	const maxDelay = 25 * time.Millisecond
	delay := time.Millisecond
	for {
		err := syscall.Flock(int(f.Fd()), syscall.LOCK_EX|syscall.LOCK_NB)
		if err == nil {
			return func() {
				_ = syscall.Flock(int(f.Fd()), syscall.LOCK_UN)
				_ = f.Close()
			}, nil
		}
		if errors.Is(err, syscall.EINTR) {
			continue
		}
		if !errors.Is(err, syscall.EWOULDBLOCK) && !errors.Is(err, syscall.EAGAIN) {
			_ = f.Close()
			return nil, fmt.Errorf("flock %s: %w", path, err)
		}
		timer := time.NewTimer(delay)
		select {
		case <-ctx.Done():
			timer.Stop()
			_ = f.Close()
			return nil, ctx.Err()
		case <-timer.C:
		}
		if delay < maxDelay {
			delay = min(delay*2, maxDelay)
		}
	}
}
