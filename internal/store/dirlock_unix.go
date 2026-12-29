//go:build unix

package store

import (
	"context"
	"errors"
	"os"
	"syscall"
	"time"
)

// lockCacheDir acquires an advisory flock on cacheDir's directory inode.
// Read-only inspections hold LOCK_SH (allowing concurrent readers with zero
// filesystem writes, including on 0555 directories). Open and Close hold
// LOCK_EX briefly to serialize transitions between the idle quiet state
// (no -wal/-shm) and the live WAL state.
func lockCacheDir(ctx context.Context, cacheDir string, exclusive bool) (*os.File, error) {
	if ctx != nil {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
	}
	f, err := os.Open(cacheDir)
	if err != nil {
		return nil, err
	}
	how := syscall.LOCK_SH
	if exclusive {
		how = syscall.LOCK_EX
	}
	if ctx == nil || ctx.Done() == nil {
		for {
			err := syscall.Flock(int(f.Fd()), how)
			if err == nil {
				return f, nil
			}
			if errors.Is(err, syscall.EINTR) {
				continue
			}
			_ = f.Close()
			return nil, err
		}
	}
	for {
		err := syscall.Flock(int(f.Fd()), how|syscall.LOCK_NB)
		if err == nil {
			return f, nil
		}
		if errors.Is(err, syscall.EINTR) {
			continue
		}
		if !errors.Is(err, syscall.EWOULDBLOCK) {
			_ = f.Close()
			return nil, err
		}
		timer := time.NewTimer(time.Millisecond)
		select {
		case <-ctx.Done():
			timer.Stop()
			_ = f.Close()
			return nil, ctx.Err()
		case <-timer.C:
		}
	}
}
