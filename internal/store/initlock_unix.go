//go:build linux || darwin || freebsd || openbsd || netbsd || dragonfly

package store

import (
	"errors"
	"fmt"
	"os"
	"syscall"
)

// withAdvisoryLock executes fn while holding an exclusive flock on lockPath.
// Used only by atomicInitDB's fallback path on filesystems without hardlinks;
// lockPath is not unlinked so concurrent openers always synchronize on the
// same inode.
func withAdvisoryLock(lockPath string, fn func() error) error {
	if info, err := os.Lstat(lockPath); err == nil {
		if info.Mode()&os.ModeSymlink != 0 {
			return fmt.Errorf("%w: lock path %q is a symlink", ErrPathEscape, lockPath)
		}
		if info.IsDir() {
			return fmt.Errorf("%w: lock path %q is a directory", ErrInvalidPath, lockPath)
		}
	} else if !errors.Is(err, os.ErrNotExist) {
		return err
	}
	f, err := os.OpenFile(lockPath, os.O_CREATE|os.O_RDWR, 0o600)
	if err != nil {
		return err
	}
	defer func() { _ = f.Close() }()
	if err := syscall.Flock(int(f.Fd()), syscall.LOCK_EX); err != nil {
		return err
	}
	defer func() { _ = syscall.Flock(int(f.Fd()), syscall.LOCK_UN) }()
	return fn()
}
