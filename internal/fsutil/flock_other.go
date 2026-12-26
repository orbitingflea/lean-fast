//go:build !(linux || darwin || freebsd || openbsd || netbsd || dragonfly)

package fsutil

import "context"

// AcquireFileLock reports ErrFlockUnsupported on platforms without advisory flock(2).
func AcquireFileLock(context.Context, string) (func(), error) {
	return nil, ErrFlockUnsupported
}

// AcquireDirLock reports ErrFlockUnsupported on platforms without advisory flock(2).
func AcquireDirLock(context.Context, string) (func(), error) {
	return nil, ErrFlockUnsupported
}
