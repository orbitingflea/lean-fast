//go:build !(linux || darwin || freebsd || openbsd || netbsd || dragonfly)

package fsutil

import (
	"context"
	"errors"
)

var errFlockUnsupported = errors.New("fsutil: file locking is unsupported on this OS")

// AcquireFileLock reports an unsupported error on platforms without advisory flock(2).
func AcquireFileLock(context.Context, string) (func(), error) {
	return nil, errFlockUnsupported
}

// AcquireDirLock reports an unsupported error on platforms without advisory flock(2).
func AcquireDirLock(context.Context, string) (func(), error) {
	return nil, errFlockUnsupported
}
