package fsutil

import "errors"

// ErrFlockUnsupported is returned by AcquireFileLock and AcquireDirLock on
// platforms without advisory flock(2).
var ErrFlockUnsupported = errors.New("fsutil: file locking is unsupported on this OS")
