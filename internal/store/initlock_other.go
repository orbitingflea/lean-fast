//go:build !(linux || darwin || freebsd || openbsd || netbsd || dragonfly)

package store

// withAdvisoryLock runs fn directly on platforms without syscall.Flock.
func withAdvisoryLock(_ string, fn func() error) error {
	return fn()
}
