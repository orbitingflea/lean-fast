//go:build !unix

package store

func isSameUserProcessAlive(int) bool {
	return false
}
