//go:build !unix

package store

func isProcessAlive(int) bool {
	return false
}
