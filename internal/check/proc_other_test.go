//go:build !unix

package check

func isPIDAlive(int) bool {
	return false
}
