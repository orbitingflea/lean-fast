//go:build !unix

package check

func killPGID(int, int) error {
	return nil
}

func readProcessTreeAnonBytesWithGroup(int, int, bool) int64 {
	return 0
}
