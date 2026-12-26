//go:build !unix

package check

import "os/exec"

func configureChildProc(*exec.Cmd) {}

func killPGID(int, int) error {
	return nil
}

func readProcessTreeAnonBytesWithGroup(int, int, bool) int64 {
	return 0
}

func waitWorkerAndSweep(cmd *exec.Cmd, _, _ int, beforeReap func()) {
	if cmd != nil {
		_ = cmd.Wait()
	}
	if beforeReap != nil {
		beforeReap()
	}
}
