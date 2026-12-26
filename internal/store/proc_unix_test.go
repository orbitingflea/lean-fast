//go:build unix

package store

import (
	"errors"
	"os"
	"os/exec"
	"syscall"
	"testing"
)

func TestIsProcessAlive(t *testing.T) {
	if isProcessAlive(0) || isProcessAlive(-1) {
		t.Fatal("non-positive PID must not be reported alive")
	}
	if !isProcessAlive(os.Getpid()) {
		t.Fatal("current process must be reported alive")
	}

	cmd := exec.Command("true")
	if err := cmd.Run(); err != nil {
		t.Fatalf("run true: %v", err)
	}
	if isProcessAlive(cmd.Process.Pid) {
		t.Fatalf("exited PID %d reported alive", cmd.Process.Pid)
	}

	if err := syscall.Kill(1, 0); err == nil || errors.Is(err, syscall.EPERM) {
		if !isProcessAlive(1) {
			t.Fatalf("PID 1 (kill(1,0) err=%v) must be reported alive", err)
		}
	}
}
