//go:build linux

package procutil

import (
	"bufio"
	"bytes"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"strconv"
	"strings"
	"syscall"
	"testing"
	"time"
)

func isPIDRunning(pid int) bool {
	data, err := os.ReadFile(fmt.Sprintf("/proc/%d/stat", pid))
	if err != nil {
		return false
	}
	closeP := strings.LastIndexByte(string(data), ')')
	if closeP > 0 && closeP+2 < len(data) {
		state := strings.Fields(string(data[closeP+1:]))
		if len(state) > 0 && state[0] == "Z" {
			return false
		}
	}
	return true
}

func waitForPIDGone(pid int, timeout time.Duration) bool {
	deadline := time.Now().Add(timeout)
	for time.Now().Before(deadline) {
		if !isPIDRunning(pid) {
			return true
		}
		time.Sleep(10 * time.Millisecond)
	}
	return !isPIDRunning(pid)
}

func startChildWithGrandchild(t *testing.T, waitDelay time.Duration) (*exec.Cmd, int, int, int) {
	t.Helper()
	cmd := exec.Command("sh", "-c", "sleep 30 & echo $!; exit 0")
	ConfigureChildProc(cmd)
	var stderrBuf bytes.Buffer
	cmd.Stderr = &stderrBuf
	cmd.WaitDelay = waitDelay
	stdout, err := cmd.StdoutPipe()
	if err != nil {
		t.Fatal(err)
	}
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	pid := cmd.Process.Pid
	pgid := ChildPGID(pid)
	var gcPID int
	t.Cleanup(func() {
		if pgid > 0 && pgid != syscall.Getpgrp() {
			_ = syscall.Kill(-pgid, syscall.SIGKILL)
		}
		if gcPID > 0 {
			_ = syscall.Kill(gcPID, syscall.SIGKILL)
		}
	})
	line, err := bufio.NewReader(stdout).ReadString('\n')
	if err != nil {
		t.Fatalf("read grandchild pid: %v", err)
	}
	gcPID, err = strconv.Atoi(strings.TrimSpace(line))
	if err != nil || gcPID <= 0 {
		t.Fatalf("parse grandchild pid %q: %v", line, err)
	}
	return cmd, pid, pgid, gcPID
}

func TestWaitAndSweepNormalExitKillsDescendantBeforeReap(t *testing.T) {
	cmd, pid, pgid, gcPID := startChildWithGrandchild(t, 0)
	var beforeReapCalled, statExisted bool
	err := WaitAndSweep(cmd, pid, pgid, func() {
		beforeReapCalled = true
		_, statErr := os.Stat(fmt.Sprintf("/proc/%d/stat", pid))
		statExisted = statErr == nil
	})
	if err != nil {
		t.Fatalf("WaitAndSweep returned error: %v", err)
	}
	if !beforeReapCalled || !statExisted {
		t.Fatalf("beforeReapCalled=%v statExisted=%v, want true/true", beforeReapCalled, statExisted)
	}
	if !waitForPIDGone(gcPID, time.Second) {
		t.Fatalf("grandchild %d still running after WaitAndSweep", gcPID)
	}
}

func TestWaitAndSweepWaitidFailureKillsGroupAndRunsBeforeReap(t *testing.T) {
	for _, tc := range []struct {
		name  string
		errno syscall.Errno
	}{
		{name: "eperm", errno: syscall.EPERM},
		{name: "enosys", errno: syscall.ENOSYS},
	} {
		t.Run(tc.name, func(t *testing.T) {
			orig := waitidNoWait
			waitidNoWait = func(int) syscall.Errno { return tc.errno }
			t.Cleanup(func() { waitidNoWait = orig })

			cmd, pid, pgid, gcPID := startChildWithGrandchild(t, 250*time.Millisecond)
			var beforeReapCalled, statExisted bool
			err := WaitAndSweep(cmd, pid, pgid, func() {
				beforeReapCalled = true
				_, statErr := os.Stat(fmt.Sprintf("/proc/%d/stat", pid))
				statExisted = statErr == nil
			})
			if err == nil {
				t.Errorf("WaitAndSweep returned nil error on waitid %v", tc.errno)
			}
			if errors.Is(err, exec.ErrWaitDelay) {
				t.Errorf("WaitAndSweep hit ErrWaitDelay on waitid %v: %v", tc.errno, err)
			}
			if !beforeReapCalled || !statExisted {
				t.Errorf("beforeReap ran after reap on waitid %v: beforeReapCalled=%v statExisted=%v", tc.errno, beforeReapCalled, statExisted)
			}
			if !waitForPIDGone(gcPID, time.Second) {
				t.Errorf("grandchild %d still running after waitid %v failure", gcPID, tc.errno)
			}
		})
	}
}

func TestWaitAndSweepWaitidECHILDRunsBeforeReapWithoutKillingGroup(t *testing.T) {
	orig := waitidNoWait
	waitidNoWait = func(int) syscall.Errno { return syscall.ECHILD }
	t.Cleanup(func() { waitidNoWait = orig })

	cmd := exec.Command("sh", "-c", "sleep 0.05")
	ConfigureChildProc(cmd)
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	pid := cmd.Process.Pid
	pgid := ChildPGID(pid)
	var beforeReapCalled, statExisted bool
	err := WaitAndSweep(cmd, pid, pgid, func() {
		beforeReapCalled = true
		_, statErr := os.Stat(fmt.Sprintf("/proc/%d/stat", pid))
		statExisted = statErr == nil
	})
	if !errors.Is(err, syscall.ECHILD) {
		t.Fatalf("WaitAndSweep error = %v, want ECHILD", err)
	}
	if !beforeReapCalled || !statExisted {
		t.Fatalf("beforeReapCalled=%v statExisted=%v, want true/true", beforeReapCalled, statExisted)
	}
	if cmd.ProcessState == nil || !cmd.ProcessState.Success() {
		t.Fatalf("child ProcessState = %v, want clean exit without group kill on ECHILD", cmd.ProcessState)
	}
}

func TestWaitAndSweepGuardsUnstartedAndAlreadyReapedCmd(t *testing.T) {
	// Start an unrelated process in its own process group to verify WaitAndSweep
	// does not waitid or signal stale pid/pgid when cmd is unstarted or reaped.
	bystander := exec.Command("sleep", "30")
	ConfigureChildProc(bystander)
	if err := bystander.Start(); err != nil {
		t.Fatal(err)
	}
	bystanderPID := bystander.Process.Pid
	bystanderPGID := ChildPGID(bystanderPID)
	t.Cleanup(func() {
		_ = syscall.Kill(-bystanderPGID, syscall.SIGKILL)
		_ = bystander.Wait()
	})

	orig := waitidNoWait
	var waitidCalled bool
	waitidNoWait = func(int) syscall.Errno {
		waitidCalled = true
		return 0
	}
	t.Cleanup(func() { waitidNoWait = orig })

	t.Run("unstarted", func(t *testing.T) {
		waitidCalled = false
		var beforeReapCalled bool
		cmd := exec.Command("true")
		err := WaitAndSweep(cmd, bystanderPID, bystanderPGID, func() { beforeReapCalled = true })
		if err == nil {
			t.Fatal("WaitAndSweep on unstarted cmd returned nil error")
		}
		if waitidCalled {
			t.Fatal("waitidNoWait was called for unstarted cmd")
		}
		if !beforeReapCalled {
			t.Fatal("beforeReap was not called for unstarted cmd")
		}
		if !isPIDRunning(bystanderPID) {
			t.Fatalf("bystander %d was killed by WaitAndSweep on unstarted cmd", bystanderPID)
		}
	})

	t.Run("already_reaped", func(t *testing.T) {
		waitidCalled = false
		var beforeReapCalled bool
		cmd := exec.Command("true")
		if err := cmd.Run(); err != nil {
			t.Fatal(err)
		}
		err := WaitAndSweep(cmd, bystanderPID, bystanderPGID, func() { beforeReapCalled = true })
		if err == nil {
			t.Fatal("WaitAndSweep on already-reaped cmd returned nil error")
		}
		if waitidCalled {
			t.Fatal("waitidNoWait was called for already-reaped cmd")
		}
		if !beforeReapCalled {
			t.Fatal("beforeReap was not called for already-reaped cmd")
		}
		if !isPIDRunning(bystanderPID) {
			t.Fatalf("bystander %d was killed by WaitAndSweep on already-reaped cmd", bystanderPID)
		}
	})
}
