//go:build darwin || dragonfly || freebsd || netbsd || openbsd

package procutil

import (
	"bufio"
	"bytes"
	"errors"
	"os/exec"
	"strconv"
	"strings"
	"sync/atomic"
	"syscall"
	"testing"
	"time"
)

func isPIDRunning(pid int) bool {
	if err := syscall.Kill(pid, 0); errors.Is(err, syscall.ESRCH) {
		return false
	}
	out, err := exec.Command("ps", "-o", "state=", "-p", strconv.Itoa(pid)).Output()
	if err != nil {
		return !errors.Is(syscall.Kill(pid, 0), syscall.ESRCH)
	}
	state := strings.TrimSpace(string(out))
	if state == "" {
		return false
	}
	return !strings.HasPrefix(state, "Z") && !strings.HasPrefix(state, "X")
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
	cmd, pid, pgid, gcPID := startChildWithGrandchild(t, 4*time.Second)
	var beforeReapCalled, unreaped bool
	start := time.Now()
	err := WaitAndSweep(cmd, pid, pgid, func() {
		beforeReapCalled = true
		unreaped = cmd.ProcessState == nil
	})
	elapsed := time.Since(start)
	if err != nil {
		t.Fatalf("WaitAndSweep returned error: %v", err)
	}
	if !beforeReapCalled || !unreaped {
		t.Fatalf("beforeReapCalled=%v unreaped=%v, want true/true", beforeReapCalled, unreaped)
	}
	if elapsed >= 2*time.Second {
		t.Fatalf("WaitAndSweep waited %s instead of sweeping grandchild before WaitDelay", elapsed)
	}
	if !waitForPIDGone(gcPID, time.Second) {
		t.Fatalf("grandchild %d still running after WaitAndSweep", gcPID)
	}
}

func TestWaitAndSweepAlreadyExitedLeaderSweepsDescendantBeforeReap(t *testing.T) {
	cmd, pid, pgid, gcPID := startChildWithGrandchild(t, 4*time.Second)
	deadline := time.Now().Add(time.Second)
	for time.Now().Before(deadline) {
		out, err := exec.Command("ps", "-o", "state=", "-p", strconv.Itoa(pid)).Output()
		if err == nil && strings.HasPrefix(strings.TrimSpace(string(out)), "Z") {
			break
		}
		time.Sleep(10 * time.Millisecond)
	}
	var beforeReapCalled, unreaped bool
	err := WaitAndSweep(cmd, pid, pgid, func() {
		beforeReapCalled = true
		unreaped = cmd.ProcessState == nil
	})
	if err != nil {
		t.Fatalf("WaitAndSweep returned error: %v", err)
	}
	if !beforeReapCalled || !unreaped {
		t.Fatalf("beforeReapCalled=%v unreaped=%v, want true/true", beforeReapCalled, unreaped)
	}
	if !waitForPIDGone(gcPID, time.Second) {
		t.Fatalf("grandchild %d still running after WaitAndSweep", gcPID)
	}
}

func TestWaitAndSweepStoppedChildDoesNotTriggerEarlyKill(t *testing.T) {
	cmd := exec.Command("sleep", "0.5")
	ConfigureChildProc(cmd)
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	pid := cmd.Process.Pid
	pgid := ChildPGID(pid)
	t.Cleanup(func() {
		_ = syscall.Kill(pid, syscall.SIGCONT)
		if pgid > 0 && pgid != syscall.Getpgrp() {
			_ = syscall.Kill(-pgid, syscall.SIGKILL)
		}
	})
	if err := syscall.Kill(pid, syscall.SIGSTOP); err != nil {
		t.Fatalf("SIGSTOP child %d: %v", pid, err)
	}

	var beforeReapCalled atomic.Bool
	done := make(chan error, 1)
	go func() {
		done <- WaitAndSweep(cmd, pid, pgid, func() {
			beforeReapCalled.Store(true)
		})
	}()

	select {
	case err := <-done:
		t.Fatalf("WaitAndSweep returned early while child was stopped: %v", err)
	case <-time.After(80 * time.Millisecond):
	}
	if beforeReapCalled.Load() {
		t.Fatal("beforeReap ran while child was stopped")
	}

	if err := syscall.Kill(pid, syscall.SIGCONT); err != nil {
		t.Fatalf("SIGCONT child %d: %v", pid, err)
	}
	select {
	case err := <-done:
		if err != nil {
			t.Fatalf("WaitAndSweep returned error after SIGCONT: %v", err)
		}
	case <-time.After(5 * time.Second):
		t.Fatal("WaitAndSweep hung after SIGCONT")
	}
	if !beforeReapCalled.Load() {
		t.Fatal("beforeReap was not called")
	}
	if cmd.ProcessState == nil || !cmd.ProcessState.Success() {
		t.Fatalf("child ProcessState = %v, want clean exit", cmd.ProcessState)
	}
}

func TestWaitAndSweepWaitFailureKillsGroupAndRunsBeforeReap(t *testing.T) {
	orig := waitExitNoReap
	waitExitNoReap = func(int) error { return syscall.EMFILE }
	t.Cleanup(func() { waitExitNoReap = orig })

	cmd, pid, pgid, gcPID := startChildWithGrandchild(t, 250*time.Millisecond)
	var beforeReapCalled, unreaped bool
	err := WaitAndSweep(cmd, pid, pgid, func() {
		beforeReapCalled = true
		unreaped = cmd.ProcessState == nil
	})
	if err == nil {
		t.Fatal("WaitAndSweep returned nil error on wait failure")
	}
	if errors.Is(err, exec.ErrWaitDelay) {
		t.Fatalf("WaitAndSweep hit ErrWaitDelay on wait failure: %v", err)
	}
	if !beforeReapCalled || !unreaped {
		t.Fatalf("beforeReapCalled=%v unreaped=%v, want true/true", beforeReapCalled, unreaped)
	}
	if !waitForPIDGone(gcPID, time.Second) {
		t.Fatalf("grandchild %d still running after wait failure", gcPID)
	}
}

func TestWaitAndSweepWaitECHILDRunsBeforeReapWithoutKillingGroup(t *testing.T) {
	orig := waitExitNoReap
	waitExitNoReap = func(int) error { return syscall.ECHILD }
	t.Cleanup(func() { waitExitNoReap = orig })

	cmd := exec.Command("sleep", "0.05")
	ConfigureChildProc(cmd)
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	pid := cmd.Process.Pid
	pgid := ChildPGID(pid)
	var beforeReapCalled, unreaped bool
	err := WaitAndSweep(cmd, pid, pgid, func() {
		beforeReapCalled = true
		unreaped = cmd.ProcessState == nil
	})
	if !errors.Is(err, syscall.ECHILD) {
		t.Fatalf("WaitAndSweep error = %v, want ECHILD", err)
	}
	if !beforeReapCalled || !unreaped {
		t.Fatalf("beforeReapCalled=%v unreaped=%v, want true/true", beforeReapCalled, unreaped)
	}
	if cmd.ProcessState == nil || !cmd.ProcessState.Success() {
		t.Fatalf("child ProcessState = %v, want clean exit without group kill on ECHILD", cmd.ProcessState)
	}
}

func TestWaitAndSweepAlreadyWaitedDoesNotKillGroup(t *testing.T) {
	cmd := exec.Command("sh", "-c", "exit 0")
	ConfigureChildProc(cmd)
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	if err := cmd.Wait(); err != nil {
		t.Fatalf("initial cmd.Wait failed: %v", err)
	}

	other := exec.Command("sleep", "30")
	ConfigureChildProc(other)
	if err := other.Start(); err != nil {
		t.Fatal(err)
	}
	otherPID := other.Process.Pid
	otherPGID := ChildPGID(otherPID)
	t.Cleanup(func() {
		_ = syscall.Kill(-otherPGID, syscall.SIGKILL)
		_ = other.Wait()
	})

	err := WaitAndSweep(cmd, otherPID, otherPGID, nil)
	if err == nil {
		t.Fatal("expected error when WaitAndSweep called after cmd.Wait")
	}
	if !isPIDRunning(otherPID) {
		t.Fatalf("unrelated process %d was killed by already-waited WaitAndSweep", otherPID)
	}
}
