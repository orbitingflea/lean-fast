package check

import (
	"os"
	"sync/atomic"
	"testing"
	"time"
)

func TestMemWatchdogStopWaitsForConcurrentFinalSample(t *testing.T) {
	t.Parallel()
	exitedCh := make(chan struct{})
	inFinalSample := make(chan struct{})
	releaseFinalSample := make(chan struct{})

	var calls atomic.Int32
	var reaped atomic.Bool
	var sampledAfterReap atomic.Bool

	w := startMemWatchdog(
		os.Getpid(), 0, 0, time.Hour,
		func(int, int) int64 {
			if calls.Add(1) == 1 {
				return 1024
			}
			close(inFinalSample)
			<-releaseFinalSample
			if reaped.Load() {
				sampledAfterReap.Store(true)
			}
			return 2048
		},
		func(int, int) error { return nil },
		exitedCh,
	)

	stopTrueDone := make(chan int64, 1)
	go func() {
		peak, _ := w.stop(true)
		stopTrueDone <- peak
	}()

	<-inFinalSample

	stopFalseDone := make(chan struct{})
	go func() {
		close(exitedCh)
		_, _ = w.stop(false)
		reaped.Store(true)
		close(stopFalseDone)
	}()

	select {
	case <-stopFalseDone:
		close(releaseFinalSample)
		<-stopTrueDone
		t.Fatal("stop(false) returned before concurrent stop(true) final sample completed")
	case <-time.After(40 * time.Millisecond):
	}

	close(releaseFinalSample)
	peak := <-stopTrueDone
	<-stopFalseDone

	if sampledAfterReap.Load() {
		t.Fatal("final sample ran after stop(false) allowed reap")
	}
	if peak != 2048 {
		t.Fatalf("peak = %d, want 2048", peak)
	}
}

func TestMemWatchdogStopTrueAfterStopFalseSkipsFinalSample(t *testing.T) {
	t.Parallel()
	var calls atomic.Int32
	w := startMemWatchdog(
		os.Getpid(), 0, 0, time.Hour,
		func(int, int) int64 {
			calls.Add(1)
			return 4096
		},
		func(int, int) error { return nil },
		nil,
	)
	if calls.Load() != 1 {
		t.Fatalf("initial sample count = %d, want 1", calls.Load())
	}
	if peak, killed := w.stop(false); peak != 4096 || killed {
		t.Fatalf("stop(false) = (%d, %v), want (4096, false)", peak, killed)
	}
	if peak, killed := w.stop(true); peak != 4096 || killed {
		t.Fatalf("stop(true) after stop(false) = (%d, %v), want (4096, false)", peak, killed)
	}
	if calls.Load() != 1 {
		t.Fatalf("stop(true) after stop(false) took extra sample: count=%d", calls.Load())
	}
}
