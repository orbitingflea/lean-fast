package check

import (
	"sync"
	"sync/atomic"
	"time"
)

const defaultMemSampleInterval = 25 * time.Millisecond

// memWatchdog tracks the peak private anonymous memory (RssAnon) of a single
// one-shot child process tree and immediately kills its target process (or
// dedicated process group when pgid > 0) if limitBytes (> 0) is exceeded.
type memWatchdog struct {
	pid        int
	pgid       int
	limitBytes int64
	sampleFn   func(pid, pgid int) int64
	killFn     func(pgid, pid int) error
	exitedCh   <-chan struct{}

	stopOnce sync.Once
	stopCh   chan struct{}
	doneCh   chan struct{}

	sampleMu  sync.Mutex
	finalized bool

	peakBytes atomic.Int64
	killed    atomic.Bool
	killedAt  atomic.Int64
}

func startMemWatchdog(
	pid, pgid int,
	limitBytes int64,
	interval time.Duration,
	sampleFn func(pid, pgid int) int64,
	killFn func(pgid, pid int) error,
	exitedCh <-chan struct{},
) *memWatchdog {
	if interval <= 0 {
		interval = defaultMemSampleInterval
	}
	if sampleFn == nil {
		var tick atomic.Uint64
		sampleFn = func(p, g int) int64 {
			// Fast path reads root + /proc/<pid>/task/*/children every tick;
			// scan the process group less frequently to catch reparented workers
			// without scanning every /proc entry at 40 Hz.
			return readProcessTreeAnonBytesWithGroup(p, g, tick.Add(1)%8 == 0)
		}
	}
	if killFn == nil {
		killFn = killPGID
	}
	w := &memWatchdog{
		pid:        pid,
		pgid:       pgid,
		limitBytes: limitBytes,
		sampleFn:   sampleFn,
		killFn:     killFn,
		exitedCh:   exitedCh,
		stopCh:     make(chan struct{}),
		doneCh:     make(chan struct{}),
	}
	if pid <= 0 {
		close(w.doneCh)
		return w
	}
	// Take one synchronous initial sample before returning so fast spikes are never missed.
	w.sampleOnce()
	go w.loop(interval)
	return w
}

func (w *memWatchdog) isExited() bool {
	if w.exitedCh == nil {
		return false
	}
	select {
	case <-w.exitedCh:
		return true
	default:
		return false
	}
}

func (w *memWatchdog) loop(interval time.Duration) {
	defer close(w.doneCh)
	if w.killed.Load() || w.isExited() {
		return
	}
	ticker := time.NewTicker(interval)
	defer ticker.Stop()
	for {
		select {
		case <-w.stopCh:
			return
		case <-w.exitedCh:
			return
		case <-ticker.C:
			if w.sampleOnce() {
				return
			}
		}
	}
}

// sampleOnce records the current tree RssAnon and kills the process/group when
// over limitBytes. Returns true if polling should stop (killed or already exited).
func (w *memWatchdog) sampleOnce() bool {
	if w.pid <= 0 || w.isExited() {
		return true
	}
	cur := w.sampleFn(w.pid, w.pgid)
	if cur <= 0 {
		return false
	}
	w.recordPeak(cur)
	if w.limitBytes > 0 && cur > w.limitBytes {
		if w.isExited() {
			return true
		}
		if w.killed.CompareAndSwap(false, true) {
			w.killedAt.Store(cur)
			// Mark killed atomically before SIGKILL so a reader observing EOF from
			// the killed worker always reports ErrFileRamExceeded rather than EOF.
			_ = w.killFn(w.pgid, w.pid)
		}
		return true
	}
	return false
}

func (w *memWatchdog) recordPeak(bytes int64) {
	for {
		old := w.peakBytes.Load()
		if bytes <= old {
			return
		}
		if w.peakBytes.CompareAndSwap(old, bytes) {
			return
		}
	}
}

// stop halts background polling, waits for any in-flight poll or final sample
// to finish, and returns (peakAnonBytes, killedByLimit). When sampleFinal is
// true on the first stop before exit or kill, stop takes one final synchronous
// sample before returning.
func (w *memWatchdog) stop(sampleFinal bool) (int64, bool) {
	if w == nil {
		return 0, false
	}
	w.stopOnce.Do(func() {
		close(w.stopCh)
	})
	<-w.doneCh
	w.sampleMu.Lock()
	if !w.finalized {
		w.finalized = true
		if sampleFinal && !w.killed.Load() && !w.isExited() {
			w.sampleOnce()
		}
	}
	w.sampleMu.Unlock()
	peak := w.peakBytes.Load()
	if ka := w.killedAt.Load(); ka > peak {
		peak = ka
	}
	return peak, w.killed.Load()
}
