//go:build !linux

package tickets

import (
	"path/filepath"
	"sync"
	"time"
)

const watchRingSize = 64

type watchOp uint8

const (
	opDelete watchOp = iota + 1
	opCreate
	opBroadcast
)

type watchEvent struct {
	seq  uint64
	op   watchOp
	name string
}

type localWatchedDir struct {
	path string
	seq  uint64
	ring [watchRingSize]watchEvent
	subs map[*ticketWaitSub]struct{}
}

type ticketWaitSub struct {
	dir    *localWatchedDir
	ch     chan struct{}
	armed  bool
	filter waitFilter
	closed bool
}

type hostWatchSub struct{}

var (
	localHubMu   sync.Mutex
	localHubDirs = make(map[string]*localWatchedDir)
)

func subscribeTicketWatch(dir string) *ticketWaitSub {
	clean := filepath.Clean(dir)
	localHubMu.Lock()
	defer localHubMu.Unlock()
	w := localHubDirs[clean]
	if w == nil {
		w = &localWatchedDir{
			path: clean,
			subs: make(map[*ticketWaitSub]struct{}),
		}
		localHubDirs[clean] = w
	}
	sub := &ticketWaitSub{
		dir: w,
		ch:  make(chan struct{}, 1),
	}
	w.subs[sub] = struct{}{}
	return sub
}

func (s *ticketWaitSub) seq() uint64 {
	if s == nil {
		return 0
	}
	localHubMu.Lock()
	seq := s.dir.seq
	localHubMu.Unlock()
	return seq
}

func (s *ticketWaitSub) arm(filter waitFilter, seqBefore uint64) {
	if s == nil {
		return
	}
	localHubMu.Lock()
	defer localHubMu.Unlock()
	if s.closed {
		s.wakeLocked()
		return
	}
	select {
	case <-s.ch:
	default:
	}
	w := s.dir
	if w.seq > seqBefore {
		if w.seq-seqBefore >= watchRingSize {
			s.wakeLocked()
			return
		}
		for seq := seqBefore + 1; seq <= w.seq; seq++ {
			ev := w.ring[seq%watchRingSize]
			if ev.seq == seq && (ev.op == opBroadcast || filter.matches(ev.op, ev.name)) {
				s.wakeLocked()
				return
			}
		}
	}
	s.filter = filter
	s.armed = true
}

func (s *ticketWaitSub) wakeLocked() {
	s.armed = false
	select {
	case s.ch <- struct{}{}:
	default:
	}
}

func (s *ticketWaitSub) ready() <-chan struct{} {
	if s == nil {
		return nil
	}
	return s.ch
}

func (s *ticketWaitSub) fallbackInterval() time.Duration {
	return pollInterval
}

func (s *ticketWaitSub) close() {
	if s == nil {
		return
	}
	localHubMu.Lock()
	defer localHubMu.Unlock()
	if s.closed {
		return
	}
	s.closed = true
	s.armed = false
	delete(s.dir.subs, s)
	if len(s.dir.subs) == 0 && localHubDirs[s.dir.path] == s.dir {
		delete(localHubDirs, s.dir.path)
	}
}

func notifyLocalTicketChange(dir string, op watchOp, name string) {
	clean := filepath.Clean(dir)
	localHubMu.Lock()
	defer localHubMu.Unlock()
	w := localHubDirs[clean]
	if w == nil {
		return
	}
	w.seq++
	w.ring[w.seq%watchRingSize] = watchEvent{seq: w.seq, op: op, name: name}
	for sub := range w.subs {
		if sub.armed && (op == opBroadcast || sub.filter.matches(op, name)) {
			sub.wakeLocked()
		}
	}
}

func subscribeHostWatch(string) *hostWatchSub { return nil }

func (*hostWatchSub) loadRaw(string) (rawHostLimits, bool, error) {
	return rawHostLimits{}, false, nil
}

func (*hostWatchSub) close() {}
