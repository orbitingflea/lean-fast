//go:build linux

package tickets

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"syscall"
	"time"
	"unsafe"
)

const (
	watchFallbackInterval = 500 * time.Millisecond
	watchRingSize         = 64

	ticketInotifyMask = uint32(
		syscall.IN_DELETE |
			syscall.IN_MOVED_FROM |
			syscall.IN_MOVED_TO |
			syscall.IN_DELETE_SELF |
			syscall.IN_MOVE_SELF,
	)
	hostInotifyMask = uint32(
		syscall.IN_MODIFY |
			syscall.IN_CLOSE_WRITE |
			syscall.IN_ATTRIB |
			syscall.IN_CREATE |
			syscall.IN_DELETE |
			syscall.IN_MOVED_FROM |
			syscall.IN_MOVED_TO |
			syscall.IN_DELETE_SELF |
			syscall.IN_MOVE_SELF,
	)
)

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

type watchedDir struct {
	path       string
	wd         int32
	mask       uint32
	ticketRefs int
	hostRefs   int

	seq  uint64
	ring [watchRingSize]watchEvent
	subs map[*ticketWaitSub]struct{}

	hostGen   uint64
	hostValid bool
	hostRaw   rawHostLimits
}

type ticketWaitSub struct {
	mgr    *inotifyMgr
	dir    *watchedDir
	ch     chan struct{}
	armed  bool
	filter waitFilter
	closed bool
}

type hostWatchSub struct {
	mgr    *inotifyMgr
	dir    *watchedDir
	closed bool
}

type inotifyMgr struct {
	fd     int
	file   *os.File
	readMu sync.Mutex

	mu     sync.Mutex
	broken bool
	byPath map[string]*watchedDir
	byWD   map[int32]*watchedDir
}

var (
	inotifyOnce sync.Once
	globalInot  *inotifyMgr
)

func getInotifyMgr() *inotifyMgr {
	inotifyOnce.Do(func() {
		fd, err := syscall.InotifyInit1(syscall.IN_CLOEXEC | syscall.IN_NONBLOCK)
		if err != nil {
			return
		}
		f := os.NewFile(uintptr(fd), "tickets-inotify")
		rc, err := f.SyscallConn()
		if err != nil {
			_ = f.Close()
			return
		}
		m := &inotifyMgr{
			fd:     fd,
			file:   f,
			byPath: make(map[string]*watchedDir),
			byWD:   make(map[int32]*watchedDir),
		}
		globalInot = m
		go m.readLoop(rc)
	})
	m := globalInot
	if m == nil {
		return nil
	}
	m.mu.Lock()
	broken := m.broken
	m.mu.Unlock()
	if broken {
		return nil
	}
	return m
}

func (m *inotifyMgr) readLoop(rc syscall.RawConn) {
	var buf [8192]byte
	for {
		var readErr error
		err := rc.Read(func(fd uintptr) bool {
			m.readMu.Lock()
			defer m.readMu.Unlock()
			for {
				n, rerr := syscall.Read(int(fd), buf[:])
				if n > 0 {
					m.processBytes(buf[:n])
					continue
				}
				if rerr == syscall.EINTR {
					continue
				}
				if rerr == syscall.EAGAIN || rerr == syscall.EWOULDBLOCK {
					return false
				}
				readErr = rerr
				return true
			}
		})
		if err != nil || (readErr != nil && readErr != syscall.EAGAIN && readErr != syscall.EWOULDBLOCK && readErr != syscall.EINTR) {
			m.markBroken()
			return
		}
	}
}

func (m *inotifyMgr) drainNonBlock() {
	var buf [8192]byte
	m.readMu.Lock()
	defer m.readMu.Unlock()
	for {
		n, err := syscall.Read(m.fd, buf[:])
		if n > 0 {
			m.processBytes(buf[:n])
			continue
		}
		if err == syscall.EINTR {
			continue
		}
		return
	}
}

func (m *inotifyMgr) markBroken() {
	m.mu.Lock()
	defer m.mu.Unlock()
	m.broken = true
	for _, w := range m.byWD {
		w.hostValid = false
		w.hostGen++
		for sub := range w.subs {
			sub.wakeLocked()
		}
	}
}

func (m *inotifyMgr) processBytes(b []byte) {
	m.mu.Lock()
	defer m.mu.Unlock()
	offset := 0
	for offset+syscall.SizeofInotifyEvent <= len(b) {
		ev := (*syscall.InotifyEvent)(unsafe.Pointer(&b[offset]))
		offset += syscall.SizeofInotifyEvent
		nameLen := int(ev.Len)
		if nameLen < 0 || offset+nameLen > len(b) {
			break
		}
		var name string
		if nameLen > 0 {
			raw := b[offset : offset+nameLen]
			if i := bytes.IndexByte(raw, 0); i >= 0 {
				raw = raw[:i]
			}
			name = string(raw)
		}
		offset += nameLen
		m.dispatchLocked(ev.Wd, ev.Mask, name)
	}
}

func (m *inotifyMgr) dispatchLocked(wd int32, mask uint32, name string) {
	if mask&syscall.IN_Q_OVERFLOW != 0 {
		for _, w := range m.byWD {
			w.hostValid = false
			w.hostGen++
			w.recordLocked(opBroadcast, "")
		}
		return
	}
	w := m.byWD[wd]
	if w == nil {
		return
	}
	if mask&(syscall.IN_DELETE_SELF|syscall.IN_MOVE_SELF|syscall.IN_IGNORED) != 0 {
		w.hostValid = false
		w.hostGen++
		w.recordLocked(opBroadcast, "")
		if mask&syscall.IN_IGNORED != 0 {
			delete(m.byWD, wd)
			if m.byPath[w.path] == w {
				delete(m.byPath, w.path)
			}
			w.wd = -1
		}
		return
	}
	if w.hostRefs > 0 && name == HostLimitsFile {
		w.hostValid = false
		w.hostGen++
	}
	if w.ticketRefs > 0 && name != "" {
		if mask&(syscall.IN_DELETE|syscall.IN_MOVED_FROM) != 0 {
			if isRelevantTicketName(name) {
				w.recordLocked(opDelete, name)
			}
		} else if mask&syscall.IN_MOVED_TO != 0 {
			if strings.HasPrefix(name, "exec-wait-") && strings.HasSuffix(name, ".lock") {
				w.recordLocked(opCreate, name)
			}
		}
	}
}

func isRelevantTicketName(name string) bool {
	if name == gateFileName || !strings.HasSuffix(name, ".lock") || strings.HasPrefix(name, ".tmp-") {
		return false
	}
	return ticketKindOf(name) != ""
}

func (w *watchedDir) recordLocked(op watchOp, name string) {
	w.seq++
	w.ring[w.seq%watchRingSize] = watchEvent{seq: w.seq, op: op, name: name}
	for sub := range w.subs {
		if sub.armed && (op == opBroadcast || sub.filter.matches(op, name)) {
			sub.wakeLocked()
		}
	}
}

func (s *ticketWaitSub) wakeLocked() {
	s.armed = false
	select {
	case s.ch <- struct{}{}:
	default:
	}
}

func (m *inotifyMgr) acquireDirLocked(path string, addMask uint32, isHost bool) (*watchedDir, error) {
	clean := filepath.Clean(path)
	if w := m.byPath[clean]; w != nil && w.wd >= 0 {
		newMask := w.mask | addMask
		if newMask != w.mask {
			wd, err := syscall.InotifyAddWatch(m.fd, clean, newMask)
			if err != nil {
				return nil, err
			}
			w.wd = int32(wd)
			w.mask = newMask
			m.byWD[w.wd] = w
		}
		if isHost {
			w.hostRefs++
		} else {
			w.ticketRefs++
		}
		return w, nil
	}
	wd, err := syscall.InotifyAddWatch(m.fd, clean, addMask)
	if err != nil {
		return nil, err
	}
	w32 := int32(wd)
	if existing := m.byWD[w32]; existing != nil {
		// Same inode reached via a different path (e.g. symlink).
		newMask := existing.mask | addMask
		if newMask != existing.mask {
			if _, err := syscall.InotifyAddWatch(m.fd, clean, newMask); err != nil {
				return nil, err
			}
			existing.mask = newMask
		}
		if isHost {
			existing.hostRefs++
		} else {
			existing.ticketRefs++
		}
		return existing, nil
	}
	w := &watchedDir{
		path: clean,
		wd:   w32,
		mask: addMask,
		subs: make(map[*ticketWaitSub]struct{}),
	}
	if isHost {
		w.hostRefs = 1
	} else {
		w.ticketRefs = 1
	}
	m.byPath[clean] = w
	m.byWD[w32] = w
	return w, nil
}

func (m *inotifyMgr) releaseDirLocked(w *watchedDir, isHost bool) {
	if isHost {
		w.hostRefs--
		if w.hostRefs == 0 {
			w.hostValid = false
			w.hostGen++
		}
	} else {
		w.ticketRefs--
	}
	if w.ticketRefs > 0 || w.hostRefs > 0 {
		return
	}
	if w.wd >= 0 {
		_, _ = syscall.InotifyRmWatch(m.fd, uint32(w.wd))
		delete(m.byWD, w.wd)
		w.wd = -1
	}
	if m.byPath[w.path] == w {
		delete(m.byPath, w.path)
	}
}

func subscribeTicketWatch(dir string) *ticketWaitSub {
	m := getInotifyMgr()
	if m == nil {
		return nil
	}
	m.mu.Lock()
	defer m.mu.Unlock()
	if m.broken {
		return nil
	}
	w, err := m.acquireDirLocked(dir, ticketInotifyMask, false)
	if err != nil {
		return nil
	}
	sub := &ticketWaitSub{
		mgr: m,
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
	s.mgr.mu.Lock()
	seq := s.dir.seq
	s.mgr.mu.Unlock()
	return seq
}

func (s *ticketWaitSub) arm(filter waitFilter, seqBefore uint64) {
	if s == nil {
		return
	}
	s.mgr.mu.Lock()
	defer s.mgr.mu.Unlock()
	if s.closed || s.mgr.broken || s.dir.wd < 0 {
		s.wakeLocked()
		return
	}
	// Drain any stale notification from a previous wait cycle.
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

func (s *ticketWaitSub) ready() <-chan struct{} {
	if s == nil {
		return nil
	}
	return s.ch
}

func (s *ticketWaitSub) fallbackInterval() time.Duration {
	if s == nil {
		return pollInterval
	}
	return watchFallbackInterval
}

func (s *ticketWaitSub) close() {
	if s == nil {
		return
	}
	s.mgr.mu.Lock()
	defer s.mgr.mu.Unlock()
	if s.closed {
		return
	}
	s.closed = true
	s.armed = false
	delete(s.dir.subs, s)
	s.mgr.releaseDirLocked(s.dir, false)
}

func notifyLocalTicketChange(string, watchOp, string) {}

func subscribeHostWatch(cacheDir string) *hostWatchSub {
	m := getInotifyMgr()
	if m == nil {
		return nil
	}
	m.mu.Lock()
	defer m.mu.Unlock()
	if m.broken {
		return nil
	}
	w, err := m.acquireDirLocked(cacheDir, hostInotifyMask, true)
	if err != nil {
		return nil
	}
	return &hostWatchSub{mgr: m, dir: w}
}

func (h *hostWatchSub) loadRaw(cacheDir string) (rawHostLimits, bool, error) {
	if h == nil {
		return rawHostLimits{}, false, nil
	}
	m := h.mgr
	m.drainNonBlock()

	m.mu.Lock()
	if h.closed || m.broken || h.dir.wd < 0 {
		m.mu.Unlock()
		return rawHostLimits{}, false, nil
	}
	if h.dir.hostValid {
		raw := h.dir.hostRaw
		m.mu.Unlock()
		return raw, true, nil
	}
	genBefore := h.dir.hostGen
	m.mu.Unlock()

	raw, cacheable, err := readHostJSONCacheable(filepath.Join(cacheDir, HostLimitsFile))
	if err != nil {
		return rawHostLimits{}, true, err
	}
	if cacheable {
		m.drainNonBlock()
		m.mu.Lock()
		if !h.closed && !m.broken && h.dir.wd >= 0 && h.dir.hostGen == genBefore {
			h.dir.hostRaw = raw
			h.dir.hostValid = true
		}
		m.mu.Unlock()
	}
	return raw, true, nil
}

func (h *hostWatchSub) close() {
	if h == nil {
		return
	}
	h.mgr.mu.Lock()
	defer h.mgr.mu.Unlock()
	if h.closed {
		return
	}
	h.closed = true
	h.mgr.releaseDirLocked(h.dir, true)
}
