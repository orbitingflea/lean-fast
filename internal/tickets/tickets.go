package tickets

import (
	"context"
	"crypto/rand"
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
)

const (
	ticketsSubdir = "tickets"
	gateFileName  = "checkin.lock"
	maxTicketSize = 4096
	pollInterval  = 25 * time.Millisecond
)

type openMode uint8

const (
	modeRO openMode = iota
	modeRW
	modeRWCreate
	modeCreateExcl
)

type kindMask uint8

const (
	maskCheck kindMask = 1 << iota
	maskExec
	maskSession
	maskWait
	maskSlotWait
	maskExecWait
)

type waitFilter struct {
	predName             string
	wakeOnExecWaitCreate bool
	deleteKinds          kindMask
}

func (f waitFilter) matches(op watchOp, name string) bool {
	if op == opBroadcast {
		return true
	}
	if f.predName != "" {
		if op == opDelete && name == f.predName {
			return true
		}
		if op == opCreate && f.wakeOnExecWaitCreate && strings.HasPrefix(name, "exec-wait-") {
			return true
		}
		return false
	}
	if op != opDelete {
		return false
	}
	switch ticketKindOf(name) {
	case "check":
		return f.deleteKinds&maskCheck != 0
	case "exec":
		return f.deleteKinds&maskExec != 0
	case "session":
		return f.deleteKinds&maskSession != 0
	case "wait":
		return f.deleteKinds&maskWait != 0
	case "slot-wait":
		return f.deleteKinds&maskSlotWait != 0
	case "exec-wait":
		return f.deleteKinds&maskExecWait != 0
	default:
		return false
	}
}

var nextSeq atomic.Uint64

// Snapshot describes live ticket reservations read-only without mutating cacheDir.
type Snapshot struct {
	ActiveChecks    int
	ReservedRamMiB  abstract.MiB
	ExclusiveActive bool
	Limits          abstract.HostLimits
}

// Lease represents an acquired shared check or exclusive flock ticket.
// Release is idempotent and nil-safe; if a process dies (including SIGKILL),
// the kernel releases the flock and the next check-in reaps the stale file.
type Lease struct {
	mu         sync.Mutex
	released   bool
	ticketsDir string
	path       string
	file       *os.File
	claimMiB   abstract.MiB
}

// ClaimMiB returns the effective reserved MiB (0 for exclusive leases).
func (l *Lease) ClaimMiB() abstract.MiB {
	if l == nil {
		return 0
	}
	return l.claimMiB
}

// Release unlinks the ticket file under the gate lock and closes its descriptor.
func (l *Lease) Release() error {
	if l == nil {
		return nil
	}
	l.mu.Lock()
	defer l.mu.Unlock()
	if l.released || l.file == nil {
		l.released = true
		return nil
	}
	f := l.file
	l.released, l.file = true, nil
	return releaseTicket(l.ticketsDir, l.path, f)
}

type ticketRecord struct {
	Kind        string       `json:"kind"`
	ClaimMiB    abstract.MiB `json:"claim_mib"`
	PID         int          `json:"pid"`
	StartedUnix int64        `json:"started_unix"`
}

type waiterEntry struct {
	kind string
	id   string
	name string
}

type scanState struct {
	sessions, checks, execs, execWaits               int
	reserved                                         abstract.MiB
	oldestWaitID, oldestSlotWaitID, oldestExecWaitID string
	waiters                                          []waiterEntry
}

func findPredecessor(waiters []waiterEntry, myID string, includeWait, includeSlotWait, includeExecWait bool) (name, kind string) {
	if myID == "" {
		return "", ""
	}
	var bestID string
	for _, w := range waiters {
		switch w.kind {
		case "wait":
			if !includeWait {
				continue
			}
		case "slot-wait":
			if !includeSlotWait {
				continue
			}
		case "exec-wait":
			if !includeExecWait {
				continue
			}
		default:
			continue
		}
		if w.id < myID && (bestID == "" || w.id > bestID) {
			bestID = w.id
			name = w.name
			kind = w.kind
		}
	}
	return name, kind
}

// Session represents an acquired shared check-invocation lease ("session"
// ticket) that prevents exclusive Clean/Exec operations from mutating the cache
// while a Check invocation is active, without reserving RAM or concurrency
// slots. Uncached Lean subprocesses inside the invocation acquire per-file RAM
// slots via Session.AcquireCheck or Session.TryAcquireCheck.
type Session struct {
	cacheDir string
	lease    *Lease
	released atomic.Bool

	mu       sync.Mutex
	hostSub  *hostWatchSub
	done     chan struct{}
	doneOnce sync.Once
}

// Release releases the session flock ticket. Release is idempotent and nil-safe.
func (s *Session) Release() error {
	if s == nil {
		return nil
	}
	s.released.Store(true)
	s.doneOnce.Do(func() {
		if s.done != nil {
			close(s.done)
		}
	})
	s.mu.Lock()
	hs := s.hostSub
	s.hostSub = nil
	s.mu.Unlock()
	if hs != nil {
		hs.close()
	}
	return s.lease.Release()
}

func (s *Session) loadHostLimits() (abstract.HostLimits, error) {
	s.mu.Lock()
	if s.hostSub == nil && !s.released.Load() {
		s.hostSub = subscribeHostWatch(s.cacheDir)
	}
	hs := s.hostSub
	s.mu.Unlock()

	if hs != nil {
		if raw, ok, err := hs.loadRaw(s.cacheDir); ok {
			if err != nil {
				return abstract.HostLimits{}, err
			}
			cfg, err := buildHostConfig(raw)
			if err != nil {
				return abstract.HostLimits{}, err
			}
			return cfg.Limits, nil
		}
	}
	return LoadHostLimits(s.cacheDir)
}

// AcquireSession acquires a shared check-invocation lease under cacheDir/tickets.
// It blocks only while an exclusive lease or exclusive waiter is present, and
// consumes zero RAM or concurrency slots.
func AcquireSession(ctx context.Context, cacheDir string, maxQueueWait time.Duration) (*Session, time.Duration, *abstract.Failure) {
	return acquireSession(ctx, cacheDir, maxQueueWait, false)
}

// AcquireJobSession acquires a shared check-invocation lease for a process
// already running inside a memgate job. It waits only for an active exclusive
// lease, not queued exclusive waiters, preventing cross-queue lock cycles.
func AcquireJobSession(ctx context.Context, cacheDir string, maxQueueWait time.Duration) (*Session, time.Duration, *abstract.Failure) {
	return acquireSession(ctx, cacheDir, maxQueueWait, true)
}

func acquireSession(ctx context.Context, cacheDir string, maxQueueWait time.Duration, passExecWaits bool) (*Session, time.Duration, *abstract.Failure) {
	if ctx == nil || maxQueueWait < 0 {
		return nil, 0, fail(abstract.ErrInvalidInput, false, "tickets: invalid context or max_queue_wait (%s)", maxQueueWait)
	}
	if _, err := checkDir(cacheDir); err != nil {
		return nil, 0, failErr(err)
	}
	lease, waited, f := acquireLoop(ctx, cacheDir, maxQueueWait, false, false, "", "session", 0, nil, nil,
		func(st scanState, _ string) bool {
			return st.execs == 0 && (passExecWaits || st.execWaits == 0)
		},
		func(st scanState, _ string) waitFilter {
			if st.execs > 0 {
				return waitFilter{deleteKinds: maskExec}
			}
			return waitFilter{deleteKinds: maskExecWait}
		},
	)
	if f != nil {
		return nil, waited, f
	}
	return &Session{cacheDir: cacheDir, lease: lease, done: make(chan struct{})}, waited, nil
}

// AcquireCheck acquires a per-subprocess shared check RAM slot within an active
// Session. Because the caller already holds a session lease that excludes
// AcquireExclusive, in-session slot acquisition is not blocked by queued
// exec-wait tickets so active sessions always drain without deadlock.
func (s *Session) AcquireCheck(ctx context.Context, claimMiB abstract.MiB, maxQueueWait time.Duration) (*Lease, time.Duration, *abstract.Failure) {
	return s.acquireCheck(ctx, claimMiB, maxQueueWait, false)
}

// TryAcquireCheck attempts a single non-blocking check RAM slot acquisition
// within an active Session. It performs context and host.json admission checks
// and grants the slot when immediately available, returning retryable
// ErrQueueTimedOut if queuing would be required.
func (s *Session) TryAcquireCheck(ctx context.Context, claimMiB abstract.MiB) (*Lease, *abstract.Failure) {
	lease, _, f := s.acquireCheck(ctx, claimMiB, 0, true)
	return lease, f
}

// AcquireConcurrencySlot acquires a zero-RAM check slot inside an active
// Session, enforcing FIFO order and host max_concurrent_checks while ignoring
// host max_total_ram_mib when an external RAM arbiter manages memory.
func (s *Session) AcquireConcurrencySlot(ctx context.Context, maxQueueWait time.Duration) (*Lease, time.Duration, *abstract.Failure) {
	return s.acquire(ctx, 0, maxQueueWait, false, true)
}

// TryAcquireConcurrencySlot attempts a non-blocking zero-RAM concurrency slot
// acquisition, returning retryable ErrQueueTimedOut if queuing is required.
func (s *Session) TryAcquireConcurrencySlot(ctx context.Context) (*Lease, *abstract.Failure) {
	lease, _, f := s.acquire(ctx, 0, 0, true, true)
	return lease, f
}

func (s *Session) acquireCheck(ctx context.Context, claimMiB abstract.MiB, maxQueueWait time.Duration, noWait bool) (*Lease, time.Duration, *abstract.Failure) {
	return s.acquire(ctx, claimMiB, maxQueueWait, noWait, false)
}

func (s *Session) acquire(ctx context.Context, claimMiB abstract.MiB, maxQueueWait time.Duration, noWait, ignoreRam bool) (*Lease, time.Duration, *abstract.Failure) {
	if s == nil || s.lease == nil || s.released.Load() {
		return nil, 0, fail(abstract.ErrInvalidInput, false, "tickets: session is nil or already released")
	}
	if ctx == nil || maxQueueWait < 0 || claimMiB < 0 {
		return nil, 0, fail(abstract.ErrInvalidInput, false, "tickets: invalid context, claim_mib (%d), or max_queue_wait (%s)", claimMiB, maxQueueWait)
	}
	limits, err := s.loadHostLimits()
	if err != nil {
		return nil, 0, failErr(err)
	}
	if ignoreRam {
		limits.MaxTotalRamMiB = 0
	}
	if limits.MaxTotalRamMiB > 0 && claimMiB > limits.MaxTotalRamMiB {
		return nil, 0, fail(abstract.ErrTotalRamExceeded, false, "tickets: claim %d MiB exceeds host max_total_ram_mib %d MiB", claimMiB, limits.MaxTotalRamMiB)
	}
	eff := claimMiB
	if eff == 0 && limits.MaxTotalRamMiB > 0 {
		eff = limits.MaxTotalRamMiB
	}
	checkActive := func() *abstract.Failure {
		if s.released.Load() {
			return fail(abstract.ErrInvalidInput, false, "tickets: session already released")
		}
		return nil
	}
	return acquireLoop(ctx, s.cacheDir, maxQueueWait, noWait, true, "slot-wait", "check", eff, checkActive, s.done,
		func(st scanState, myID string) bool {
			if st.execs > 0 {
				return false
			}
			// While an exclusive waiter is queued, standalone "wait" tickets are
			// paused behind exec-wait, so order only against fellow in-session
			// "slot-wait" tickets so active sessions drain without deadlocking.
			oldest := st.oldestSlotWaitID
			if st.execWaits == 0 && st.oldestWaitID != "" && (oldest == "" || st.oldestWaitID < oldest) {
				oldest = st.oldestWaitID
			}
			if oldest != "" && (myID == "" || oldest < myID) {
				return false
			}
			if limits.MaxConcurrentChecks > 0 && st.checks >= limits.MaxConcurrentChecks {
				return false
			}
			if limits.MaxTotalRamMiB > 0 {
				return st.reserved <= abstract.MiB(math.MaxInt64)-eff && st.reserved+eff <= limits.MaxTotalRamMiB
			}
			return true
		},
		func(st scanState, myID string) waitFilter {
			predName, predKind := findPredecessor(st.waiters, myID, st.execWaits == 0, true, false)
			if predName != "" {
				return waitFilter{
					predName:             predName,
					wakeOnExecWaitCreate: predKind == "wait",
				}
			}
			if st.execs > 0 {
				return waitFilter{deleteKinds: maskExec}
			}
			return waitFilter{deleteKinds: maskCheck}
		},
	)
}

// AcquireCheck acquires a standalone shared check ticket under cacheDir/tickets.
// When MaxTotalRamMiB > 0: claims above it fail fast with ErrTotalRamExceeded
// (Retryable: false), and claimMiB == 0 defaults to MaxTotalRamMiB (runs alone).
func AcquireCheck(ctx context.Context, cacheDir string, claimMiB abstract.MiB, maxQueueWait time.Duration) (*Lease, time.Duration, *abstract.Failure) {
	if ctx == nil || maxQueueWait < 0 || claimMiB < 0 {
		return nil, 0, fail(abstract.ErrInvalidInput, false, "tickets: invalid context, claim_mib (%d), or max_queue_wait (%s)", claimMiB, maxQueueWait)
	}
	limits, err := LoadHostLimits(cacheDir)
	if err != nil {
		return nil, 0, failErr(err)
	}
	if limits.MaxTotalRamMiB > 0 && claimMiB > limits.MaxTotalRamMiB {
		return nil, 0, fail(abstract.ErrTotalRamExceeded, false, "tickets: claim %d MiB exceeds host max_total_ram_mib %d MiB", claimMiB, limits.MaxTotalRamMiB)
	}
	eff := claimMiB
	if eff == 0 && limits.MaxTotalRamMiB > 0 {
		eff = limits.MaxTotalRamMiB
	}
	return acquireLoop(ctx, cacheDir, maxQueueWait, false, false, "wait", "check", eff, nil, nil,
		func(st scanState, myID string) bool {
			if st.execs > 0 || st.execWaits > 0 {
				return false
			}
			oldest := st.oldestWaitID
			if st.oldestSlotWaitID != "" && (oldest == "" || st.oldestSlotWaitID < oldest) {
				oldest = st.oldestSlotWaitID
			}
			if oldest != "" && (myID == "" || oldest < myID) {
				return false
			}
			if limits.MaxConcurrentChecks > 0 && st.checks >= limits.MaxConcurrentChecks {
				return false
			}
			if limits.MaxTotalRamMiB > 0 {
				return st.reserved <= abstract.MiB(math.MaxInt64)-eff && st.reserved+eff <= limits.MaxTotalRamMiB
			}
			return true
		},
		func(st scanState, myID string) waitFilter {
			predName, _ := findPredecessor(st.waiters, myID, true, true, false)
			if predName != "" {
				return waitFilter{predName: predName}
			}
			if st.execs > 0 {
				return waitFilter{deleteKinds: maskExec}
			}
			if st.execWaits > 0 {
				return waitFilter{deleteKinds: maskExecWait}
			}
			return waitFilter{deleteKinds: maskCheck}
		},
	)
}

// AcquireExclusive acquires an exclusive ticket after active sessions and checks
// drain. While queued, its locked exec-wait ticket stops new sessions and
// standalone checks from sneaking ahead.
func AcquireExclusive(ctx context.Context, cacheDir string, maxQueueWait time.Duration) (*Lease, time.Duration, *abstract.Failure) {
	return acquireExclusive(ctx, cacheDir, maxQueueWait, false)
}

// TryAcquireExclusive attempts a non-blocking exclusive ticket acquisition,
// returning retryable ErrQueueTimedOut if queuing is required.
func TryAcquireExclusive(ctx context.Context, cacheDir string) (*Lease, *abstract.Failure) {
	lease, _, f := acquireExclusive(ctx, cacheDir, 0, true)
	return lease, f
}

func acquireExclusive(ctx context.Context, cacheDir string, maxQueueWait time.Duration, noWait bool) (*Lease, time.Duration, *abstract.Failure) {
	if ctx == nil || maxQueueWait < 0 {
		return nil, 0, fail(abstract.ErrInvalidInput, false, "tickets: invalid context or max_queue_wait (%s)", maxQueueWait)
	}
	if _, err := checkDir(cacheDir); err != nil {
		return nil, 0, failErr(err)
	}
	return acquireLoop(ctx, cacheDir, maxQueueWait, noWait, false, "exec-wait", "exec", 0, nil, nil,
		func(st scanState, myID string) bool {
			if st.sessions > 0 || st.checks > 0 || st.execs > 0 {
				return false
			}
			return (myID == "" && st.execWaits == 0) || (myID != "" && (st.oldestExecWaitID == "" || st.oldestExecWaitID >= myID))
		},
		func(st scanState, myID string) waitFilter {
			predName, _ := findPredecessor(st.waiters, myID, false, false, true)
			if predName != "" {
				return waitFilter{predName: predName}
			}
			if st.execs > 0 {
				return waitFilter{deleteKinds: maskExec}
			}
			if st.sessions > 0 {
				return waitFilter{deleteKinds: maskSession}
			}
			return waitFilter{deleteKinds: maskCheck}
		},
	)
}

// Inspect returns live ticket reservations read-only without modifying cacheDir.
func Inspect(cacheDir string) (Snapshot, error) {
	limits, err := LoadHostLimits(cacheDir)
	if err != nil {
		return Snapshot{}, err
	}
	snap := Snapshot{Limits: limits}
	ticketsDir := filepath.Join(cacheDir, ticketsSubdir)
	exists, err := checkDir(ticketsDir)
	if err != nil {
		return Snapshot{}, err
	}
	if !exists {
		return snap, nil
	}
	if !flockSupported {
		return Snapshot{}, errors.New("tickets: file locking is unsupported on this OS")
	}
	if gate, err := lockGate(ticketsDir, modeRO); err == nil {
		defer gate.Close()
	} else if !errors.Is(err, os.ErrNotExist) {
		return Snapshot{}, err
	}
	st, err := scanTickets(ticketsDir, false, "", "")
	if err != nil {
		return Snapshot{}, err
	}
	snap.ActiveChecks, snap.ReservedRamMiB, snap.ExclusiveActive = st.checks, st.reserved, st.execs > 0
	return snap, nil
}

func ensureTicketsDir(dir string) *abstract.Failure {
	exists, err := checkDir(dir)
	if err != nil {
		return failErr(err)
	}
	if !exists {
		if err := os.MkdirAll(dir, 0o700); err != nil {
			return fail(abstract.ErrOther, false, "tickets: create dir: %v", err)
		}
	}
	return nil
}

func acquireLoop(
	ctx context.Context,
	cacheDir string,
	maxWait time.Duration,
	noWait bool,
	dirKnown bool,
	waitKind, grantKind string,
	claim abstract.MiB,
	preCheck func() *abstract.Failure,
	abortCh <-chan struct{},
	canGrant func(scanState, string) bool,
	buildFilter func(scanState, string) waitFilter,
) (*Lease, time.Duration, *abstract.Failure) {
	if !flockSupported {
		return nil, 0, fail(abstract.ErrOther, false, "tickets: file locking is unsupported on this OS")
	}
	if f := failCtx(ctx); f != nil {
		return nil, 0, f
	}
	if preCheck != nil {
		if f := preCheck(); f != nil {
			return nil, 0, f
		}
	}
	dir := filepath.Join(cacheDir, ticketsSubdir)
	if !dirKnown {
		if f := ensureTicketsDir(dir); f != nil {
			return nil, 0, f
		}
	}
	start := time.Now()
	deadline := start.Add(maxWait)
	var wf *os.File
	var wn, wp string
	var sub *ticketWaitSub
	defer func() {
		if sub != nil {
			sub.close()
		}
		if wf != nil {
			_ = releaseTicket(dir, wp, wf)
		}
	}()
	step := func() (*Lease, *abstract.Failure, bool) {
		gate, err := lockGate(dir, modeRWCreate)
		if err != nil && dirKnown {
			if f := ensureTicketsDir(dir); f != nil {
				return nil, f, false
			}
			gate, err = lockGate(dir, modeRWCreate)
		}
		if err != nil {
			return nil, failErr(err), false
		}
		defer gate.Close()
		if preCheck != nil {
			if f := preCheck(); f != nil {
				if wf != nil {
					_ = removeHeld(dir, wp, wf)
					wf = nil
				}
				return nil, f, false
			}
		}
		var seqBefore uint64
		if sub != nil {
			seqBefore = sub.seq()
		}
		st, err := scanTickets(dir, true, waitKind, ticketID(wn, waitKind))
		if err != nil {
			return nil, failErr(err), false
		}
		if canGrant(st, ticketID(wn, waitKind)) {
			lf, _, lp, err := createTicket(dir, grantKind, claim)
			if err != nil {
				return nil, failErr(err), false
			}
			if sub != nil {
				sub.close()
				sub = nil
			}
			if wf != nil {
				_ = removeHeld(dir, wp, wf)
				wf = nil
			}
			return &Lease{ticketsDir: dir, path: lp, file: lf, claimMiB: claim}, nil, false
		}
		if noWait || (maxWait > 0 && !time.Now().Before(deadline)) {
			if wf != nil {
				_ = removeHeld(dir, wp, wf)
				wf = nil
			}
			if noWait {
				return nil, fail(abstract.ErrQueueTimedOut, true, "tickets: queue wait budget exhausted"), false
			}
			return nil, fail(abstract.ErrQueueTimedOut, true, "tickets: queue wait timed out after %s", maxWait), false
		}
		if wf == nil && waitKind != "" {
			if wf, wn, wp, err = createTicket(dir, waitKind, claim); err != nil {
				return nil, failErr(err), false
			}
		}
		if sub == nil {
			sub = subscribeTicketWatch(dir)
			seqBefore = sub.seq()
		}
		if sub != nil {
			sub.arm(buildFilter(st, ticketID(wn, waitKind)), seqBefore)
		}
		return nil, nil, true
	}
	var timer *time.Timer
	defer func() {
		if timer != nil {
			timer.Stop()
		}
	}()
	for attempt := 0; ; attempt++ {
		if f := failCtx(ctx); f != nil {
			if attempt == 0 {
				return nil, 0, f
			}
			return nil, max(time.Since(start), 0), f
		}
		lease, failure, retry := step()
		if !retry {
			if attempt == 0 && (failure == nil || failure.Kind != abstract.ErrQueueTimedOut) {
				return lease, 0, failure
			}
			return lease, max(time.Since(start), 0), failure
		}
		waitFor := sub.fallbackInterval()
		if maxWait > 0 {
			if rem := time.Until(deadline); rem <= 0 {
				continue
			} else if rem < waitFor {
				waitFor = rem
			}
		}
		if timer == nil {
			timer = time.NewTimer(waitFor)
		} else {
			timer.Reset(waitFor)
		}
		select {
		case <-ctx.Done():
			if !timer.Stop() {
				select {
				case <-timer.C:
				default:
				}
			}
			return nil, max(time.Since(start), 0), failCtx(ctx)
		case <-abortCh:
			if !timer.Stop() {
				select {
				case <-timer.C:
				default:
				}
			}
		case <-sub.ready():
			if !timer.Stop() {
				select {
				case <-timer.C:
				default:
				}
			}
		case <-timer.C:
		}
	}
}

func ticketKindOf(name string) string {
	if name == gateFileName || !strings.HasSuffix(name, ".lock") {
		return ""
	}
	for _, k := range []string{".tmp", "exec-wait", "slot-wait", "session", "exec", "check", "wait"} {
		if strings.HasPrefix(name, k+"-") {
			return k
		}
	}
	return ""
}

func ticketID(name, kind string) string {
	if name == "" || kind == "" {
		return ""
	}
	return strings.TrimPrefix(name, kind+"-")
}

func scanTickets(dir string, reap bool, selfWaitKind, selfWaitID string) (scanState, error) {
	entries, err := os.ReadDir(dir)
	if err != nil {
		return scanState{}, fmt.Errorf("tickets: read dir: %w", err)
	}
	var st scanState
	var buf [maxTicketSize + 1]byte
	var waitNames, slotWaitNames, execWaitNames []string
	for _, e := range entries {
		name := e.Name()
		kind := ticketKindOf(name)
		if kind == "" || (!reap && kind != "check" && kind != "exec") {
			continue
		}
		switch kind {
		case "wait":
			waitNames = append(waitNames, name)
			continue
		case "slot-wait":
			slotWaitNames = append(slotWaitNames, name)
			continue
		case "exec-wait":
			execWaitNames = append(execWaitNames, name)
			continue
		}
		path := filepath.Join(dir, name)
		live, data, err := probeTicketFile(path, reap, kind == "check", buf[:])
		if errors.Is(err, os.ErrNotExist) {
			continue
		}
		if err != nil {
			return scanState{}, fmt.Errorf("tickets: scan %s: %w", name, err)
		}
		if !live {
			if reap {
				notifyLocalTicketChange(dir, opDelete, name)
			}
			continue
		}
		if kind == "check" {
			var rec ticketRecord
			if len(data) > maxTicketSize || json.Unmarshal(data, &rec) != nil || rec.Kind != "check" || rec.ClaimMiB < 0 {
				return scanState{}, fmt.Errorf("tickets: invalid ticket record in %s", name)
			}
			if st.reserved > abstract.MiB(math.MaxInt64)-rec.ClaimMiB {
				return scanState{}, fmt.Errorf("tickets: reserved RAM overflow reading %s", name)
			}
			st.reserved += rec.ClaimMiB
			st.checks++
			continue
		}
		switch kind {
		case "session":
			st.sessions++
		case "exec":
			st.execs++
		}
	}
	if !reap {
		return st, nil
	}
	// os.ReadDir returns entries sorted lexicographically, which is ascending ID
	// order within each kind prefix. Probing each waiter list newest-first (below
	// selfWaitID when applicable) finds both the immediate predecessor and whether
	// any older live waiter exists in O(1) syscalls while still reaping dead ones.
	probeWaitList := func(names []string, kind, upperID string) (waiterEntry, bool, error) {
		for i := len(names) - 1; i >= 0; i-- {
			name := names[i]
			id := ticketID(name, kind)
			if upperID != "" && id >= upperID {
				continue
			}
			path := filepath.Join(dir, name)
			live, _, err := probeTicketFile(path, true, false, nil)
			if errors.Is(err, os.ErrNotExist) {
				continue
			}
			if err != nil {
				return waiterEntry{}, false, fmt.Errorf("tickets: scan %s: %w", name, err)
			}
			if !live {
				notifyLocalTicketChange(dir, opDelete, name)
				continue
			}
			return waiterEntry{kind: kind, id: id, name: name}, true, nil
		}
		return waiterEntry{}, false, nil
	}
	waitUpper := ""
	execWaitUpper := ""
	if selfWaitID != "" {
		switch selfWaitKind {
		case "wait", "slot-wait":
			waitUpper = selfWaitID
		case "exec-wait":
			execWaitUpper = selfWaitID
		}
	}
	if w, ok, err := probeWaitList(waitNames, "wait", waitUpper); err != nil {
		return scanState{}, err
	} else if ok {
		st.oldestWaitID = w.id
		st.waiters = append(st.waiters, w)
	}
	if w, ok, err := probeWaitList(slotWaitNames, "slot-wait", waitUpper); err != nil {
		return scanState{}, err
	} else if ok {
		st.oldestSlotWaitID = w.id
		st.waiters = append(st.waiters, w)
	}
	if w, ok, err := probeWaitList(execWaitNames, "exec-wait", execWaitUpper); err != nil {
		return scanState{}, err
	} else if ok {
		st.execWaits = 1
		st.oldestExecWaitID = w.id
		st.waiters = append(st.waiters, w)
	}
	return st, nil
}

func formatTicketJSON(dst []byte, kind string, claim abstract.MiB, pid int, startedUnix int64) []byte {
	dst = append(dst, `{"kind":"`...)
	dst = append(dst, kind...)
	dst = append(dst, `","claim_mib":`...)
	dst = strconv.AppendInt(dst, int64(claim), 10)
	dst = append(dst, `,"pid":`...)
	dst = strconv.AppendInt(dst, int64(pid), 10)
	dst = append(dst, `,"started_unix":`...)
	dst = strconv.AppendInt(dst, startedUnix, 10)
	dst = append(dst, "}\n"...)
	return dst
}

func createTicket(dir, kind string, claim abstract.MiB) (*os.File, string, string, error) {
	now := time.Now()
	var rb [4]byte
	if _, err := rand.Read(rb[:]); err != nil {
		return nil, "", "", fmt.Errorf("tickets: random id: %w", err)
	}
	pid := os.Getpid()
	id := fmt.Sprintf("%020d-%010d-%08d-%x", max(now.UnixNano(), 0), pid, nextSeq.Add(1), rb)
	name := kind + "-" + id + ".lock"
	tmp, dst := filepath.Join(dir, ".tmp-"+id+".lock"), filepath.Join(dir, name)
	var payloadBuf [128]byte
	payload := formatTicketJSON(payloadBuf[:0], kind, claim, pid, now.Unix())
	f, err := openNoFollow(tmp, modeCreateExcl)
	if err != nil {
		return nil, "", "", err
	}
	if _, err = flockOp(f, true, false); err == nil {
		_, err = f.Write(payload)
	}
	if err == nil {
		err = renameTicket(tmp, dst)
	}
	if err != nil {
		_ = removeHeld(dir, tmp, f)
		return nil, "", "", err
	}
	if kind == "exec-wait" {
		notifyLocalTicketChange(dir, opCreate, name)
	}
	return f, name, dst, nil
}

func releaseTicket(dir, path string, f *os.File) error {
	gate, gerr := lockGate(dir, modeRW)
	err := removeHeld(dir, path, f)
	if gate != nil {
		if cerr := gate.Close(); cerr != nil && err == nil {
			err = cerr
		}
	}
	if err == nil && gerr != nil && !errors.Is(gerr, os.ErrNotExist) {
		return gerr
	}
	return err
}

func removeHeld(dir, path string, f *os.File) error {
	var remErr error
	removed := false
	if samePathFile(path, f) {
		if err := os.Remove(path); err != nil {
			if !errors.Is(err, os.ErrNotExist) {
				remErr = err
			}
		} else {
			removed = true
		}
	}
	if cerr := f.Close(); cerr != nil && remErr == nil {
		remErr = cerr
	}
	if removed {
		notifyLocalTicketChange(dir, opDelete, filepath.Base(path))
	}
	return remErr
}

func samePathFile(path string, f *os.File) bool {
	cur, err := os.Lstat(path)
	if err != nil {
		return false
	}
	fi, err := f.Stat()
	return err == nil && os.SameFile(fi, cur)
}

func fail(kind abstract.ErrorKind, retry bool, format string, a ...any) *abstract.Failure {
	return &abstract.Failure{Kind: kind, Message: fmt.Sprintf(format, a...), Retryable: retry}
}

func failErr(err error) *abstract.Failure {
	if errors.Is(err, ErrInvalidInput) {
		return fail(abstract.ErrInvalidInput, false, "%s", err.Error())
	}
	return fail(abstract.ErrOther, false, "%s", err.Error())
}

func failCtx(ctx context.Context) *abstract.Failure {
	if ctx.Err() == nil {
		return nil
	}
	if errors.Is(ctx.Err(), context.DeadlineExceeded) {
		return fail(abstract.ErrTimedOut, true, "tickets: context deadline exceeded while waiting for ticket")
	}
	return fail(abstract.ErrCanceled, false, "tickets: canceled while waiting for ticket")
}
