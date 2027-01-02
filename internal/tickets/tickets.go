package tickets

import (
	"context"
	"crypto/rand"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math"
	"os"
	"path/filepath"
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

var nextSeq atomic.Uint64

// Snapshot describes live ticket reservations read-only without mutating cacheDir.
type Snapshot struct {
	ActiveChecks    int
	ActiveExecs     int
	ReservedRamMiB  abstract.MiB
	ExclusiveActive bool
	Limits          abstract.HostLimits
}

// Lease is an acquired check or exclusive flock ticket. Release is idempotent
// and nil-safe; crashed holders release flocks and are reaped on next check-in.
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
	Kind        string        `json:"kind"`
	ClaimMiB    *abstract.MiB `json:"claim_mib"`
	PID         int           `json:"pid"`
	StartedUnix int64         `json:"started_unix"`
}

type scanState struct {
	sessions, checks, sharedExecs, execs, execWaits  int
	reserved                                         abstract.MiB
	oldestWaitID, oldestSlotWaitID, oldestExecWaitID string
}

// Session is a shared check-invocation lease blocking exclusive runs without
// reserving RAM or concurrency slots.
type Session struct {
	cacheDir string
	lease    *Lease
	released atomic.Bool
}

// Release releases the session flock ticket. Release is idempotent and nil-safe.
func (s *Session) Release() error {
	if s == nil {
		return nil
	}
	s.released.Store(true)
	return s.lease.Release()
}

// TryUpgradeExclusive atomically converts this active Session into an exclusive
// Lease when no other session, check, exclusive lease, or exclusive waiter is
// present. On failure the Session remains active and unchanged.
func (s *Session) TryUpgradeExclusive(ctx context.Context) (*Lease, *abstract.Failure) {
	if s == nil || s.lease == nil || s.released.Load() {
		return nil, fail(abstract.ErrInvalidInput, false, "tickets: session is nil or already released")
	}
	if ctx == nil {
		return nil, fail(abstract.ErrInvalidInput, false, "tickets: invalid context")
	}
	if _, err := checkDir(s.cacheDir); err != nil {
		return nil, failErr(err)
	}
	if !flockSupported {
		return nil, fail(abstract.ErrOther, false, "tickets: file locking is unsupported on this OS")
	}
	if f := failCtx(ctx); f != nil {
		return nil, f
	}
	s.lease.mu.Lock()
	defer s.lease.mu.Unlock()
	if s.lease.released || s.lease.file == nil || s.released.Load() {
		return nil, fail(abstract.ErrInvalidInput, false, "tickets: session is nil or already released")
	}
	dir := s.lease.ticketsDir
	gate, timedOut, err := lockGateBounded(ctx, dir, modeRWCreate, false, time.Time{}, true)
	if err != nil {
		if f := failCtx(ctx); f != nil {
			return nil, f
		}
		return nil, failErr(err)
	}
	if timedOut {
		return nil, queueTimeoutFail(true, 0)
	}
	defer gate.Close()
	if f := failCtx(ctx); f != nil {
		return nil, f
	}
	st, err := scanTickets(dir, true)
	if err != nil {
		return nil, failErr(err)
	}
	if f := failCtx(ctx); f != nil {
		return nil, f
	}
	if st.sessions != 1 || st.checks != 0 || st.sharedExecs != 0 || st.execs != 0 || st.execWaits != 0 {
		return nil, queueTimeoutFail(true, 0)
	}
	lf, _, lp, err := createTicket(dir, "exec", 0)
	if err != nil {
		return nil, failErr(err)
	}
	oldPath, oldFile := s.lease.path, s.lease.file
	s.lease.released, s.lease.file = true, nil
	s.released.Store(true)
	_ = removeHeld(oldPath, oldFile)
	return &Lease{ticketsDir: dir, path: lp, file: lf, claimMiB: 0}, nil
}

// AcquireSession waits while an exclusive lease or waiter is present.
func AcquireSession(ctx context.Context, cacheDir string, maxQueueWait time.Duration) (*Session, time.Duration, *abstract.Failure) {
	return acquireSession(ctx, cacheDir, maxQueueWait, false)
}

// AcquireJobSession waits only for an active exclusive lease (not waiters).
func AcquireJobSession(ctx context.Context, cacheDir string, maxQueueWait time.Duration) (*Session, time.Duration, *abstract.Failure) {
	return acquireSession(ctx, cacheDir, maxQueueWait, true)
}

func acquireSession(ctx context.Context, cacheDir string, maxQueueWait time.Duration, passExecWaits bool) (*Session, time.Duration, *abstract.Failure) {
	lease, waited, f := acquireLoop(ctx, cacheDir, maxQueueWait, false, "", "session", 0, nil, func(st scanState, _ string) bool {
		return st.execs == 0 && (passExecWaits || st.execWaits == 0)
	})
	if f != nil {
		return nil, waited, f
	}
	return &Session{cacheDir: cacheDir, lease: lease}, waited, nil
}

// AcquireCheck acquires a check RAM slot in Session without waiting on exec-wait.
func (s *Session) AcquireCheck(ctx context.Context, claimMiB abstract.MiB, maxQueueWait time.Duration) (*Lease, time.Duration, *abstract.Failure) {
	return s.acquire(ctx, claimMiB, maxQueueWait, false, false)
}

// TryAcquireCheck attempts a non-blocking check RAM slot in Session.
func (s *Session) TryAcquireCheck(ctx context.Context, claimMiB abstract.MiB) (*Lease, *abstract.Failure) {
	lease, _, f := s.acquire(ctx, claimMiB, 0, true, false)
	return lease, f
}

// AcquireConcurrencySlot acquires a zero-RAM check slot ignoring max_total_ram_mib.
func (s *Session) AcquireConcurrencySlot(ctx context.Context, maxQueueWait time.Duration) (*Lease, time.Duration, *abstract.Failure) {
	return s.acquire(ctx, 0, maxQueueWait, false, true)
}

// TryAcquireConcurrencySlot attempts a non-blocking zero-RAM concurrency slot.
func (s *Session) TryAcquireConcurrencySlot(ctx context.Context) (*Lease, *abstract.Failure) {
	lease, _, f := s.acquire(ctx, 0, 0, true, true)
	return lease, f
}

func (s *Session) acquire(ctx context.Context, claimMiB abstract.MiB, maxQueueWait time.Duration, noWait, ignoreRam bool) (*Lease, time.Duration, *abstract.Failure) {
	if s == nil || s.lease == nil || s.released.Load() {
		return nil, 0, fail(abstract.ErrInvalidInput, false, "tickets: session is nil or already released")
	}
	limits, eff, f := normalizeCheckClaim(ctx, s.cacheDir, claimMiB, maxQueueWait, ignoreRam)
	if f != nil {
		return nil, 0, f
	}
	checkActive := func() *abstract.Failure {
		if s.released.Load() {
			return fail(abstract.ErrInvalidInput, false, "tickets: session already released")
		}
		return nil
	}
	return acquireLoop(ctx, s.cacheDir, maxQueueWait, noWait, "slot-wait", "check", eff, checkActive, func(st scanState, myID string) bool {
		if st.execs > 0 {
			return false
		}
		// While exec-wait is queued, standalone "wait" tickets are paused, so
		// order only against fellow in-session "slot-wait" tickets to drain cleanly.
		oldest := st.oldestSlotWaitID
		if st.execWaits == 0 {
			oldest = minID(oldest, st.oldestWaitID)
		}
		return isQueueHead(oldest, myID) && withinCheckQuotas(st, limits, eff)
	})
}

// AcquireCheck acquires a standalone shared check ticket under cacheDir/tickets.
// Claims above MaxTotalRamMiB fail fast; claimMiB == 0 defaults to MaxTotalRamMiB.
func AcquireCheck(ctx context.Context, cacheDir string, claimMiB abstract.MiB, maxQueueWait time.Duration) (*Lease, time.Duration, *abstract.Failure) {
	limits, eff, f := normalizeCheckClaim(ctx, cacheDir, claimMiB, maxQueueWait, false)
	if f != nil {
		return nil, 0, f
	}
	return acquireLoop(ctx, cacheDir, maxQueueWait, false, "wait", "check", eff, nil, func(st scanState, myID string) bool {
		return st.execs == 0 && st.execWaits == 0 &&
			isQueueHead(minID(st.oldestWaitID, st.oldestSlotWaitID), myID) &&
			withinCheckQuotas(st, limits, eff)
	})
}

func normalizeCheckClaim(ctx context.Context, cacheDir string, claimMiB abstract.MiB, maxQueueWait time.Duration, ignoreRam bool) (abstract.HostLimits, abstract.MiB, *abstract.Failure) {
	if ctx == nil || maxQueueWait < 0 || claimMiB < 0 {
		return abstract.HostLimits{}, 0, fail(abstract.ErrInvalidInput, false, "tickets: invalid context, claim_mib (%d), or max_queue_wait (%s)", claimMiB, maxQueueWait)
	}
	limits, err := LoadHostLimits(cacheDir)
	if err != nil {
		return abstract.HostLimits{}, 0, failErr(err)
	}
	if ignoreRam {
		limits.MaxTotalRamMiB = 0
	}
	if limits.MaxTotalRamMiB > 0 && claimMiB > limits.MaxTotalRamMiB {
		return abstract.HostLimits{}, 0, fail(abstract.ErrTotalRamExceeded, false, "tickets: claim %d MiB exceeds host max_total_ram_mib %d MiB", claimMiB, limits.MaxTotalRamMiB)
	}
	eff := claimMiB
	if eff == 0 && limits.MaxTotalRamMiB > 0 {
		eff = limits.MaxTotalRamMiB
	}
	return limits, eff, nil
}

// AcquireExec acquires a shared RAM-budgeted exec ticket under cacheDir/tickets.
// It shares the max_total_ram_mib pool and FIFO wait queue with check tickets
// without consuming max_concurrent_checks, and waits behind exclusive runs/waiters.
func AcquireExec(ctx context.Context, cacheDir string, claimMiB abstract.MiB, maxQueueWait time.Duration) (*Lease, time.Duration, *abstract.Failure) {
	return acquireExec(ctx, cacheDir, claimMiB, maxQueueWait, false, false, false)
}

// AcquireJobExec acquires a shared RAM-budgeted exec ticket for a run nested
// inside a memrun job, waiting on active exclusive leases and RAM quotas while
// bypassing queued exclusive waiters to avoid cross-queue deadlocks.
func AcquireJobExec(ctx context.Context, cacheDir string, claimMiB abstract.MiB, maxQueueWait time.Duration) (*Lease, time.Duration, *abstract.Failure) {
	return acquireExec(ctx, cacheDir, claimMiB, maxQueueWait, false, false, true)
}

// AcquireExecSlot acquires a zero-RAM shared exec ticket (ignoring
// max_total_ram_mib) so memgated-arbitrated shared exec runs still coordinate
// with exclusive locks and appear in Inspect.
func AcquireExecSlot(ctx context.Context, cacheDir string, maxQueueWait time.Duration) (*Lease, time.Duration, *abstract.Failure) {
	return acquireExec(ctx, cacheDir, 0, maxQueueWait, false, true, false)
}

// TryAcquireExecSlot attempts a non-blocking zero-RAM shared exec ticket.
func TryAcquireExecSlot(ctx context.Context, cacheDir string) (*Lease, *abstract.Failure) {
	lease, _, f := acquireExec(ctx, cacheDir, 0, 0, true, true, false)
	return lease, f
}

func acquireExec(ctx context.Context, cacheDir string, claimMiB abstract.MiB, maxQueueWait time.Duration, noWait, ignoreRam, passExecWaits bool) (*Lease, time.Duration, *abstract.Failure) {
	if ctx == nil || maxQueueWait < 0 || (!ignoreRam && claimMiB <= 0) || (ignoreRam && claimMiB != 0) {
		return nil, 0, fail(abstract.ErrInvalidInput, false, "tickets: invalid context, claim_mib (%d), or max_queue_wait (%s)", claimMiB, maxQueueWait)
	}
	limits, err := LoadHostLimits(cacheDir)
	if err != nil {
		return nil, 0, failErr(err)
	}
	if ignoreRam {
		limits.MaxTotalRamMiB = 0
	}
	if limits.MaxTotalRamMiB > 0 && claimMiB > limits.MaxTotalRamMiB {
		return nil, 0, fail(abstract.ErrTotalRamExceeded, false, "tickets: claim %d MiB exceeds host max_total_ram_mib %d MiB", claimMiB, limits.MaxTotalRamMiB)
	}
	waitKind := "wait"
	if ignoreRam {
		waitKind = ""
	}
	return acquireLoop(ctx, cacheDir, maxQueueWait, noWait, waitKind, "exec-ram", claimMiB, nil, func(st scanState, myID string) bool {
		if st.execs > 0 || (!passExecWaits && st.execWaits > 0) {
			return false
		}
		if ignoreRam {
			return true
		}
		oldest := st.oldestSlotWaitID
		if st.execWaits == 0 || !passExecWaits {
			oldest = minID(oldest, st.oldestWaitID)
		}
		return isQueueHead(oldest, myID) && withinRamQuota(st, limits, claimMiB)
	})
}

func withinRamQuota(st scanState, limits abstract.HostLimits, eff abstract.MiB) bool {
	return limits.MaxTotalRamMiB == 0 || (st.reserved <= abstract.MiB(math.MaxInt64)-eff && st.reserved+eff <= limits.MaxTotalRamMiB)
}

func withinCheckQuotas(st scanState, limits abstract.HostLimits, eff abstract.MiB) bool {
	if limits.MaxConcurrentChecks > 0 && st.checks >= limits.MaxConcurrentChecks {
		return false
	}
	return withinRamQuota(st, limits, eff)
}

func minID(a, b string) string {
	if a == "" || (b != "" && b < a) {
		return b
	}
	return a
}

func isQueueHead(oldest, myID string) bool {
	return oldest == "" || (myID != "" && oldest >= myID)
}

// AcquireExclusive acquires an exclusive ticket after active sessions and checks
// drain, queuing an exec-wait ticket to stop new entrants from sneaking ahead.
func AcquireExclusive(ctx context.Context, cacheDir string, maxQueueWait time.Duration) (*Lease, time.Duration, *abstract.Failure) {
	return acquireExclusive(ctx, cacheDir, maxQueueWait, false)
}

// TryAcquireExclusive attempts a non-blocking exclusive ticket acquisition.
func TryAcquireExclusive(ctx context.Context, cacheDir string) (*Lease, *abstract.Failure) {
	lease, _, f := acquireExclusive(ctx, cacheDir, 0, true)
	return lease, f
}

func acquireExclusive(ctx context.Context, cacheDir string, maxQueueWait time.Duration, noWait bool) (*Lease, time.Duration, *abstract.Failure) {
	return acquireLoop(ctx, cacheDir, maxQueueWait, noWait, "exec-wait", "exec", 0, nil, func(st scanState, myID string) bool {
		return st.sessions == 0 && st.checks == 0 && st.sharedExecs == 0 && st.execs == 0 && isQueueHead(st.oldestExecWaitID, myID)
	})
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
	if err != nil || !exists {
		return snap, err
	}
	if !flockSupported {
		return Snapshot{}, errors.New("tickets: file locking is unsupported on this OS")
	}
	if gate, _, err := openAndLockGate(ticketsDir, modeRO, false); err == nil {
		defer gate.Close()
	} else if !errors.Is(err, os.ErrNotExist) {
		return Snapshot{}, err
	}
	st, err := scanTickets(ticketsDir, false)
	if err != nil {
		return Snapshot{}, err
	}
	snap.ActiveChecks, snap.ActiveExecs, snap.ReservedRamMiB, snap.ExclusiveActive = st.checks, st.sharedExecs, st.reserved, st.execs > 0
	return snap, nil
}

func acquireLoop(ctx context.Context, cacheDir string, maxWait time.Duration, noWait bool, waitKind, grantKind string, claim abstract.MiB, preCheck func() *abstract.Failure, canGrant func(scanState, string) bool) (*Lease, time.Duration, *abstract.Failure) {
	if ctx == nil || maxWait < 0 {
		return nil, 0, fail(abstract.ErrInvalidInput, false, "tickets: invalid context or max_queue_wait (%s)", maxWait)
	}
	if _, err := checkDir(cacheDir); err != nil {
		return nil, 0, failErr(err)
	}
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
	if _, err := checkDir(dir); err != nil {
		return nil, 0, failErr(err)
	}
	if err := os.MkdirAll(dir, 0o700); err != nil {
		return nil, 0, fail(abstract.ErrOther, false, "tickets: create dir: %v", err)
	}
	start := time.Now()
	deadline := start.Add(maxWait)
	var wf *os.File
	var wid, wp string
	var gateTimedOut bool
	defer func() {
		if wf == nil {
			return
		}
		if ctx.Err() != nil || gateTimedOut {
			if gate, busy, err := openAndLockGate(dir, modeRW, true); err == nil && !busy && gate != nil {
				defer gate.Close()
			}
			_ = removeHeld(wp, wf)
			return
		}
		_ = releaseTicket(dir, wp, wf)
	}()
	clearWait := func() {
		if wf != nil {
			_ = removeHeld(wp, wf)
			wf = nil
		}
	}
	abort := func(f *abstract.Failure) (*Lease, *abstract.Failure, bool) {
		clearWait()
		return nil, f, false
	}
	step := func() (*Lease, *abstract.Failure, bool) {
		gate, timedOut, err := lockGateBounded(ctx, dir, modeRWCreate, maxWait > 0, deadline, noWait)
		if err != nil {
			if f := failCtx(ctx); f != nil {
				return nil, f, false
			}
			return nil, failErr(err), false
		}
		if timedOut {
			gateTimedOut = true
			return nil, queueTimeoutFail(noWait, maxWait), false
		}
		defer gate.Close()
		if f := failCtx(ctx); f != nil {
			return abort(f)
		}
		if preCheck != nil {
			if f := preCheck(); f != nil {
				return abort(f)
			}
		}
		st, err := scanTickets(dir, true)
		if err != nil {
			return abort(failErr(err))
		}
		if f := failCtx(ctx); f != nil {
			return abort(f)
		}
		if canGrant(st, wid) {
			lf, _, lp, err := createTicket(dir, grantKind, claim)
			if err != nil {
				return abort(failErr(err))
			}
			clearWait()
			return &Lease{ticketsDir: dir, path: lp, file: lf, claimMiB: claim}, nil, false
		}
		if noWait || (maxWait > 0 && !time.Now().Before(deadline)) {
			return abort(queueTimeoutFail(noWait, maxWait))
		}
		if wf == nil && waitKind != "" {
			if wf, wid, wp, err = createTicket(dir, waitKind, claim); err != nil {
				return nil, failErr(err), false
			}
		}
		return nil, nil, true
	}
	for attempt := 0; ; attempt++ {
		if f := failCtx(ctx); f != nil {
			if attempt == 0 {
				return nil, 0, f
			}
			return nil, max(time.Since(start), 0), f
		}
		lease, f, retry := step()
		if !retry {
			if attempt == 0 && (f == nil || (f.Kind != abstract.ErrQueueTimedOut && f.Kind != abstract.ErrTimedOut && f.Kind != abstract.ErrCanceled)) {
				return lease, 0, f
			}
			return lease, max(time.Since(start), 0), f
		}
		waitFor := pollInterval
		if maxWait > 0 {
			rem := time.Until(deadline)
			if rem <= 0 {
				continue
			}
			waitFor = min(waitFor, rem)
		}
		if !sleepCtx(ctx, waitFor) {
			return nil, max(time.Since(start), 0), failCtx(ctx)
		}
	}
}

func queueTimeoutFail(noWait bool, maxWait time.Duration) *abstract.Failure {
	if noWait {
		return fail(abstract.ErrQueueTimedOut, true, "tickets: queue wait budget exhausted")
	}
	return fail(abstract.ErrQueueTimedOut, true, "tickets: queue wait timed out after %s", maxWait)
}

func parseTicketName(name string) (kind, id string) {
	if name == gateFileName {
		return "", ""
	}
	stem, ok := strings.CutSuffix(name, ".lock")
	if !ok {
		return "", ""
	}
	for _, k := range [...]string{".tmp", "exec-wait", "exec-ram", "slot-wait", "session", "exec", "check", "wait"} {
		if rest, cut := strings.CutPrefix(stem, k+"-"); cut {
			return k, rest
		}
	}
	return "", ""
}

func scanTickets(dir string, reap bool) (scanState, error) {
	entries, err := os.ReadDir(dir)
	if err != nil {
		return scanState{}, fmt.Errorf("tickets: read dir: %w", err)
	}
	var st scanState
	for _, e := range entries {
		name := e.Name()
		kind, id := parseTicketName(name)
		if kind == "" || (!reap && kind != "check" && kind != "exec-ram" && kind != "exec") {
			continue
		}
		path := filepath.Join(dir, name)
		f, err := openNoFollow(path, modeRO)
		if errors.Is(err, os.ErrNotExist) {
			continue
		}
		if err != nil {
			return scanState{}, fmt.Errorf("tickets: open %s: %w", name, err)
		}
		live, err := flockOp(f, reap, true)
		if err != nil {
			_ = f.Close()
			return scanState{}, fmt.Errorf("tickets: probe %s: %w", name, err)
		}
		if !live {
			if reap {
				err = removeHeld(path, f)
			} else {
				err = f.Close()
			}
			if err != nil {
				return scanState{}, fmt.Errorf("tickets: reap %s: %w", name, err)
			}
			continue
		}
		if kind == "check" || kind == "exec-ram" {
			data, rerr := io.ReadAll(io.LimitReader(f, maxTicketSize+1))
			_ = f.Close()
			var rec ticketRecord
			if rerr != nil || len(data) > maxTicketSize || json.Unmarshal(data, &rec) != nil || rec.Kind != kind || rec.ClaimMiB == nil || *rec.ClaimMiB < 0 {
				return scanState{}, fmt.Errorf("tickets: invalid ticket record in %s", name)
			}
			claim := *rec.ClaimMiB
			if st.reserved > abstract.MiB(math.MaxInt64)-claim {
				return scanState{}, fmt.Errorf("tickets: reserved RAM overflow reading %s", name)
			}
			st.reserved += claim
			if kind == "check" {
				st.checks++
			} else {
				st.sharedExecs++
			}
			continue
		}
		_ = f.Close()
		switch kind {
		case "session":
			st.sessions++
		case "exec":
			st.execs++
		case "wait":
			st.oldestWaitID = minID(st.oldestWaitID, id)
		case "slot-wait":
			st.oldestSlotWaitID = minID(st.oldestSlotWaitID, id)
		case "exec-wait":
			st.execWaits++
			st.oldestExecWaitID = minID(st.oldestExecWaitID, id)
		}
	}
	return st, nil
}

func createTicket(dir, kind string, claim abstract.MiB) (*os.File, string, string, error) {
	now := time.Now()
	var rb [4]byte
	_, _ = rand.Read(rb[:])
	id := fmt.Sprintf("%020d-%010d-%08d-%x", max(now.UnixNano(), 0), os.Getpid(), nextSeq.Add(1), rb)
	tmp, dst := filepath.Join(dir, ".tmp-"+id+".lock"), filepath.Join(dir, kind+"-"+id+".lock")
	data, err := json.Marshal(ticketRecord{Kind: kind, ClaimMiB: &claim, PID: os.Getpid(), StartedUnix: now.Unix()})
	if err != nil {
		return nil, "", "", err
	}
	f, err := openNoFollow(tmp, modeCreateExcl)
	if err != nil {
		return nil, "", "", err
	}
	if _, err = flockOp(f, true, false); err == nil {
		_, err = f.Write(append(data, '\n'))
	}
	// Ephemeral kernel-flock lease: exit drops flock and scanTickets reaps stale files.
	if err == nil {
		err = os.Rename(tmp, dst)
	}
	if err != nil {
		_ = removeHeld(tmp, f)
		return nil, "", "", err
	}
	return f, id, dst, nil
}

func openAndLockGate(dir string, mode openMode, nonBlock bool) (*os.File, bool, error) {
	path := filepath.Join(dir, gateFileName)
	for range 8 {
		f, err := openNoFollow(path, mode)
		if err != nil {
			return nil, false, err
		}
		busy, err := flockOp(f, mode != modeRO, nonBlock)
		if err != nil {
			_ = f.Close()
			return nil, false, err
		}
		if busy {
			_ = f.Close()
			return nil, true, nil
		}
		if samePathFile(path, f) {
			return f, false, nil
		}
		_ = f.Close()
	}
	return nil, false, errors.New("tickets: gate lock path changed concurrently")
}

// lockGateBounded honors ctx, noWait, and deadline, always trying one
// non-blocking probe first so uncontended checks succeed under tiny budgets.
func lockGateBounded(ctx context.Context, dir string, mode openMode, hasDeadline bool, deadline time.Time, noWait bool) (*os.File, bool, error) {
	if !noWait && !hasDeadline && ctx.Done() == nil {
		f, _, err := openAndLockGate(dir, mode, false)
		return f, false, err
	}
	for wait := time.Millisecond; ; wait = min(wait*2, pollInterval) {
		if err := ctx.Err(); err != nil {
			return nil, false, err
		}
		f, busy, err := openAndLockGate(dir, mode, true)
		if err != nil || !busy {
			return f, false, err
		}
		if noWait {
			return nil, true, nil
		}
		waitFor := wait
		if hasDeadline {
			rem := time.Until(deadline)
			if rem <= 0 {
				return nil, true, nil
			}
			waitFor = min(waitFor, rem)
		}
		if d, ok := ctx.Deadline(); ok {
			if rem := time.Until(d); rem > 0 {
				waitFor = min(waitFor, rem)
			}
		}
		if !sleepCtx(ctx, waitFor) {
			return nil, false, ctx.Err()
		}
	}
}

func sleepCtx(ctx context.Context, d time.Duration) bool {
	t := time.NewTimer(d)
	select {
	case <-ctx.Done():
		t.Stop()
		return false
	case <-t.C:
		return true
	}
}

func releaseTicket(dir, path string, f *os.File) error {
	gate, _, gerr := openAndLockGate(dir, modeRW, false)
	err := removeHeld(path, f)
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

func removeHeld(path string, f *os.File) error {
	var remErr error
	if samePathFile(path, f) {
		if err := os.Remove(path); err != nil && !errors.Is(err, os.ErrNotExist) {
			remErr = err
		}
	}
	if cerr := f.Close(); cerr != nil && remErr == nil {
		return cerr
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
