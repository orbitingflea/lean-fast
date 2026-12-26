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

type scanState struct {
	sessions, checks, execs, execWaits               int
	reserved                                         abstract.MiB
	oldestWaitID, oldestSlotWaitID, oldestExecWaitID string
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
}

// Release releases the session flock ticket. Release is idempotent and nil-safe.
func (s *Session) Release() error {
	if s == nil {
		return nil
	}
	s.released.Store(true)
	return s.lease.Release()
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
	lease, waited, f := acquireLoop(ctx, cacheDir, maxQueueWait, false, "", "session", 0, nil, func(st scanState, _ string) bool {
		return st.execs == 0 && (passExecWaits || st.execWaits == 0)
	})
	if f != nil {
		return nil, waited, f
	}
	return &Session{cacheDir: cacheDir, lease: lease}, waited, nil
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
	limits, err := LoadHostLimits(s.cacheDir)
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
	return acquireLoop(ctx, s.cacheDir, maxQueueWait, noWait, "slot-wait", "check", eff, checkActive, func(st scanState, myID string) bool {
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
	})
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
	return acquireLoop(ctx, cacheDir, maxQueueWait, false, "wait", "check", eff, nil, func(st scanState, myID string) bool {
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
	})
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
	return acquireLoop(ctx, cacheDir, maxQueueWait, noWait, "exec-wait", "exec", 0, nil, func(st scanState, myID string) bool {
		if st.sessions > 0 || st.checks > 0 || st.execs > 0 {
			return false
		}
		return (myID == "" && st.execWaits == 0) || (myID != "" && (st.oldestExecWaitID == "" || st.oldestExecWaitID >= myID))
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
	st, err := scanTickets(ticketsDir, false)
	if err != nil {
		return Snapshot{}, err
	}
	snap.ActiveChecks, snap.ReservedRamMiB, snap.ExclusiveActive = st.checks, st.reserved, st.execs > 0
	return snap, nil
}

func acquireLoop(ctx context.Context, cacheDir string, maxWait time.Duration, noWait bool, waitKind, grantKind string, claim abstract.MiB, preCheck func() *abstract.Failure, canGrant func(scanState, string) bool) (*Lease, time.Duration, *abstract.Failure) {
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
	var wn, wp string
	defer func() {
		if wf == nil {
			return
		}
		if ctx.Err() != nil {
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
	step := func() (*Lease, *abstract.Failure, bool) {
		gate, err := lockGateCtx(ctx, dir, modeRWCreate)
		if err != nil {
			if f := failCtx(ctx); f != nil {
				return nil, f, false
			}
			return nil, failErr(err), false
		}
		defer gate.Close()
		if f := failCtx(ctx); f != nil {
			clearWait()
			return nil, f, false
		}
		if preCheck != nil {
			if f := preCheck(); f != nil {
				clearWait()
				return nil, f, false
			}
		}
		st, err := scanTickets(dir, true)
		if err != nil {
			return nil, failErr(err), false
		}
		if f := failCtx(ctx); f != nil {
			clearWait()
			return nil, f, false
		}
		if canGrant(st, ticketID(wn, waitKind)) {
			lf, _, lp, err := createTicket(dir, grantKind, claim)
			if err != nil {
				return nil, failErr(err), false
			}
			clearWait()
			return &Lease{ticketsDir: dir, path: lp, file: lf, claimMiB: claim}, nil, false
		}
		if noWait || (maxWait > 0 && !time.Now().Before(deadline)) {
			clearWait()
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
		return nil, nil, true
	}
	for attempt := 0; ; attempt++ {
		if f := failCtx(ctx); f != nil {
			if attempt == 0 {
				return nil, 0, f
			}
			return nil, max(time.Since(start), 0), f
		}
		lease, failure, retry := step()
		if !retry {
			if attempt == 0 && (failure == nil || (failure.Kind != abstract.ErrQueueTimedOut && failure.Kind != abstract.ErrTimedOut && failure.Kind != abstract.ErrCanceled)) {
				return lease, 0, failure
			}
			return lease, max(time.Since(start), 0), failure
		}
		waitFor := pollInterval
		if maxWait > 0 {
			if rem := time.Until(deadline); rem <= 0 {
				continue
			} else if rem < waitFor {
				waitFor = rem
			}
		}
		t := time.NewTimer(waitFor)
		select {
		case <-ctx.Done():
			t.Stop()
			return nil, max(time.Since(start), 0), failCtx(ctx)
		case <-t.C:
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

func scanTickets(dir string, reap bool) (scanState, error) {
	entries, err := os.ReadDir(dir)
	if err != nil {
		return scanState{}, fmt.Errorf("tickets: read dir: %w", err)
	}
	var st scanState
	for _, e := range entries {
		name := e.Name()
		kind := ticketKindOf(name)
		if kind == "" || (!reap && kind != "check" && kind != "exec") {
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
		if kind == "check" {
			data, rerr := io.ReadAll(io.LimitReader(f, maxTicketSize+1))
			_ = f.Close()
			var rec ticketRecord
			if rerr != nil || len(data) > maxTicketSize || json.Unmarshal(data, &rec) != nil || rec.Kind != "check" || rec.ClaimMiB < 0 {
				return scanState{}, fmt.Errorf("tickets: invalid ticket record in %s", name)
			}
			if st.reserved > abstract.MiB(math.MaxInt64)-rec.ClaimMiB {
				return scanState{}, fmt.Errorf("tickets: reserved RAM overflow reading %s", name)
			}
			st.reserved += rec.ClaimMiB
			st.checks++
			continue
		}
		_ = f.Close()
		id := ticketID(name, kind)
		switch kind {
		case "session":
			st.sessions++
		case "exec":
			st.execs++
		case "wait":
			if st.oldestWaitID == "" || id < st.oldestWaitID {
				st.oldestWaitID = id
			}
		case "slot-wait":
			if st.oldestSlotWaitID == "" || id < st.oldestSlotWaitID {
				st.oldestSlotWaitID = id
			}
		case "exec-wait":
			st.execWaits++
			if st.oldestExecWaitID == "" || id < st.oldestExecWaitID {
				st.oldestExecWaitID = id
			}
		}
	}
	return st, nil
}

func createTicket(dir, kind string, claim abstract.MiB) (*os.File, string, string, error) {
	now := time.Now()
	var rb [4]byte
	if _, err := rand.Read(rb[:]); err != nil {
		return nil, "", "", fmt.Errorf("tickets: random id: %w", err)
	}
	id := fmt.Sprintf("%020d-%010d-%08d-%x", max(now.UnixNano(), 0), os.Getpid(), nextSeq.Add(1), rb)
	name := kind + "-" + id + ".lock"
	tmp, dst := filepath.Join(dir, ".tmp-"+id+".lock"), filepath.Join(dir, name)
	data, err := json.Marshal(ticketRecord{Kind: kind, ClaimMiB: claim, PID: os.Getpid(), StartedUnix: now.Unix()})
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
	// Ticket files are ephemeral kernel-flock leases: process exit or reboot
	// drops the flock and scanTickets reaps unlocked files, so fsync adds no
	// crash safety while stalling every ticket creation behind disk I/O.
	if err == nil {
		err = os.Rename(tmp, dst)
	}
	if err != nil {
		_ = removeHeld(tmp, f)
		return nil, "", "", err
	}
	return f, name, dst, nil
}

func lockGate(dir string, mode openMode) (*os.File, error) {
	return lockGateCtx(context.Background(), dir, mode)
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

func lockGateCtx(ctx context.Context, dir string, mode openMode) (*os.File, error) {
	if ctx == nil || ctx.Done() == nil {
		f, _, err := openAndLockGate(dir, mode, false)
		return f, err
	}
	wait := time.Millisecond
	for {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		f, busy, err := openAndLockGate(dir, mode, true)
		if err != nil || !busy {
			return f, err
		}
		waitFor := wait
		if d, ok := ctx.Deadline(); ok {
			if rem := time.Until(d); rem > 0 && rem < waitFor {
				waitFor = rem
			}
		}
		t := time.NewTimer(waitFor)
		select {
		case <-ctx.Done():
			t.Stop()
			return nil, ctx.Err()
		case <-t.C:
		}
		if wait < pollInterval {
			wait = min(wait*2, pollInterval)
		}
	}
}

func releaseTicket(dir, path string, f *os.File) error {
	gate, gerr := lockGate(dir, modeRW)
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
