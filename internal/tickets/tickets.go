package tickets

import (
	"context"
	"crypto/rand"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/rattlepolicy"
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

type liveTicket struct {
	name     string
	claimMiB abstract.MiB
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
	live, err := scanTickets(ctx, dir, true)
	if err != nil {
		return nil, failErr(err)
	}
	if f := failCtx(ctx); f != nil {
		return nil, f
	}
	var grant bool
	tag, err := rattlepolicy.Query(ctx, formatLiveCmd("TD upgrade-exclusive 0 0 0 -", live), &grant)
	if err != nil || tag != "OK" {
		if err != nil {
			return nil, failErr(err)
		}
		return nil, failErr(fmt.Errorf("tickets: policy TD failed: %s", tag))
	}
	if !grant {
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
	return acquireSession(ctx, cacheDir, maxQueueWait, "session")
}

// AcquireJobSession waits only for an active exclusive lease (not waiters).
func AcquireJobSession(ctx context.Context, cacheDir string, maxQueueWait time.Duration) (*Session, time.Duration, *abstract.Failure) {
	return acquireSession(ctx, cacheDir, maxQueueWait, "job-session")
}

func acquireSession(ctx context.Context, cacheDir string, maxQueueWait time.Duration, op string) (*Session, time.Duration, *abstract.Failure) {
	lease, waited, f := acquireOp(ctx, cacheDir, op, 0, maxQueueWait, false, false, nil)
	if f != nil {
		return nil, waited, f
	}
	return &Session{cacheDir: cacheDir, lease: lease}, waited, nil
}

// AcquireCheck acquires a check RAM slot in Session without waiting on exec-wait.
func (s *Session) AcquireCheck(ctx context.Context, claimMiB abstract.MiB, maxQueueWait time.Duration) (*Lease, time.Duration, *abstract.Failure) {
	return s.acquire(ctx, "check-session", claimMiB, maxQueueWait, false)
}

// TryAcquireCheck attempts a non-blocking check RAM slot in Session.
func (s *Session) TryAcquireCheck(ctx context.Context, claimMiB abstract.MiB) (*Lease, *abstract.Failure) {
	lease, _, f := s.acquire(ctx, "check-session", claimMiB, 0, true)
	return lease, f
}

// AcquireConcurrencySlot acquires a zero-RAM check slot ignoring max_total_ram_mib.
func (s *Session) AcquireConcurrencySlot(ctx context.Context, maxQueueWait time.Duration) (*Lease, time.Duration, *abstract.Failure) {
	return s.acquire(ctx, "conc-slot", 0, maxQueueWait, false)
}

// TryAcquireConcurrencySlot attempts a non-blocking zero-RAM concurrency slot.
func (s *Session) TryAcquireConcurrencySlot(ctx context.Context) (*Lease, *abstract.Failure) {
	lease, _, f := s.acquire(ctx, "conc-slot", 0, 0, true)
	return lease, f
}

func (s *Session) acquire(ctx context.Context, op string, claimMiB abstract.MiB, maxQueueWait time.Duration, noWait bool) (*Lease, time.Duration, *abstract.Failure) {
	if s == nil || s.lease == nil || s.released.Load() {
		return nil, 0, fail(abstract.ErrInvalidInput, false, "tickets: session is nil or already released")
	}
	return acquireOp(ctx, s.cacheDir, op, claimMiB, maxQueueWait, noWait, true, func() *abstract.Failure {
		if s.released.Load() {
			return fail(abstract.ErrInvalidInput, false, "tickets: session already released")
		}
		return nil
	})
}

// AcquireCheck acquires a standalone shared check ticket under cacheDir/tickets.
// Claims above MaxTotalRamMiB fail fast; claimMiB == 0 defaults to MaxTotalRamMiB.
func AcquireCheck(ctx context.Context, cacheDir string, claimMiB abstract.MiB, maxQueueWait time.Duration) (*Lease, time.Duration, *abstract.Failure) {
	return acquireOp(ctx, cacheDir, "check", claimMiB, maxQueueWait, false, true, nil)
}

// AcquireExec acquires a shared RAM-budgeted exec ticket under cacheDir/tickets.
func AcquireExec(ctx context.Context, cacheDir string, claimMiB abstract.MiB, maxQueueWait time.Duration) (*Lease, time.Duration, *abstract.Failure) {
	return acquireOp(ctx, cacheDir, "exec", claimMiB, maxQueueWait, false, true, nil)
}

// AcquireJobExec acquires a shared RAM-budgeted exec ticket inside a memrun job.
func AcquireJobExec(ctx context.Context, cacheDir string, claimMiB abstract.MiB, maxQueueWait time.Duration) (*Lease, time.Duration, *abstract.Failure) {
	return acquireOp(ctx, cacheDir, "job-exec", claimMiB, maxQueueWait, false, true, nil)
}

// AcquireExecSlot acquires a zero-RAM shared exec ticket.
func AcquireExecSlot(ctx context.Context, cacheDir string, maxQueueWait time.Duration) (*Lease, time.Duration, *abstract.Failure) {
	return acquireOp(ctx, cacheDir, "exec-slot", 0, maxQueueWait, false, true, nil)
}

// TryAcquireExecSlot attempts a non-blocking zero-RAM shared exec ticket.
func TryAcquireExecSlot(ctx context.Context, cacheDir string) (*Lease, *abstract.Failure) {
	lease, _, f := acquireOp(ctx, cacheDir, "exec-slot", 0, 0, true, true, nil)
	return lease, f
}

// AcquireExclusive acquires an exclusive ticket after active sessions and checks drain.
func AcquireExclusive(ctx context.Context, cacheDir string, maxQueueWait time.Duration) (*Lease, time.Duration, *abstract.Failure) {
	return acquireOp(ctx, cacheDir, "exclusive", 0, maxQueueWait, false, false, nil)
}

// TryAcquireExclusive attempts a non-blocking exclusive ticket acquisition.
func TryAcquireExclusive(ctx context.Context, cacheDir string) (*Lease, *abstract.Failure) {
	lease, _, f := acquireOp(ctx, cacheDir, "exclusive", 0, 0, true, false, nil)
	return lease, f
}

// Inspect returns live ticket reservations read-only without modifying cacheDir.
func Inspect(cacheDir string) (Snapshot, error) {
	return InspectContext(context.Background(), cacheDir)
}

// InspectContext is Inspect bounded by ctx.
func InspectContext(ctx context.Context, cacheDir string) (Snapshot, error) {
	if err := ctx.Err(); err != nil {
		return Snapshot{}, err
	}
	limits, err := loadHostLimits(ctx, cacheDir)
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
	live, err := scanTickets(ctx, ticketsDir, false)
	if err != nil {
		return Snapshot{}, err
	}
	if len(live) == 0 {
		return snap, nil
	}
	var reserved, excl int64
	tag, err := rattlepolicy.Query(ctx, formatLiveCmd("TI", live), &snap.ActiveChecks, &snap.ActiveExecs, &reserved, &excl)
	if err != nil {
		return Snapshot{}, err
	}
	if tag != "OK" {
		return Snapshot{}, fmt.Errorf("tickets: reserved RAM overflow or policy error (%s)", tag)
	}
	snap.ReservedRamMiB, snap.ExclusiveActive = abstract.MiB(reserved), excl > 0
	return snap, nil
}

func acquireOp(ctx context.Context, cacheDir, op string, claim abstract.MiB, maxWait time.Duration, noWait, loadLimits bool, preCheck func() *abstract.Failure) (*Lease, time.Duration, *abstract.Failure) {
	if ctx == nil || maxWait < 0 {
		return nil, 0, fail(abstract.ErrInvalidInput, false, "tickets: invalid context or max_queue_wait (%s)", maxWait)
	}
	var limits abstract.HostLimits
	if loadLimits {
		var err error
		if limits, err = loadHostLimits(ctx, cacheDir); err != nil {
			return nil, 0, failErr(err)
		}
	} else if _, err := checkDir(cacheDir); err != nil {
		return nil, 0, failErr(err)
	}
	var effRaw int64
	var waitKind, grantKind string
	tag, err := rattlepolicy.Query(ctx, fmt.Sprintf("TV %s %d %d", op, claim, limits.MaxTotalRamMiB), &effRaw, &waitKind, &grantKind)
	if err != nil {
		return nil, 0, failErr(err)
	}
	if tag == "ERR invalid_input" {
		return nil, 0, fail(abstract.ErrInvalidInput, false, "tickets: invalid claim_mib (%d) for %s", claim, op)
	}
	if tag == "ERR total_ram_exceeded" {
		return nil, 0, fail(abstract.ErrTotalRamExceeded, false, "tickets: claim %d MiB exceeds host max_total_ram_mib %d MiB", claim, limits.MaxTotalRamMiB)
	}
	if tag != "OK" {
		return nil, 0, failErr(fmt.Errorf("tickets: policy TV failed: %s", tag))
	}
	eff := abstract.MiB(effRaw)
	if waitKind == "-" {
		waitKind = ""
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
		live, err := scanTickets(ctx, dir, true)
		if err != nil {
			return abort(failErr(err))
		}
		if f := failCtx(ctx); f != nil {
			return abort(f)
		}
		var grant bool
		prefix := fmt.Sprintf("TD %s %d %d %d %s", op, claim, limits.MaxTotalRamMiB, limits.MaxConcurrentChecks, rattlepolicy.EncodeHexOrDash([]byte(wid)))
		tag, err := rattlepolicy.Query(ctx, formatLiveCmd(prefix, live), &grant)
		if err != nil || tag != "OK" {
			if err != nil {
				return abort(failErr(err))
			}
			return abort(failErr(fmt.Errorf("tickets: reserved RAM overflow or policy error (%s)", tag)))
		}
		if grant {
			lf, _, lp, err := createTicket(dir, grantKind, eff)
			if err != nil {
				return abort(failErr(err))
			}
			clearWait()
			return &Lease{ticketsDir: dir, path: lp, file: lf, claimMiB: eff}, nil, false
		}
		if noWait || (maxWait > 0 && !time.Now().Before(deadline)) {
			return abort(queueTimeoutFail(noWait, maxWait))
		}
		if wf == nil && waitKind != "" {
			if wf, wid, wp, err = createTicket(dir, waitKind, eff); err != nil {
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

func formatLiveCmd(prefix string, live []liveTicket) string {
	var sb strings.Builder
	fmt.Fprintf(&sb, "%s %d", prefix, len(live))
	for _, t := range live {
		sb.WriteByte(' ')
		sb.WriteString(rattlepolicy.EncodeHexOrDash([]byte(t.name)))
		sb.WriteByte(' ')
		sb.WriteString(strconv.FormatInt(int64(t.claimMiB), 10))
	}
	return sb.String()
}

func queueTimeoutFail(noWait bool, maxWait time.Duration) *abstract.Failure {
	if noWait {
		return fail(abstract.ErrQueueTimedOut, true, "tickets: queue wait budget exhausted")
	}
	return fail(abstract.ErrQueueTimedOut, true, "tickets: queue wait timed out after %s", maxWait)
}

func scanTickets(ctx context.Context, dir string, reap bool) ([]liveTicket, error) {
	entries, err := os.ReadDir(dir)
	if err != nil {
		return nil, fmt.Errorf("tickets: read dir: %w", err)
	}
	if len(entries) == 0 {
		return nil, nil
	}
	var sb strings.Builder
	fmt.Fprintf(&sb, "TP %s %d", rattlepolicy.BoolArg(reap), len(entries))
	for _, e := range entries {
		sb.WriteByte(' ')
		sb.WriteString(rattlepolicy.EncodeHexOrDash([]byte(e.Name())))
	}
	resp, err := rattlepolicy.Call(ctx, sb.String())
	if err != nil {
		return nil, err
	}
	actions, err := rattlepolicy.ParseOKFields(resp, len(entries))
	if err != nil {
		return nil, err
	}
	live := make([]liveTicket, 0, len(entries))
	for i, e := range entries {
		action := actions[i]
		if action == "-" {
			continue
		}
		name := e.Name()
		path := filepath.Join(dir, name)
		f, err := openNoFollow(path, modeRO)
		if errors.Is(err, os.ErrNotExist) {
			continue
		}
		if err != nil {
			return nil, fmt.Errorf("tickets: open %s: %w", name, err)
		}
		held, err := flockOp(f, reap, true)
		if err != nil {
			_ = f.Close()
			return nil, fmt.Errorf("tickets: probe %s: %w", name, err)
		}
		if !held {
			if reap {
				err = removeHeld(path, f)
			} else {
				err = f.Close()
			}
			if err != nil {
				return nil, fmt.Errorf("tickets: reap %s: %w", name, err)
			}
			continue
		}
		var claim abstract.MiB
		if action == "check" || action == "exec-ram" {
			data, rerr := io.ReadAll(io.LimitReader(f, maxTicketSize+1))
			_ = f.Close()
			var rec ticketRecord
			if rerr != nil || len(data) > maxTicketSize || json.Unmarshal(data, &rec) != nil || rec.Kind != action || rec.ClaimMiB == nil || *rec.ClaimMiB < 0 {
				return nil, fmt.Errorf("tickets: invalid ticket record in %s", name)
			}
			claim = *rec.ClaimMiB
		} else {
			_ = f.Close()
		}
		live = append(live, liveTicket{name: name, claimMiB: claim})
	}
	return live, nil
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
	if errors.Is(err, context.DeadlineExceeded) {
		return fail(abstract.ErrTimedOut, true, "tickets: context deadline exceeded while waiting for ticket")
	}
	if errors.Is(err, context.Canceled) {
		return fail(abstract.ErrCanceled, false, "tickets: canceled while waiting for ticket")
	}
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
