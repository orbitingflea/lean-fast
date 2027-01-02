//go:build formal

package tickets

import (
	"context"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
)

func countPref(t *testing.T, dir, pref string) int {
	t.Helper()
	entries, err := os.ReadDir(filepath.Join(dir, ticketsSubdir))
	if errors.Is(err, os.ErrNotExist) {
		return 0
	}
	if err != nil {
		t.Fatalf("read tickets dir: %v", err)
	}
	n := 0
	for _, e := range entries {
		if strings.HasPrefix(e.Name(), pref) {
			n++
		}
	}
	return n
}

func waitPref(t *testing.T, dir, pref string, want int) {
	t.Helper()
	for dl := time.Now().Add(3 * time.Second); time.Now().Before(dl); time.Sleep(time.Millisecond) {
		if countPref(t, dir, pref) >= want {
			return
		}
	}
	t.Fatalf("timeout waiting for %d %q ticket(s)", want, pref)
}

func setLimits(t *testing.T, dir string, maxC int, maxR abstract.MiB) {
	t.Helper()
	if err := os.WriteFile(filepath.Join(dir, HostLimitsFile), []byte(fmt.Sprintf(`{"max_concurrent_checks":%d,"max_total_ram_mib":%d}`, maxC, maxR)), 0o600); err != nil {
		t.Fatal(err)
	}
}

func acquireAny(kind string, ctx context.Context, dir string, s *Session, claim abstract.MiB, wait time.Duration) (func() error, abstract.MiB, *abstract.Failure) {
	switch kind {
	case "session":
		x, _, f := AcquireSession(ctx, dir, wait)
		return x.Release, 0, f
	case "job-session":
		x, _, f := AcquireJobSession(ctx, dir, wait)
		return x.Release, 0, f
	case "check":
		l, _, f := AcquireCheck(ctx, dir, claim, wait)
		return l.Release, l.ClaimMiB(), f
	case "slot":
		l, _, f := s.AcquireCheck(ctx, claim, wait)
		return l.Release, l.ClaimMiB(), f
	case "conc":
		l, _, f := s.AcquireConcurrencySlot(ctx, wait)
		return l.Release, l.ClaimMiB(), f
	case "exec-ram":
		l, _, f := AcquireExec(ctx, dir, claim, wait)
		return l.Release, l.ClaimMiB(), f
	case "job-exec":
		l, _, f := AcquireJobExec(ctx, dir, claim, wait)
		return l.Release, l.ClaimMiB(), f
	case "exec-slot":
		l, _, f := AcquireExecSlot(ctx, dir, wait)
		return l.Release, l.ClaimMiB(), f
	default:
		l, _, f := AcquireExclusive(ctx, dir, wait)
		return l.Release, l.ClaimMiB(), f
	}
}

type manualDeadlineCtx struct {
	context.Context
	done chan struct{}
	once sync.Once
}

func newManualDeadlineCtx(parent context.Context) *manualDeadlineCtx {
	return &manualDeadlineCtx{Context: parent, done: make(chan struct{})}
}

func (c *manualDeadlineCtx) Done() <-chan struct{} { return c.done }

func (c *manualDeadlineCtx) Err() error {
	select {
	case <-c.done:
		return context.DeadlineExceeded
	default:
		return nil
	}
}

func (c *manualDeadlineCtx) expire() { c.once.Do(func() { close(c.done) }) }

func holdTicket(t *testing.T, dir, kind string, claim abstract.MiB) func() {
	t.Helper()
	tdir := filepath.Join(dir, ticketsSubdir)
	if err := os.MkdirAll(tdir, 0o700); err != nil {
		t.Fatal(err)
	}
	f, _, p, err := createTicket(tdir, kind, claim)
	if err != nil {
		t.Fatal(err)
	}
	return func() {
		if err := releaseTicket(tdir, p, f); err != nil {
			t.Errorf("release held %s ticket: %v", kind, err)
		}
	}
}

func spawnWaiter(t *testing.T, dir, pref, kind string, s *Session, claim abstract.MiB) func() {
	t.Helper()
	want := countPref(t, dir, pref) + 1
	ctx, cancel := context.WithCancel(context.Background())
	done := make(chan *abstract.Failure, 1)
	go func() { rel, _, f := acquireAny(kind, ctx, dir, s, claim, 0); _ = rel(); done <- f }()
	for dl := time.Now().Add(3 * time.Second); time.Now().Before(dl); time.Sleep(time.Millisecond) {
		if countPref(t, dir, pref) >= want {
			return func() { cancel(); <-done }
		}
		select {
		case f := <-done:
			cancel()
			t.Fatalf("waiter %q exited early: %+v", pref, f)
		default:
		}
	}
	cancel()
	<-done
	t.Fatalf("timeout waiting for blocked %q", pref)
	return nil
}

func assertFail(t *testing.T, tag string, f *abstract.Failure, k abstract.ErrorKind, r bool) {
	t.Helper()
	if f == nil || f.Kind != k || f.Retryable != r {
		t.Fatalf("%s: got %+v, want {%s retry=%v}", tag, f, k, r)
	}
}

func assertLease(t *testing.T, tag string, l *Lease, f *abstract.Failure, ok bool, k abstract.ErrorKind, r bool, claim abstract.MiB) {
	t.Helper()
	if ok {
		if f != nil || l == nil || l.ClaimMiB() != claim {
			_ = l.Release()
			t.Fatalf("%s: got (lease=%v claim=%d fail=%+v), want grant claim=%d", tag, l != nil, l.ClaimMiB(), f, claim)
		}
		return
	}
	if l != nil {
		_ = l.Release()
		t.Fatalf("%s: unexpected grant, want %s", tag, k)
	}
	assertFail(t, tag, f, k, r)
}

// TestFormalTicketsAdmissionAndQuotas verifies I1 (exclusivity/session admission),
// I2 (concurrency/RAM quotas + Inspect), and I3 (queue-jumping) on real locks/waiters.
func TestFormalTicketsAdmissionAndQuotas(t *testing.T) {
	if !flockSupported {
		t.Skip("flock unsupported on this OS")
	}
	cases := []struct {
		name                                        string
		maxC                                        int
		maxR                                        abstract.MiB
		exec, sess, extraSess, w, sw, ew, swapAfter bool
		checks                                      []abstract.MiB
		execRam                                     []abstract.MiB
		execSlot                                    int
	}{
		{"empty_unbounded", 0, 0, false, false, false, false, false, false, false, nil, nil, 0},
		{"empty_bounded", 2, 4, false, false, false, false, false, false, false, nil, nil, 0},
		{"sess_only", 2, 4, false, true, false, false, false, false, false, nil, nil, 0},
		{"two_sessions", 2, 4, false, true, true, false, false, false, false, nil, nil, 0},
		{"execwait_only", 2, 4, false, false, false, false, false, true, false, nil, nil, 0},
		{"exec_only", 2, 4, true, false, false, false, false, false, false, nil, nil, 0},
		{"exec_execwait_wait", 2, 4, true, false, false, true, false, true, false, nil, nil, 0},
		{"sess_execwait", 2, 4, false, true, false, false, false, true, false, nil, nil, 0},
		{"sess_1check", 2, 4, false, true, false, false, false, false, false, []abstract.MiB{2}, nil, 0},
		{"sess_1check_execwait", 2, 4, false, true, false, false, false, true, false, []abstract.MiB{2}, nil, 0},
		{"sess_partialram_wait", 2, 4, false, true, false, true, false, false, false, []abstract.MiB{2}, nil, 0},
		{"sess_partialram_slotwait", 2, 4, false, true, false, false, true, false, false, []abstract.MiB{2}, nil, 0},
		{"sess_fullconc", 2, 4, false, true, false, false, false, false, false, []abstract.MiB{1, 1}, nil, 0},
		{"sess_wait_and_execwait", 2, 4, false, true, false, true, false, true, true, []abstract.MiB{4}, nil, 0},
		{"standalone_execwait", 1, 4, false, false, false, false, false, true, false, []abstract.MiB{2}, nil, 0},
		{"execram_only", 2, 4, false, false, false, false, false, false, false, nil, []abstract.MiB{2}, 0},
		{"execram_sess", 2, 4, false, true, false, false, false, false, false, nil, []abstract.MiB{2}, 0},
		{"execram_fullram", 2, 4, false, false, false, false, false, false, false, nil, []abstract.MiB{4}, 0},
		{"execslot_only", 2, 4, false, false, false, false, false, false, false, nil, nil, 1},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			dir, ctx := t.TempDir(), context.Background()
			setLimits(t, dir, c.maxC, c.maxR)
			var execL *Lease
			var sess, sess2 *Session
			var held []*Lease
			var heldExecs []*Lease
			var stops []func()
			var res abstract.MiB
			defer func() {
				for _, s := range stops {
					s()
				}
				for _, l := range heldExecs {
					_ = l.Release()
				}
				for _, l := range held {
					_ = l.Release()
				}
				_ = sess2.Release()
				_ = sess.Release()
				_ = execL.Release()
			}()
			must := func(f *abstract.Failure) {
				if f != nil {
					t.Fatal(f)
				}
			}
			if c.exec {
				var f *abstract.Failure
				execL, _, f = AcquireExclusive(ctx, dir, 0)
				must(f)
			}
			if c.sess {
				var f *abstract.Failure
				sess, _, f = AcquireSession(ctx, dir, 0)
				must(f)
			}
			if c.extraSess {
				var f *abstract.Failure
				sess2, _, f = AcquireSession(ctx, dir, 0)
				must(f)
			}
			for _, m := range c.checks {
				var l *Lease
				var f *abstract.Failure
				if sess != nil {
					l, _, f = sess.AcquireCheck(ctx, m, 0)
				} else {
					l, _, f = AcquireCheck(ctx, dir, m, 0)
				}
				must(f)
				held, res = append(held, l), res+m
			}
			for _, m := range c.execRam {
				l, _, f := AcquireExec(ctx, dir, m, 0)
				must(f)
				heldExecs, res = append(heldExecs, l), res+m
			}
			for range c.execSlot {
				l, _, f := AcquireExecSlot(ctx, dir, 0)
				must(f)
				heldExecs = append(heldExecs, l)
			}
			for _, w := range []struct {
				on         bool
				pref, kind string
				claim      abstract.MiB
			}{{c.w, "wait-", "check", 4}, {c.sw, "slot-wait-", "slot", 4}, {c.ew, "exec-wait-", "exec", 0}} {
				if !w.on {
					continue
				}
				if w.kind == "exec" && !c.exec && !c.sess && len(held) == 0 && len(heldExecs) == 0 {
					stops = append(stops, holdTicket(t, dir, "exec-wait", 0))
					continue
				}
				stops = append(stops, spawnWaiter(t, dir, w.pref, w.kind, sess, w.claim))
			}
			if c.swapAfter {
				_ = held[0].Release()
				l, f := sess.TryAcquireCheck(ctx, 2)
				must(f)
				held, res = []*Lease{l}, 2
			}
			if snap, err := Inspect(dir); err != nil || snap.ActiveChecks != len(held) || snap.ActiveExecs != len(heldExecs) || snap.ReservedRamMiB != res || snap.ExclusiveActive != c.exec {
				t.Fatalf("I2 Inspect=%+v (err=%v), want checks=%d execs=%d ram=%d exec=%v", snap, err, len(held), len(heldExecs), res, c.exec)
			}
			for _, sp := range []struct {
				kind string
				want bool
			}{{"session", !c.exec && !c.ew}, {"job-session", !c.exec}} {
				rel, _, f := acquireAny(sp.kind, ctx, dir, nil, 0, time.Nanosecond)
				_ = rel()
				if sp.want {
					must(f)
				} else {
					assertFail(t, "I1 "+sp.kind, f, abstract.ErrQueueTimedOut, true)
				}
			}
			lEx, fEx := TryAcquireExclusive(ctx, dir)
			assertLease(t, "I1 TryAcquireExclusive", lEx, fEx, !c.exec && !c.sess && len(held) == 0 && len(heldExecs) == 0 && !c.ew, abstract.ErrQueueTimedOut, true, 0)
			_ = lEx.Release()

			for _, inSess := range []bool{false, true} {
				if inSess && sess == nil {
					continue
				}
				for _, cl := range []abstract.MiB{-1, 0, 1, 2, 4, 5} {
					l, f := func() (*Lease, *abstract.Failure) {
						if inSess {
							return sess.TryAcquireCheck(ctx, cl)
						}
						l, _, f := AcquireCheck(ctx, dir, cl, time.Nanosecond)
						return l, f
					}()
					tag := fmt.Sprintf("I1-I3 inSess=%v(%d)", inSess, cl)
					switch {
					case cl < 0:
						assertLease(t, tag, l, f, false, abstract.ErrInvalidInput, false, 0)
					case c.maxR > 0 && cl > c.maxR:
						assertLease(t, tag, l, f, false, abstract.ErrTotalRamExceeded, false, 0)
					default:
						eff := cl
						if eff == 0 && c.maxR > 0 {
							eff = c.maxR
						}
						blocked := c.ew || c.w || c.sw
						if inSess {
							blocked = c.sw || (!c.ew && c.w)
						}
						ok := !c.exec && !blocked && (c.maxC == 0 || len(held) < c.maxC) && (c.maxR == 0 || res+eff <= c.maxR)
						assertLease(t, tag, l, f, ok, abstract.ErrQueueTimedOut, true, eff)
						if l != nil {
							if s2, err := Inspect(dir); err != nil || s2.ActiveChecks != len(held)+1 || s2.ReservedRamMiB != res+eff {
								_ = l.Release()
								t.Fatalf("I2 post-grant Inspect=%+v err=%v", s2, err)
							}
							_ = l.Release()
						}
					}
				}
			}
			for _, cl := range []abstract.MiB{-1, 0, 1, 2, 4, 5} {
				for _, passEW := range []bool{false, true} {
					l, f := func() (*Lease, *abstract.Failure) {
						if passEW {
							l, _, f := AcquireJobExec(ctx, dir, cl, time.Nanosecond)
							return l, f
						}
						l, _, f := AcquireExec(ctx, dir, cl, time.Nanosecond)
						return l, f
					}()
					tag := fmt.Sprintf("I1-I3 exec(passEW=%v,%d)", passEW, cl)
					switch {
					case cl <= 0:
						assertLease(t, tag, l, f, false, abstract.ErrInvalidInput, false, 0)
					case c.maxR > 0 && cl > c.maxR:
						assertLease(t, tag, l, f, false, abstract.ErrTotalRamExceeded, false, 0)
					default:
						blocked := c.ew || c.w || c.sw
						if passEW {
							blocked = c.sw || (!c.ew && c.w)
						}
						ok := !c.exec && !blocked && (c.maxR == 0 || res+cl <= c.maxR)
						assertLease(t, tag, l, f, ok, abstract.ErrQueueTimedOut, true, cl)
						if l != nil {
							if s2, err := Inspect(dir); err != nil || s2.ActiveChecks != len(held) || s2.ActiveExecs != len(heldExecs)+1 || s2.ReservedRamMiB != res+cl {
								_ = l.Release()
								t.Fatalf("I2 post-exec-grant Inspect=%+v err=%v", s2, err)
							}
							_ = l.Release()
						}
					}
				}
			}
			lexSlot, fexSlot := TryAcquireExecSlot(ctx, dir)
			assertLease(t, "I1-I2 TryAcquireExecSlot", lexSlot, fexSlot, !c.exec && !c.ew, abstract.ErrQueueTimedOut, true, 0)
			if lexSlot != nil {
				if s2, err := Inspect(dir); err != nil || s2.ActiveExecs != len(heldExecs)+1 || s2.ReservedRamMiB != res {
					_ = lexSlot.Release()
					t.Fatalf("I2 post-exec-slot Inspect=%+v err=%v", s2, err)
				}
				_ = lexSlot.Release()
			}

			if sess != nil {
				ls, fs := sess.TryAcquireConcurrencySlot(ctx)
				assertLease(t, "I2 TryAcquireConcurrencySlot", ls, fs, !c.exec && !(c.sw || (!c.ew && c.w)) && (c.maxC == 0 || len(held) < c.maxC), abstract.ErrQueueTimedOut, true, 0)
				_ = ls.Release()

				wantUpgrade := !c.exec && !c.extraSess && len(held) == 0 && len(heldExecs) == 0 && !c.ew
				lu, fu := sess.TryUpgradeExclusive(ctx)
				assertLease(t, "I1 TryUpgradeExclusive", lu, fu, wantUpgrade, abstract.ErrQueueTimedOut, true, 0)
				if wantUpgrade {
					if snap, err := Inspect(dir); err != nil || !snap.ExclusiveActive || countPref(t, dir, "session-") != 0 {
						_ = lu.Release()
						t.Fatalf("I1 post-upgrade state: snap=%+v err=%v sessions=%d", snap, err, countPref(t, dir, "session-"))
					}
					if lu2, fu2 := sess.TryUpgradeExclusive(ctx); lu2 != nil || fu2 == nil || fu2.Kind != abstract.ErrInvalidInput {
						_ = lu2.Release()
						_ = lu.Release()
						t.Fatalf("I1 repeat TryUpgradeExclusive: (%v, %+v)", lu2, fu2)
					}
					_ = lu.Release()
				} else if countPref(t, dir, "session-") == 0 {
					t.Fatalf("I1 failed TryUpgradeExclusive dropped active session")
				}
			}
		})
	}
}

// TestFormalTicketsFIFOOrdering verifies I3 head-of-line FIFO and drain ordering.
func TestFormalTicketsFIFOOrdering(t *testing.T) {
	if !flockSupported {
		t.Skip("flock unsupported on this OS")
	}
	ctx := context.Background()
	enq := func(dir, pref, kind string, want int, s *Session, claim abstract.MiB, ch chan string, tag string, done func()) {
		go func() {
			if rel, _, f := acquireAny(kind, ctx, dir, s, claim, 3*time.Second); f != nil {
				ch <- tag + ":err:" + string(f.Kind)
			} else {
				ch <- tag
				_ = rel()
			}
			if done != nil {
				done()
			}
		}()
		waitPref(t, dir, pref, want)
	}

	dir := t.TempDir()
	setLimits(t, dir, 4, 4)
	h1, _, f1 := AcquireCheck(ctx, dir, 2, 0)
	h2, _, f2 := AcquireCheck(ctx, dir, 2, 0)
	if f1 != nil || f2 != nil {
		t.Fatalf("setup: %+v %+v", f1, f2)
	}
	order := make(chan string, 2)
	enq(dir, "wait-", "check", 1, nil, 4, order, "first-4", nil)
	enq(dir, "wait-", "check", 2, nil, 1, order, "second-1", nil)
	_ = h1.Release()
	select {
	case got := <-order:
		_ = h2.Release()
		t.Fatalf("I3 FIFO violated: %q jumped ahead of first-4", got)
	case <-time.After(80 * time.Millisecond):
	}
	_ = h2.Release()
	if a, b := <-order, <-order; a != "first-4" || b != "second-1" {
		t.Fatalf("I3 standalone FIFO = [%s %s], want [first-4 second-1]", a, b)
	}

	dir = t.TempDir()
	setLimits(t, dir, 1, 4)
	sess, _, fs := AcquireSession(ctx, dir, 0)
	c1, _, fc := sess.AcquireCheck(ctx, 4, 0)
	if fs != nil || fc != nil {
		t.Fatalf("setup: %+v %+v", fs, fc)
	}
	drainCh, slotDone := make(chan string, 3), make(chan struct{})
	enq(dir, "wait-", "check", 1, nil, 1, drainCh, "wait", nil)
	enq(dir, "exec-wait-", "exec", 1, nil, 0, drainCh, "exec", nil)
	enq(dir, "slot-wait-", "slot", 1, sess, 1, drainCh, "slot", func() { close(slotDone) })
	_ = c1.Release()
	<-slotDone
	_ = sess.Release()
	if a, b, c := <-drainCh, <-drainCh, <-drainCh; a != "slot" || b != "exec" || c != "wait" {
		t.Fatalf("I3 drain order = [%s %s %s], want [slot exec wait]", a, b, c)
	}

	dir = t.TempDir()
	sess, _, fs = AcquireSession(ctx, dir, 0)
	if fs != nil {
		t.Fatal(fs)
	}
	exCh := make(chan string, 2)
	enq(dir, "exec-wait-", "exec", 1, nil, 0, exCh, "e1", nil)
	enq(dir, "exec-wait-", "exec", 2, nil, 0, exCh, "e2", nil)
	_ = sess.Release()
	if a, b := <-exCh, <-exCh; a != "e1" || b != "e2" {
		t.Fatalf("I3 exclusive FIFO = [%s %s], want [e1 e2]", a, b)
	}

	dir = t.TempDir()
	setLimits(t, dir, 4, 4)
	h1, _, f1 = AcquireCheck(ctx, dir, 2, 0)
	h2, _, f2 = AcquireCheck(ctx, dir, 2, 0)
	if f1 != nil || f2 != nil {
		t.Fatalf("setup: %+v %+v", f1, f2)
	}
	execOrder := make(chan string, 2)
	enq(dir, "wait-", "exec-ram", 1, nil, 4, execOrder, "exec-4", nil)
	enq(dir, "wait-", "check", 2, nil, 1, execOrder, "check-1", nil)
	_ = h1.Release()
	select {
	case got := <-execOrder:
		_ = h2.Release()
		t.Fatalf("I3 exec-ram FIFO violated: %q jumped ahead of exec-4", got)
	case <-time.After(80 * time.Millisecond):
	}
	_ = h2.Release()
	if a, b := <-execOrder, <-execOrder; a != "exec-4" || b != "check-1" {
		t.Fatalf("I3 exec-ram FIFO = [%s %s], want [exec-4 check-1]", a, b)
	}
}

// TestFormalTicketsDeadlineAndCleanup verifies I4 timeout/cancel classification,
// zero leaked waiter files, and released-session rejection.
func TestFormalTicketsDeadlineAndCleanup(t *testing.T) {
	if !flockSupported {
		t.Skip("flock unsupported on this OS")
	}
	bg := context.Background()
	for _, e := range []struct {
		kind, pref string
		inSess     bool
	}{
		{"session", "", false}, {"job-session", "", false}, {"check", "wait-", false},
		{"exec-ram", "wait-", false}, {"job-exec", "wait-", false}, {"exec-slot", "", false},
		{"slot", "slot-wait-", true}, {"conc", "slot-wait-", true}, {"exec", "exec-wait-", false},
	} {
		t.Run(e.kind, func(t *testing.T) {
			t.Parallel()
			dir := t.TempDir()
			setLimits(t, dir, 1, 4)
			var sess *Session
			var blk *Lease
			var fs, fl *abstract.Failure
			if e.inSess {
				sess, _, fs = AcquireSession(bg, dir, 0)
				blk, _, fl = sess.AcquireCheck(bg, 4, 0)
				defer sess.Release()
			} else {
				blk, _, fl = AcquireExclusive(bg, dir, 0)
			}
			if fs != nil || fl != nil {
				t.Fatalf("setup: %+v %+v", fs, fl)
			}
			defer blk.Release()
			run := func(c context.Context, w time.Duration) *abstract.Failure {
				rel, _, f := acquireAny(e.kind, c, dir, sess, 1, w)
				_ = rel()
				return f
			}
			assertNoWaiters := func(step string) {
				for _, p := range []string{"wait-", "slot-wait-", "exec-wait-"} {
					if n := countPref(t, dir, p); n != 0 {
						t.Fatalf("I4 %s leaked %d %q ticket(s)", step, n, p)
					}
				}
			}
			waitForWaiter := func(step string, stop func(), done <-chan *abstract.Failure) {
				for dl := time.Now().Add(3 * time.Second); time.Now().Before(dl); time.Sleep(time.Millisecond) {
					if countPref(t, dir, e.pref) >= 1 {
						return
					}
					select {
					case f := <-done:
						stop()
						t.Fatalf("I4 %s exited before creating %q ticket: %+v", step, e.pref, f)
					default:
					}
				}
				stop()
				<-done
				t.Fatalf("I4 %s timeout waiting for %q ticket", step, e.pref)
			}
			cctx, cancel := context.WithCancel(bg)
			cancel()
			assertFail(t, "I4 pre-cancel", run(cctx, time.Second), abstract.ErrCanceled, false)
			assertNoWaiters("pre-cancel")
			dctx, dc := context.WithDeadline(bg, time.Now().Add(-time.Second))
			defer dc()
			assertFail(t, "I4 pre-deadline", run(dctx, time.Second), abstract.ErrTimedOut, true)
			assertNoWaiters("pre-deadline")
			assertFail(t, "I4 maxQueueWait", run(bg, 40*time.Millisecond), abstract.ErrQueueTimedOut, true)
			assertNoWaiters("maxQueueWait")

			for _, cancelMode := range []bool{true, false} {
				var wctx context.Context
				var stop func()
				step, wantKind, wantRetry := "mid-wait deadline", abstract.ErrTimedOut, true
				if cancelMode {
					wctx, stop = context.WithCancel(bg)
					step, wantKind, wantRetry = "mid-wait cancel", abstract.ErrCanceled, false
				} else {
					mc := newManualDeadlineCtx(bg)
					wctx, stop = mc, mc.expire
				}
				done := make(chan *abstract.Failure, 1)
				go func() { done <- run(wctx, 0) }()
				if e.pref != "" {
					waitForWaiter(step, stop, done)
				} else {
					time.Sleep(15 * time.Millisecond)
				}
				stop()
				assertFail(t, "I4 "+step, <-done, wantKind, wantRetry)
				assertNoWaiters(step)
			}
		})
	}
	sess, _, fs := AcquireSession(bg, t.TempDir(), 0)
	if fs != nil {
		t.Fatal(fs)
	}
	_ = sess.Release()
	_, f1 := sess.TryAcquireCheck(bg, 1)
	assertFail(t, "I2/I4 released TryAcquireCheck", f1, abstract.ErrInvalidInput, false)
	_, f2 := sess.TryAcquireConcurrencySlot(bg)
	assertFail(t, "I2/I4 released TryAcquireConcurrencySlot", f2, abstract.ErrInvalidInput, false)
}
