//go:build formal

package tickets

import (
	"context"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
)

type ticketBFSState struct {
	sessions    uint8
	check0      uint8 // 0, 2, or 4 (sorted: check0 <= check1)
	check1      uint8
	execActive  bool
	hasExecWait bool
	hasWait     bool
	hasSlotWait bool
}

func (s ticketBFSState) activeChecks() int {
	n := 0
	if s.check0 > 0 {
		n++
	}
	if s.check1 > 0 {
		n++
	}
	return n
}

func (s ticketBFSState) reservedRam() abstract.MiB {
	return abstract.MiB(int64(s.check0) + int64(s.check1))
}

func (s ticketBFSState) addCheck(claim uint8) (ticketBFSState, bool) {
	if s.check0 != 0 {
		return s, false
	}
	next := s
	if claim <= next.check1 {
		next.check0 = claim
	} else {
		next.check0 = next.check1
		next.check1 = claim
	}
	return next, true
}

func (s ticketBFSState) removeCheck(claim uint8) (ticketBFSState, bool) {
	next := s
	switch {
	case next.check0 == claim:
		next.check0 = 0
		return next, true
	case next.check1 == claim:
		next.check1 = next.check0
		next.check0 = 0
		return next, true
	default:
		return s, false
	}
}

type ticketEdge struct {
	prev  ticketBFSState
	label string
}

func ticketTrace(visited map[ticketBFSState]*ticketEdge, s ticketBFSState, last string) string {
	var steps []string
	if last != "" {
		steps = append(steps, last)
	}
	for cur := s; visited[cur] != nil; cur = visited[cur].prev {
		steps = append(steps, visited[cur].label)
	}
	slices.Reverse(steps)
	return strings.Join(steps, " -> ")
}

type materializedTicketState struct {
	dir          string
	sessions     []*Session
	checkLeases  []*Lease
	execLease    *Lease
	waitFiles    []*os.File
	waitPaths    []string
	ticketsDir   string
	cleanupOrder []func()
}

func (m *materializedTicketState) closeAll() {
	for i := len(m.waitFiles) - 1; i >= 0; i-- {
		_ = removeHeld(m.waitPaths[i], m.waitFiles[i])
	}
	if m.execLease != nil {
		_ = m.execLease.Release()
	}
	for _, l := range m.checkLeases {
		_ = l.Release()
	}
	for _, s := range m.sessions {
		_ = s.Release()
	}
}

func materializeTicketState(t *testing.T, cacheDir string, s ticketBFSState) *materializedTicketState {
	t.Helper()
	tDir := filepath.Join(cacheDir, ticketsSubdir)
	if err := os.MkdirAll(tDir, 0o700); err != nil {
		t.Fatalf("mkdir tickets dir: %v", err)
	}
	m := &materializedTicketState{dir: cacheDir, ticketsDir: tDir}
	addLocked := func(kind string, claim abstract.MiB) (*os.File, string) {
		f, _, p, err := createTicket(tDir, kind, claim)
		if err != nil {
			t.Fatalf("createTicket(%s, %d): %v", kind, claim, err)
		}
		return f, p
	}
	for i := uint8(0); i < s.sessions; i++ {
		f, p := addLocked("session", 0)
		m.sessions = append(m.sessions, &Session{
			cacheDir: cacheDir,
			lease:    &Lease{ticketsDir: tDir, path: p, file: f, claimMiB: 0},
		})
	}
	for _, c := range []uint8{s.check0, s.check1} {
		if c == 0 {
			continue
		}
		f, p := addLocked("check", abstract.MiB(c))
		m.checkLeases = append(m.checkLeases, &Lease{ticketsDir: tDir, path: p, file: f, claimMiB: abstract.MiB(c)})
	}
	if s.execActive {
		f, p := addLocked("exec", 0)
		m.execLease = &Lease{ticketsDir: tDir, path: p, file: f, claimMiB: 0}
	}
	// Create queued waiter files with strictly older timestamps than any probe.
	if s.hasExecWait {
		f, p := addLocked("exec-wait", 0)
		m.waitFiles = append(m.waitFiles, f)
		m.waitPaths = append(m.waitPaths, p)
	}
	if s.hasWait {
		f, p := addLocked("wait", 2)
		m.waitFiles = append(m.waitFiles, f)
		m.waitPaths = append(m.waitPaths, p)
	}
	if s.hasSlotWait {
		f, p := addLocked("slot-wait", 2)
		m.waitFiles = append(m.waitFiles, f)
		m.waitPaths = append(m.waitPaths, p)
	}
	return m
}

func clearTicketHostEnv(t *testing.T) {
	t.Helper()
	t.Setenv(EnvCacheDiskMiB, "")
	t.Setenv(EnvTotalRamMiB, "")
	t.Setenv(EnvMaxConcurrent, "")
	t.Setenv(EnvDynamicRamMultiplier, "")
}

// TestFormalTicketsStateMachine runs an exhaustive BFS over all reachable
// bounded ticket-queue states (host limits: max_total_ram_mib=4,
// max_concurrent_checks=2) against the real flock ticket implementation,
// verifying I1 (mutual exclusion, RAM/concurrency conservation, no in-session
// deadlock under exec-wait, no silent clamping, read-only Inspect, and stale
// ticket reaping).
func TestFormalTicketsStateMachine(t *testing.T) {
	clearTicketHostEnv(t)

	const (
		maxRam  abstract.MiB = 4
		maxConc              = 2
	)
	cacheDir := t.TempDir()
	hostJSON := fmt.Sprintf(`{"max_total_ram_mib":%d,"max_concurrent_checks":%d}`, maxRam, maxConc)
	if err := os.WriteFile(filepath.Join(cacheDir, HostLimitsFile), []byte(hostJSON), 0o600); err != nil {
		t.Fatal(err)
	}

	ctx := context.Background()
	initState := ticketBFSState{}
	visited := map[ticketBFSState]*ticketEdge{initState: nil}
	queue := []ticketBFSState{initState}
	checkedTransitions := 0

	enqueue := func(from, to ticketBFSState, label string) {
		if _, ok := visited[to]; !ok {
			visited[to] = &ticketEdge{prev: from, label: label}
			queue = append(queue, to)
		}
	}

	for head := 0; head < len(queue); head++ {
		s := queue[head]

		// Structural safety invariants over every reachable state.
		if s.execActive && (s.sessions > 0 || s.activeChecks() > 0) {
			t.Fatalf("I1 violation: exclusive lease overlaps active session/check in state %+v: %s",
				s, ticketTrace(visited, s, ""))
		}
		if s.activeChecks() > maxConc {
			t.Fatalf("I1 violation: active checks %d exceeds max_concurrent_checks %d in state %+v: %s",
				s.activeChecks(), maxConc, s, ticketTrace(visited, s, ""))
		}
		if s.reservedRam() > maxRam {
			t.Fatalf("I1 violation: reserved RAM %d exceeds max_total_ram_mib %d in state %+v: %s",
				s.reservedRam(), maxRam, s, ticketTrace(visited, s, ""))
		}

		m := materializeTicketState(t, cacheDir, s)

		// 1. Inspect must report exact live reservations without mutating disk.
		beforeEntries, err := os.ReadDir(m.ticketsDir)
		if err != nil {
			m.closeAll()
			t.Fatalf("readdir before Inspect: %v", err)
		}
		snap, err := Inspect(cacheDir)
		if err != nil {
			m.closeAll()
			t.Fatalf("I1 violation: Inspect failed in state %+v: %v (%s)", s, err, ticketTrace(visited, s, "Inspect"))
		}
		afterEntries, err := os.ReadDir(m.ticketsDir)
		if err != nil {
			m.closeAll()
			t.Fatalf("readdir after Inspect: %v", err)
		}
		if len(beforeEntries) != len(afterEntries) {
			m.closeAll()
			t.Fatalf("I1 violation: Inspect mutated tickets dir (%d -> %d files) in state %+v", len(beforeEntries), len(afterEntries), s)
		}
		if snap.ActiveChecks != s.activeChecks() || snap.ReservedRamMiB != s.reservedRam() || snap.ExclusiveActive != s.execActive ||
			snap.Limits.MaxTotalRamMiB != maxRam || snap.Limits.MaxConcurrentChecks != maxConc {
			m.closeAll()
			t.Fatalf("I1 violation: Inspect mismatch got=%+v want=(checks=%d ram=%d exec=%v) in state %+v: %s",
				snap, s.activeChecks(), s.reservedRam(), s.execActive, s, ticketTrace(visited, s, "Inspect"))
		}

		// 2. TryAcquireExclusive: succeeds iff no sessions, no checks, no active exec, no older exec-wait.
		wantExcl := s.sessions == 0 && s.activeChecks() == 0 && !s.execActive && !s.hasExecWait
		exclLease, exclFail := TryAcquireExclusive(ctx, cacheDir)
		checkedTransitions++
		if wantExcl {
			if exclFail != nil || exclLease == nil {
				m.closeAll()
				t.Fatalf("I1 violation: TryAcquireExclusive unexpectedly failed in state %+v: %+v (%s)",
					s, exclFail, ticketTrace(visited, s, "TryAcquireExclusive"))
			}
			_ = exclLease.Release()
			enqueue(s, ticketBFSState{
				execActive:  true,
				hasExecWait: s.hasExecWait,
				hasWait:     s.hasWait,
				hasSlotWait: s.hasSlotWait,
			}, "AcquireExclusive")
		} else {
			if exclFail == nil || exclFail.Kind != abstract.ErrQueueTimedOut || !exclFail.Retryable {
				if exclLease != nil {
					_ = exclLease.Release()
				}
				m.closeAll()
				t.Fatalf("I1 violation: TryAcquireExclusive expected retryable ErrQueueTimedOut in state %+v, got lease=%v fail=%+v (%s)",
					s, exclLease != nil, exclFail, ticketTrace(visited, s, "TryAcquireExclusive"))
			}
		}

		// 3. AcquireSession (single-step non-blocking probe via 1ns queue budget):
		// succeeds iff !execActive && !hasExecWait.
		wantSess := !s.execActive && !s.hasExecWait
		sess, _, sessFail := AcquireSession(ctx, cacheDir, time.Nanosecond)
		checkedTransitions++
		if wantSess {
			if sessFail != nil || sess == nil {
				m.closeAll()
				t.Fatalf("I1 violation: AcquireSession unexpectedly failed in state %+v: %+v (%s)",
					s, sessFail, ticketTrace(visited, s, "AcquireSession"))
			}
			_ = sess.Release()
			if s.sessions < 2 {
				next := s
				next.sessions++
				enqueue(s, next, "AcquireSession")
			}
		} else {
			if sessFail == nil || sessFail.Kind != abstract.ErrQueueTimedOut {
				if sess != nil {
					_ = sess.Release()
				}
				m.closeAll()
				t.Fatalf("I1 violation: AcquireSession must block behind exec/exec-wait in state %+v, got sess=%v fail=%+v (%s)",
					s, sess != nil, sessFail, ticketTrace(visited, s, "AcquireSession"))
			}
		}

		// 4. Standalone AcquireCheck for claims {0, 2, 4, 5}:
		// claim=5 must fail fast with ErrTotalRamExceeded regardless of state;
		// claim=0 defaults to maxRam (4); admission blocked by exec, exec-wait, older wait/slot-wait, conc, or RAM.
		for _, claim := range []abstract.MiB{0, 2, 4, 5} {
			l, _, cf := AcquireCheck(ctx, cacheDir, claim, time.Nanosecond)
			checkedTransitions++
			if claim > maxRam {
				if cf == nil || cf.Kind != abstract.ErrTotalRamExceeded || cf.Retryable {
					if l != nil {
						_ = l.Release()
					}
					m.closeAll()
					t.Fatalf("I1 violation: standalone AcquireCheck(%d) must fail fast with non-retryable ErrTotalRamExceeded in state %+v, got %+v",
						claim, s, cf)
				}
				continue
			}
			eff := claim
			if eff == 0 {
				eff = maxRam
			}
			wantStandalone := !s.execActive && !s.hasExecWait && !s.hasWait && !s.hasSlotWait &&
				s.activeChecks() < maxConc && s.reservedRam()+eff <= maxRam
			if wantStandalone {
				if cf != nil || l == nil || l.ClaimMiB() != eff {
					if l != nil {
						_ = l.Release()
					}
					m.closeAll()
					t.Fatalf("I1 violation: standalone AcquireCheck(%d) failed in state %+v: lease=%v fail=%+v (%s)",
						claim, s, l, cf, ticketTrace(visited, s, fmt.Sprintf("AcquireCheck(%d)", claim)))
				}
				_ = l.Release()
				if next, ok := s.addCheck(uint8(eff)); ok {
					enqueue(s, next, fmt.Sprintf("AcquireCheck(%d)", claim))
				}
			} else {
				if cf == nil || cf.Kind != abstract.ErrQueueTimedOut {
					if l != nil {
						_ = l.Release()
					}
					m.closeAll()
					t.Fatalf("I1 violation: standalone AcquireCheck(%d) unexpectedly granted in state %+v (%s)",
						claim, s, ticketTrace(visited, s, fmt.Sprintf("AcquireCheck(%d)", claim)))
				}
			}
		}

		// 5. In-session TryAcquireCheck and TryAcquireConcurrencySlot when a session is active:
		// Critically, queued exec-wait (and paused standalone wait behind exec-wait) MUST NOT block
		// an already-active session from acquiring its per-file slot (prevents check/exec deadlock).
		if s.sessions > 0 {
			activeSess := m.sessions[0]
			for _, claim := range []abstract.MiB{0, 2, 4, 5} {
				l, cf := activeSess.TryAcquireCheck(ctx, claim)
				checkedTransitions++
				if claim > maxRam {
					if cf == nil || cf.Kind != abstract.ErrTotalRamExceeded || cf.Retryable {
						if l != nil {
							_ = l.Release()
						}
						m.closeAll()
						t.Fatalf("I1 violation: Session.TryAcquireCheck(%d) must fail fast with ErrTotalRamExceeded, got %+v", claim, cf)
					}
					continue
				}
				eff := claim
				if eff == 0 {
					eff = maxRam
				}
				blockedByWait := s.hasSlotWait || (!s.hasExecWait && s.hasWait)
				wantSlot := !s.execActive && !blockedByWait && s.activeChecks() < maxConc && s.reservedRam()+eff <= maxRam
				if wantSlot {
					if cf != nil || l == nil || l.ClaimMiB() != eff {
						if l != nil {
							_ = l.Release()
						}
						m.closeAll()
						t.Fatalf("I1 violation: Session.TryAcquireCheck(%d) deadlocked/failed in state %+v: fail=%+v (%s)",
							claim, s, cf, ticketTrace(visited, s, fmt.Sprintf("Session.TryAcquireCheck(%d)", claim)))
					}
					_ = l.Release()
					if next, ok := s.addCheck(uint8(eff)); ok {
						enqueue(s, next, fmt.Sprintf("Session.AcquireCheck(%d)", claim))
					}
				} else {
					if cf == nil || cf.Kind != abstract.ErrQueueTimedOut {
						if l != nil {
							_ = l.Release()
						}
						m.closeAll()
						t.Fatalf("I1 violation: Session.TryAcquireCheck(%d) unexpectedly granted in state %+v (%s)",
							claim, s, ticketTrace(visited, s, fmt.Sprintf("Session.TryAcquireCheck(%d)", claim)))
					}
				}
			}

			// Zero-RAM concurrency slot ignores host max_total_ram_mib but enforces max_concurrent_checks and FIFO.
			cl, cf := activeSess.TryAcquireConcurrencySlot(ctx)
			checkedTransitions++
			blockedByWait := s.hasSlotWait || (!s.hasExecWait && s.hasWait)
			wantConcSlot := !s.execActive && !blockedByWait && s.activeChecks() < maxConc
			if wantConcSlot {
				if cf != nil || cl == nil || cl.ClaimMiB() != 0 {
					if cl != nil {
						_ = cl.Release()
					}
					m.closeAll()
					t.Fatalf("I1 violation: TryAcquireConcurrencySlot failed in state %+v: fail=%+v", s, cf)
				}
				_ = cl.Release()
			} else if cf == nil || cf.Kind != abstract.ErrQueueTimedOut {
				if cl != nil {
					_ = cl.Release()
				}
				m.closeAll()
				t.Fatalf("I1 violation: TryAcquireConcurrencySlot unexpectedly granted in state %+v", s)
			}
		}

		// Explore release and waiter arrival/departure edges in BFS.
		if s.sessions > 0 {
			next := s
			next.sessions--
			enqueue(s, next, "ReleaseSession")
		}
		if s.check0 > 0 {
			if next, ok := s.removeCheck(s.check0); ok {
				enqueue(s, next, fmt.Sprintf("ReleaseCheck(%d)", s.check0))
			}
		}
		if s.check1 > 0 {
			if next, ok := s.removeCheck(s.check1); ok {
				enqueue(s, next, fmt.Sprintf("ReleaseCheck(%d)", s.check1))
			}
		}
		if s.execActive {
			next := s
			next.execActive = false
			enqueue(s, next, "ReleaseExclusive")
		}
		if !s.hasExecWait {
			next := s
			next.hasExecWait = true
			enqueue(s, next, "QueueExecWait")
		} else {
			next := s
			next.hasExecWait = false
			enqueue(s, next, "ClearExecWait")
		}
		if !s.hasWait {
			next := s
			next.hasWait = true
			enqueue(s, next, "QueueWait")
		} else {
			next := s
			next.hasWait = false
			enqueue(s, next, "ClearWait")
		}
		if !s.hasSlotWait {
			next := s
			next.hasSlotWait = true
			enqueue(s, next, "QueueSlotWait")
		} else {
			next := s
			next.hasSlotWait = false
			enqueue(s, next, "ClearSlotWait")
		}

		m.closeAll()
	}

	// Verify stale unlocked tickets from dead processes are ignored by Inspect
	// (read-only) and reaped by subsequent acquisitions.
	tDir := filepath.Join(cacheDir, ticketsSubdir)
	staleNames := []string{
		"exec-00000000000000000001-0000000001-00000001-deadbeef.lock",
		"check-00000000000000000002-0000000001-00000002-deadbeef.lock",
		"session-00000000000000000003-0000000001-00000003-deadbeef.lock",
		"exec-wait-00000000000000000004-0000000001-00000004-deadbeef.lock",
	}
	for _, name := range staleNames {
		if err := os.WriteFile(filepath.Join(tDir, name), []byte(`{"kind":"check","claim_mib":4,"pid":1}`), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	snap, err := Inspect(cacheDir)
	if err != nil || snap.ActiveChecks != 0 || snap.ReservedRamMiB != 0 || snap.ExclusiveActive {
		t.Fatalf("I1 violation: Inspect must ignore unlocked stale tickets, got snap=%+v err=%v", snap, err)
	}
	for _, name := range staleNames {
		if _, err := os.Stat(filepath.Join(tDir, name)); err != nil {
			t.Fatalf("I1 violation: read-only Inspect removed stale file %s", name)
		}
	}
	lease, f := TryAcquireExclusive(ctx, cacheDir)
	if f != nil || lease == nil {
		t.Fatalf("I1 violation: TryAcquireExclusive failed to reap stale tickets: %+v", f)
	}
	_ = lease.Release()
	for _, name := range staleNames {
		if _, err := os.Stat(filepath.Join(tDir, name)); !errors.Is(err, os.ErrNotExist) {
			t.Fatalf("I1 violation: stale ticket %s was not reaped on acquire", name)
		}
	}

	// Verify released session rejects subsequent AcquireCheck calls.
	s, _, sf := AcquireSession(ctx, cacheDir, time.Nanosecond)
	if sf != nil || s == nil {
		t.Fatalf("AcquireSession after clean reap failed: %+v", sf)
	}
	_ = s.Release()
	if l, cf := s.TryAcquireCheck(ctx, 2); cf == nil || cf.Kind != abstract.ErrInvalidInput {
		if l != nil {
			_ = l.Release()
		}
		t.Fatalf("I1 violation: released Session allowed TryAcquireCheck: lease=%v fail=%+v", l, cf)
	}

	t.Logf("I1 verified %d reachable ticket-queue states and %d real flock transitions", len(visited), checkedTransitions)
}

// TestFormalHostConfigLattice exhaustively verifies host.json vs env precedence
// across all 2^4 presence masks and rejects an exhaustive lattice of malformed
// host.json and env values without creating missing cache directories.
func TestFormalHostConfigLattice(t *testing.T) {
	// 1. Exhaustive precedence lattice: 2^4 host.json field masks x 2^4 env masks = 256 cases.
	for jsonMask := 0; jsonMask < 16; jsonMask++ {
		for envMask := 0; envMask < 16; envMask++ {
			cacheDir := filepath.Join(t.TempDir(), "nonexistent-cache")
			if jsonMask != 0 {
				if err := os.MkdirAll(cacheDir, 0o700); err != nil {
					t.Fatal(err)
				}
				var parts []string
				if jsonMask&1 != 0 {
					parts = append(parts, `"max_cache_disk_mib":100`)
				}
				if jsonMask&2 != 0 {
					parts = append(parts, `"max_total_ram_mib":200`)
				}
				if jsonMask&4 != 0 {
					parts = append(parts, `"max_concurrent_checks":3`)
				}
				if jsonMask&8 != 0 {
					parts = append(parts, `"dynamic_ram_multiplier":3.5`)
				}
				body := "{" + strings.Join(parts, ",") + "}"
				if err := os.WriteFile(filepath.Join(cacheDir, HostLimitsFile), []byte(body), 0o600); err != nil {
					t.Fatal(err)
				}
			}

			envVals := [4]string{"", "", "", ""}
			if envMask&1 != 0 {
				envVals[0] = "111"
			}
			if envMask&2 != 0 {
				envVals[1] = "222"
			}
			if envMask&4 != 0 {
				envVals[2] = "4"
			}
			if envMask&8 != 0 {
				envVals[3] = "4.25"
			}
			t.Setenv(EnvCacheDiskMiB, envVals[0])
			t.Setenv(EnvTotalRamMiB, envVals[1])
			t.Setenv(EnvMaxConcurrent, envVals[2])
			t.Setenv(EnvDynamicRamMultiplier, envVals[3])

			cfg, err := LoadHostConfig(cacheDir)
			if err != nil {
				t.Fatalf("I1 violation: LoadHostConfig(jsonMask=%04b envMask=%04b) failed: %v", jsonMask, envMask, err)
			}
			if jsonMask == 0 {
				if _, statErr := os.Stat(cacheDir); !errors.Is(statErr, os.ErrNotExist) {
					t.Fatalf("I1 violation: LoadHostConfig created missing cacheDir %q", cacheDir)
				}
			}

			wantDisk := abstract.MiB(0)
			if jsonMask&1 != 0 {
				wantDisk = 100
			} else if envMask&1 != 0 {
				wantDisk = 111
			}
			wantRam := abstract.MiB(0)
			if jsonMask&2 != 0 {
				wantRam = 200
			} else if envMask&2 != 0 {
				wantRam = 222
			}
			wantConc := 0
			if jsonMask&4 != 0 {
				wantConc = 3
			} else if envMask&4 != 0 {
				wantConc = 4
			}
			wantMult := DefaultDynamicRamMult
			if jsonMask&8 != 0 {
				wantMult = 3.5
			} else if envMask&8 != 0 {
				wantMult = 4.25
			}

			if cfg.Limits.MaxCacheDiskMiB != wantDisk || cfg.Limits.MaxTotalRamMiB != wantRam ||
				cfg.Limits.MaxConcurrentChecks != wantConc || cfg.DynamicRamMultiplier != wantMult {
				t.Fatalf("I1 violation: precedence mismatch (jsonMask=%04b envMask=%04b): got=%+v want=(disk=%d ram=%d conc=%d mult=%v)",
					jsonMask, envMask, cfg, wantDisk, wantRam, wantConc, wantMult)
			}
		}
	}

	// 2. Exhaustive adversarial host.json lattice.
	clearTicketHostEnv(t)
	badJSONs := []struct {
		name string
		body string
	}{
		{"empty", ""},
		{"array", "[]"},
		{"null", "null"},
		{"unknown_key", `{"unknown":1}`},
		{"duplicate_key", `{"max_total_ram_mib":1,"max_total_ram_mib":2}`},
		{"trailing_garbage", `{}{}`},
		{"negative_ram", `{"max_total_ram_mib":-1}`},
		{"plus_ram", `{"max_total_ram_mib":+1}`},
		{"float_ram", `{"max_total_ram_mib":1.5}`},
		{"string_ram", `{"max_total_ram_mib":"10"}`},
		{"mult_sub_one", `{"dynamic_ram_multiplier":0.5}`},
		{"mult_above_max", `{"dynamic_ram_multiplier":100.1}`},
		{"mult_negative", `{"dynamic_ram_multiplier":-1}`},
		{"mult_sci", `{"dynamic_ram_multiplier":1e1}`},
		{"mult_leading_zero", `{"dynamic_ram_multiplier":01}`},
		{"mult_trailing_dot", `{"dynamic_ram_multiplier":2.}`},
		{"mult_dup", `{"dynamic_ram_multiplier":2,"dynamic_ram_multiplier":3}`},
	}
	for _, tc := range badJSONs {
		dir := t.TempDir()
		if err := os.WriteFile(filepath.Join(dir, HostLimitsFile), []byte(tc.body), 0o600); err != nil {
			t.Fatal(err)
		}
		if _, err := LoadHostConfig(dir); !errors.Is(err, ErrInvalidInput) {
			t.Fatalf("I1 violation: malformed host.json %q (%s) must return ErrInvalidInput, got %v", tc.name, tc.body, err)
		}
	}

	// Explicit 0 disables dynamic_ram_multiplier; boundary values 1 and 100 are accepted.
	for _, good := range []struct {
		raw  string
		want float64
	}{
		{"0", 0},
		{"0.0", 0},
		{"1", 1},
		{"1.0", 1},
		{"100", 100},
		{"100.0", 100},
	} {
		dir := t.TempDir()
		if err := os.WriteFile(filepath.Join(dir, HostLimitsFile), []byte(`{"dynamic_ram_multiplier":`+good.raw+`}`), 0o600); err != nil {
			t.Fatal(err)
		}
		cfg, err := LoadHostConfig(dir)
		if err != nil || cfg.DynamicRamMultiplier != good.want {
			t.Fatalf("I1 violation: valid dynamic_ram_multiplier %s failed: cfg=%+v err=%v", good.raw, cfg, err)
		}
	}

	// Bad env values fail closed with ErrInvalidInput.
	badEnvCases := []struct{ key, val string }{
		{EnvCacheDiskMiB, "-1"},
		{EnvCacheDiskMiB, "+5"},
		{EnvTotalRamMiB, "abc"},
		{EnvMaxConcurrent, "-2"},
		{EnvDynamicRamMultiplier, "0.99"},
		{EnvDynamicRamMultiplier, "100.01"},
		{EnvDynamicRamMultiplier, "1e2"},
		{EnvDynamicRamMultiplier, "NaN"},
		{EnvDynamicRamMultiplier, "Inf"},
		{EnvDynamicRamMultiplier, "00"},
	}
	for _, tc := range badEnvCases {
		clearTicketHostEnv(t)
		t.Setenv(tc.key, tc.val)
		if _, err := LoadHostConfig(t.TempDir()); !errors.Is(err, ErrInvalidInput) {
			t.Fatalf("I1 violation: invalid env %s=%q must return ErrInvalidInput, got %v", tc.key, tc.val, err)
		}
	}
}
