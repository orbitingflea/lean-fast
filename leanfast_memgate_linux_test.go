//go:build linux

package leanfast_test

import (
	"context"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	leanfast "github.com/orbitingflea/lean-fast"
	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/memgate"
	"github.com/orbitingflea/lean-fast/internal/memgate/memgatetest"
	"github.com/orbitingflea/lean-fast/internal/runner"
	"github.com/orbitingflea/lean-fast/internal/tickets"
)

const mibBytes = int64(1 << 20)

// scopeReport prints MEMRUN_JOB, the cgroup path, and memory.max, one per line.
const scopeReport = `cg=$(sed -n 's/^0:://p' /proc/self/cgroup); printf '%s\n%s\n' "$MEMRUN_JOB" "$cg"; cat "/sys/fs/cgroup$cg/memory.max"`

func TestExecMemgate(t *testing.T) {
	if err := runner.ProbeMemoryCap(context.Background()); err != nil {
		t.Skipf("live hard RAM cap unavailable: %v", err)
	}
	ctx := context.Background()
	d := memgatetest.Start(t, memgate.Budget{
		MemTotal:     16384 * mibBytes,
		MemAvailable: 12288 * mibBytes,
		Reserve:      2048 * mibBytes,
		MaxClaim:     4096 * mibBytes,
	})
	t.Setenv(memgate.EnvToggle, "1")
	t.Setenv(memgate.EnvSocket, d.Path)
	t.Setenv(tickets.EnvTotalRamMiB, "")
	t.Setenv(tickets.EnvDefaultExecRamMiB, "")
	if memgate.Discover(ctx, os.Environ()) == nil {
		t.Skip("systemd --user memgate.slice scopes unavailable")
	}
	tmp := t.TempDir()
	cacheDir := filepath.Join(tmp, "cache")
	if err := os.MkdirAll(cacheDir, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(cacheDir, tickets.HostLimitsFile), []byte(`{"max_total_ram_mib": 64}`), 0o600); err != nil {
		t.Fatal(err)
	}
	cfg := abstract.Config{ProjectDir: abstract.DirPath(tmp), CacheDir: abstract.DirPath(cacheDir), MaxQueueWait: 5 * time.Second}
	// enterJob makes this process look like it runs inside a memrun job.
	enterJob := func(t *testing.T) {
		unit := "memrun-9-0123abcd.scope"
		memgatetest.FakeJobCgroup(t, unit)
		t.Setenv(memgate.EnvJob, unit)
	}
	report := func(maxRamMiB abstract.MiB) abstract.ExecRequest {
		return abstract.ExecRequest{Command: "/bin/sh", Args: []string{"-c", scopeReport}, MaxRamMiB: maxRamMiB, CaptureOutput: true}
	}
	reportExclusive := func(maxRamMiB abstract.MiB) abstract.ExecRequest {
		req := report(maxRamMiB)
		req.Exclusive = true
		return req
	}
	checkScope := func(t *testing.T, res abstract.ExecResult, claim memgatetest.Claim, wantMiB int64) {
		t.Helper()
		if res.Failure != nil || res.ExitCode != 0 {
			t.Fatalf("exec = exit %d failure %+v stderr %q", res.ExitCode, res.Failure, res.Stderr)
		}
		lines := strings.Split(strings.TrimSpace(string(res.Stdout)), "\n")
		if claim.Mem != wantMiB*mibBytes || !strings.HasPrefix(claim.Name, "lean-fast exec") {
			t.Fatalf("claim = %+v, want %d MiB", claim, wantMiB)
		}
		if len(lines) != 3 || lines[0] != claim.Unit || !strings.HasSuffix(lines[1], "/memgate.slice/"+claim.Unit) || lines[2] != fmt.Sprint(wantMiB*mibBytes) {
			t.Fatalf("scope report = %q, want MEMRUN_JOB=%s in memgate.slice with memory.max %d MiB", lines, claim.Unit, wantMiB)
		}
		memgatetest.WaitFor(t, 2*time.Second, "claim release", func() bool {
			rel := d.Released()
			return len(rel) > 0 && rel[len(rel)-1] == claim.Unit
		})
	}

	t.Run("host max_total_ram_mib is lifted", func(t *testing.T) {
		res := leanfast.Exec(ctx, cfg, report(256))
		claims := d.Claims()
		checkScope(t, res, claims[len(claims)-1], 256)
	})

	t.Run("default cap follows memgated max_claim", func(t *testing.T) {
		res := leanfast.Exec(ctx, cfg, report(0))
		claims := d.Claims()
		checkScope(t, res, claims[len(claims)-1], int64(memgate.DefaultCapMiB(memgate.Budget{MaxClaim: 4096 * mibBytes})))
	})

	t.Run("refused claim", func(t *testing.T) {
		res := leanfast.Exec(ctx, cfg, report(8192))
		if res.ExitCode != 2 || res.Failure == nil || res.Failure.Kind != abstract.ErrTotalRamExceeded || res.Failure.Retryable {
			t.Fatalf("exec = exit %d %+v, want exit 2 non-retryable ErrTotalRamExceeded", res.ExitCode, res.Failure)
		}
	})

	// newClaims returns the claims memgated received after the first n.
	newClaims := func(n int) []memgatetest.Claim { return d.Claims()[n:] }
	mg := memgate.Discover(ctx, os.Environ())

	t.Run("queued claim holds no cache ticket", func(t *testing.T) {
		d.SetCapacity(0) // a memrun job holds all of memgated's RAM
		defer d.SetCapacity(1 << 50)
		before := len(d.Claims())
		done := make(chan abstract.ExecResult, 1)
		go func() { done <- leanfast.Exec(ctx, cfg, report(128)) }()
		memgatetest.WaitFor(t, 2*time.Second, "exec queued in memgated", func() bool { return d.Queued() == 1 })

		// Work nested in the job must not wait on the queued exec: a check
		// session and an exec (local tickets inside the job) both run.
		s, _, f := tickets.AcquireSession(ctx, cacheDir, time.Second)
		if f != nil {
			t.Fatalf("check session while exec waits in memgated: %+v", f)
		}
		_ = s.Release()
		enterJob(t)
		res := leanfast.Exec(ctx, abstract.Config{ProjectDir: cfg.ProjectDir, CacheDir: cfg.CacheDir}, abstract.ExecRequest{Command: "/bin/true", MaxRamMiB: 32})
		if res.Failure != nil || res.ExitCode != 0 {
			t.Fatalf("exec nested in the job = exit %d %+v", res.ExitCode, res.Failure)
		}
		if len(newClaims(before)) != 1 {
			t.Fatalf("claims = %+v, want only the queued exec claim", newClaims(before))
		}

		d.SetCapacity(1 << 50)
		res = <-done
		checkScope(t, res, newClaims(before)[0], 128)
	})

	t.Run("shared exec runs concurrently with active check session and shows in status", func(t *testing.T) {
		before := len(d.Claims())
		session, _, f := tickets.AcquireSession(ctx, cacheDir, time.Second)
		if f != nil {
			t.Fatalf("AcquireSession: %+v", f)
		}
		defer session.Release()
		res := leanfast.Exec(ctx, cfg, report(128))
		claims := newClaims(before)
		if len(claims) != 1 {
			t.Fatalf("claims = %+v, want single direct memgated claim without yielding", claims)
		}
		checkScope(t, res, claims[0], 128)
		snap, err := tickets.Inspect(cacheDir)
		if err != nil || snap.ActiveExecs != 0 {
			t.Fatalf("Inspect after shared exec = (%+v, %v), want ActiveExecs=0", snap, err)
		}
	})

	t.Run("shared exec yields behind active exclusive lock", func(t *testing.T) {
		before := len(d.Claims())
		excl, _, f := tickets.AcquireExclusive(ctx, cacheDir, time.Second)
		if f != nil {
			t.Fatalf("AcquireExclusive: %+v", f)
		}
		done := make(chan abstract.ExecResult, 1)
		go func() {
			done <- leanfast.Exec(ctx, cfg, report(128))
		}()
		memgatetest.WaitFor(t, 5*time.Second, "shared exec claim yielded", func() bool {
			c := newClaims(before)
			return len(c) == 1 && slices.Contains(d.Released(), c[0].Unit)
		})
		_ = excl.Release()
		res := <-done
		claims := newClaims(before)
		if len(claims) < 2 {
			t.Fatalf("claims = %+v, want yielded claim plus reclaimed claim", claims)
		}
		checkScope(t, res, claims[len(claims)-1], 128)
	})

	t.Run("yields its claim to active checks and busy memgated", func(t *testing.T) {
		d.SetCapacity(128 * mibBytes)
		defer d.SetCapacity(1 << 50)
		before := len(d.Claims())
		session, _, f := tickets.AcquireSession(ctx, cacheDir, time.Second) // an active outer check
		if f != nil {
			t.Fatalf("AcquireSession: %+v", f)
		}
		done := make(chan abstract.ExecResult, 1)
		go func() {
			done <- leanfast.Exec(ctx, abstract.Config{ProjectDir: cfg.ProjectDir, CacheDir: cfg.CacheDir}, reportExclusive(128))
		}()
		memgatetest.WaitFor(t, 2*time.Second, "exec claim yielded", func() bool {
			c := newClaims(before)
			return len(c) == 1 && slices.Contains(d.Released(), c[0].Unit)
		})

		// The outer check needs memgated RAM to finish; exec gave it back.
		job, _, f := mg.Claim(ctx, 128*mibBytes, 2*time.Second, "outer check")
		if f != nil {
			_ = session.Release()
			t.Fatalf("check claim while exec waits for the cache: %+v", f)
		}
		_ = session.Release()

		// With the cache free but memgated full, exec drops the cache ticket
		// and queues in memgated again.
		memgatetest.WaitFor(t, 10*time.Second, "exec requeued in memgated", func() bool {
			c := newClaims(before)
			return len(c) == 4 && d.Queued() == 1
		})
		s, _, f := tickets.AcquireSession(ctx, cacheDir, time.Second)
		if f != nil {
			t.Fatalf("check session while exec waits in memgated: %+v", f)
		}
		_ = s.Release()
		select {
		case res := <-done:
			t.Fatalf("exec ran while memgated was full: %+v", res)
		default:
		}

		_ = job.Release()
		res := <-done
		claims := newClaims(before)
		if u := []string{claims[0].Unit, claims[2].Unit, claims[3].Unit}; len(slices.Compact(slices.Sorted(slices.Values(u)))) != 3 {
			t.Fatalf("claims = %+v, want a fresh unit for each exec claim", claims)
		}
		checkScope(t, res, claims[3], 128)
	})

	t.Run("short queue budget after yielding to a check", func(t *testing.T) {
		before := len(d.Claims())
		session, _, f := tickets.AcquireSession(ctx, cacheDir, time.Second)
		if f != nil {
			t.Fatalf("AcquireSession: %+v", f)
		}
		defer session.Release()
		done := make(chan abstract.ExecResult, 1)
		go func() {
			done <- leanfast.Exec(ctx, abstract.Config{ProjectDir: cfg.ProjectDir, CacheDir: cfg.CacheDir, MaxQueueWait: time.Second}, reportExclusive(128))
		}()
		memgatetest.WaitFor(t, 5*time.Second, "exec claim yielded", func() bool {
			c := newClaims(before)
			return len(c) == 1 && slices.Contains(d.Released(), c[0].Unit)
		})
		time.Sleep(100 * time.Millisecond)
		releasedAt := time.Now()
		_ = session.Release()
		res := <-done
		claims := newClaims(before)
		if len(claims) != 2 || claims[0].Unit == claims[1].Unit || !slices.Contains(d.Released(), claims[0].Unit) {
			t.Fatalf("claims = %+v, want a yielded claim and a claim under a fresh unit", claims)
		}
		checkScope(t, res, claims[1], 128)
		if res.QueueWait < 250*time.Millisecond || res.QueueWait >= 900*time.Millisecond {
			t.Fatalf("QueueWait = %s, want it after yield and well within the 1s queue budget", res.QueueWait)
		}
		if reclaim := claims[1].At.Sub(releasedAt); reclaim < 0 || reclaim > 500*time.Millisecond {
			t.Fatalf("reclaim after session release took %s, want prompt reclaim", reclaim)
		}
	})

	t.Run("queue budget expires after yielding to a check", func(t *testing.T) {
		before := len(d.Claims())
		session, _, f := tickets.AcquireSession(ctx, cacheDir, time.Second)
		if f != nil {
			t.Fatalf("AcquireSession: %+v", f)
		}
		defer session.Release()
		tctx, cancel := context.WithTimeout(ctx, 5*time.Second)
		defer cancel()
		res := leanfast.Exec(tctx, abstract.Config{ProjectDir: cfg.ProjectDir, CacheDir: cfg.CacheDir, MaxQueueWait: 450 * time.Millisecond}, reportExclusive(128))
		if res.ExitCode != 2 || res.Failure == nil || res.Failure.Kind != abstract.ErrQueueTimedOut || !res.Failure.Retryable {
			t.Fatalf("exec = exit %d %+v, want retryable ErrQueueTimedOut", res.ExitCode, res.Failure)
		}
		claims := newClaims(before)
		if len(claims) != 1 {
			t.Fatalf("claims = %+v, want a single yielded claim with no reclaim", claims)
		}
		memgatetest.WaitFor(t, 2*time.Second, "yielded claim release", func() bool {
			return slices.Contains(d.Released(), claims[0].Unit)
		})
		if res.QueueWait < 400*time.Millisecond || res.QueueWait >= 850*time.Millisecond {
			t.Fatalf("QueueWait = %s, want expiry bounded by the 450ms queue budget", res.QueueWait)
		}
	})

	t.Run("nested in a memrun job does not wait on active checks", func(t *testing.T) {
		enterJob(t)
		unbounded := abstract.Config{ProjectDir: cfg.ProjectDir, CacheDir: cfg.CacheDir}
		clean := abstract.CleanRequest{RemoveDeadWorktrees: true}
		if res := leanfast.Clean(ctx, unbounded, clean); res.Failure != nil {
			t.Fatalf("clean in a job on an idle cache: %+v", res.Failure)
		}
		session, _, f := tickets.AcquireSession(ctx, cacheDir, time.Second)
		if f != nil {
			t.Fatalf("AcquireSession: %+v", f)
		}
		defer session.Release()
		start := time.Now()
		cr := leanfast.Clean(ctx, unbounded, clean)
		if cr.Failure == nil || cr.Failure.Kind != abstract.ErrQueueTimedOut || !cr.Failure.Retryable || !strings.Contains(cr.Failure.Message, "MEMRUN_JOB") {
			t.Fatalf("clean in a job with an active check = %+v, want retryable ErrQueueTimedOut", cr.Failure)
		}
		er := leanfast.Exec(ctx, unbounded, abstract.ExecRequest{Command: "/bin/true", MaxRamMiB: 32, Exclusive: true})
		if er.ExitCode != 2 || er.Failure == nil || er.Failure.Kind != abstract.ErrQueueTimedOut || !er.Failure.Retryable {
			t.Fatalf("exec --exclusive in a job with an active check = exit %d %+v, want retryable ErrQueueTimedOut", er.ExitCode, er.Failure)
		}
		// Non-exclusive shared exec inside MEMRUN_JOB bypasses exec-wait and runs alongside active checks.
		shRes := leanfast.Exec(ctx, unbounded, abstract.ExecRequest{Command: "/bin/true", MaxRamMiB: 32})
		if shRes.ExitCode != 0 || shRes.Failure != nil {
			t.Fatalf("shared exec in a job with an active check = exit %d %+v, want success", shRes.ExitCode, shRes.Failure)
		}
		if el := time.Since(start); el > 2*time.Second {
			t.Fatalf("nested clean and exec took %s, want no wait", el)
		}
	})

	t.Run("queue timeout releases the exclusive ticket", func(t *testing.T) {
		d.SetCapacity(0)
		defer d.SetCapacity(1 << 50)
		res := leanfast.Exec(ctx, abstract.Config{ProjectDir: cfg.ProjectDir, CacheDir: cfg.CacheDir, MaxQueueWait: 150 * time.Millisecond}, reportExclusive(128))
		if res.Failure == nil || res.Failure.Kind != abstract.ErrQueueTimedOut || !res.Failure.Retryable {
			t.Fatalf("exec = %+v, want retryable ErrQueueTimedOut", res.Failure)
		}
		memgatetest.WaitFor(t, 2*time.Second, "queue drop", func() bool { return d.Queued() == 0 })
		lease, _, f := tickets.AcquireCheck(ctx, cacheDir, 0, 50*time.Millisecond)
		if f != nil {
			t.Fatalf("exclusive ticket still held after the failed claim: %+v", f)
		}
		_ = lease.Release()
	})

	t.Run("disabled falls back to host.json", func(t *testing.T) {
		t.Setenv(memgate.EnvToggle, "0")
		res := leanfast.Exec(ctx, cfg, report(256))
		if res.Failure == nil || res.Failure.Kind != abstract.ErrTotalRamExceeded {
			t.Fatalf("exec = %+v, want host.json ErrTotalRamExceeded", res.Failure)
		}
	})
}
