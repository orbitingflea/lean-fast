package check

import (
	"context"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/store"
	"github.com/orbitingflea/lean-fast/internal/tickets"
	"github.com/orbitingflea/lean-fast/internal/workspace"
)

func TestDynamicRamMath(t *testing.T) {
	if got := nextRamEstimate(0, 300); got != 300 {
		t.Fatalf("initial sample = %d, want 300", got)
	}
	// Fast-up: spike locks in immediately.
	if got := nextRamEstimate(300, 2000); got != 2000 {
		t.Fatalf("fast-up = %d, want 2000", got)
	}
	// Slow-down: asymmetric 0.9 decay on lighter samples.
	if got := nextRamEstimate(2000, 200); got != 1800 {
		t.Fatalf("first decay = %d, want 1800", got)
	}
	if got := nextRamEstimate(1800, 200); got != 1620 {
		t.Fatalf("second decay = %d, want 1620", got)
	}
	// Small estimates still strictly decrease by 1 toward the sample.
	if got := nextRamEstimate(5, 1); got != 4 {
		t.Fatalf("small decay = %d, want 4", got)
	}

	// Claim calculation: min(max(256, ceil(mult * est)), fixedCap).
	if claim, shrunk := computeDynamicClaimMiB(2048, 200, 2.0, true); claim != 400 || !shrunk {
		t.Fatalf("200*2 under 2048 = (%d, %v), want (400, true)", claim, shrunk)
	}
	// Floor at 256 MiB when mult*est < 256.
	if claim, shrunk := computeDynamicClaimMiB(2048, 50, 2.0, true); claim != 256 || !shrunk {
		t.Fatalf("50*2 floor = (%d, %v), want (256, true)", claim, shrunk)
	}
	// Respects fixedCap < 256 (never exceeds fixedCap).
	if claim, shrunk := computeDynamicClaimMiB(128, 50, 2.0, true); claim != 128 || shrunk {
		t.Fatalf("fixedCap 128 = (%d, %v), want (128, false)", claim, shrunk)
	}
	// Clamps to fixedCap when mult*est >= fixedCap.
	if claim, shrunk := computeDynamicClaimMiB(2048, 1500, 2.0, true); claim != 2048 || shrunk {
		t.Fatalf("1500*2 clamp = (%d, %v), want (2048, false)", claim, shrunk)
	}
	// Disabled (mult == 0) or unsupported OS stays at fixedCap.
	if claim, shrunk := computeDynamicClaimMiB(2048, 200, 0, true); claim != 2048 || shrunk {
		t.Fatalf("disabled mult=0 = (%d, %v), want (2048, false)", claim, shrunk)
	}
	if claim, shrunk := computeDynamicClaimMiB(2048, 200, 2.0, false); claim != 2048 || shrunk {
		t.Fatalf("unsupported OS = (%d, %v), want (2048, false)", claim, shrunk)
	}
}

func TestDynamicRamShrinkSilentRetryAndDecay(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "def a := 1\n",
	})
	writeHostJSON(t, cacheDir, `{"max_total_ram_mib": 4096}`)

	type observedClaim struct {
		mod     string
		claim   abstract.MiB
		isRetry bool
	}
	var claims []observedClaim
	obs := withClaimObserver(func(mod string, claim abstract.MiB, isRetry bool) {
		claims = append(claims, observedClaim{mod: mod, claim: claim, isRetry: isRetry})
	})
	cfg := abstract.Config{
		ProjectDir:   abstract.DirPath(projDir),
		CacheDir:     abstract.DirPath(cacheDir),
		MaxQueueWait: 2 * time.Second,
	}

	// Run 1 (unseen file): claims full fixed cap (2048 MiB), records 200 MiB peak.
	bin1 := makeFakeWorker(t, fakeWorkerSpec{PeakAnonBytes: 200 * mibBytes})
	r1 := Check(context.Background(), cfg,
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, MaxRamPerFileMiB: 2048, SkipReverseDeps: true},
		WithBaseEnv(baseEnv), withWorkerBinary(bin1), withMemSampleFn(func(int, int) int64 { return 200 * mibBytes }), obs,
	)
	if !r1.Passed || r1.Failure != nil {
		t.Fatalf("run 1 failed: %+v", r1)
	}
	if len(claims) != 1 || claims[0].claim != 2048 || claims[0].isRetry {
		t.Fatalf("run 1 claims = %+v, want single 2048 non-retry", claims)
	}

	// Run 2 (cached hit): skips worker and ticket completely, does not alter RAM estimate.
	claims = nil
	r2 := Check(context.Background(), cfg,
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, MaxRamPerFileMiB: 2048, SkipReverseDeps: true},
		WithBaseEnv(baseEnv), withWorkerBinary(bin1), withMemSampleFn(func(int, int) int64 { return 10 * mibBytes }), obs,
	)
	if !r2.Passed || len(r2.Modules) != 1 || !r2.Modules[0].ModuleCacheHit {
		t.Fatalf("run 2 expected module cache hit, got %+v", r2)
	}
	if len(claims) != 0 {
		t.Fatalf("cache hit must not acquire a worker ticket, got %+v", claims)
	}

	// Run 3 (edited file): claims shrunk 2*200 = 400 MiB, passes, decays estimate to 180 MiB (max(100, 0.9*200)).
	if err := os.WriteFile(filepath.Join(projDir, "Demo/A.lean"), []byte("def a := 2\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	claims = nil
	bin3 := makeFakeWorker(t, fakeWorkerSpec{PeakAnonBytes: 100 * mibBytes})
	r3 := Check(context.Background(), cfg,
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, MaxRamPerFileMiB: 2048, SkipReverseDeps: true},
		WithBaseEnv(baseEnv), withWorkerBinary(bin3), withMemSampleFn(func(int, int) int64 { return 100 * mibBytes }), obs,
	)
	if !r3.Passed || r3.Failure != nil {
		t.Fatalf("run 3 failed: %+v", r3)
	}
	if len(claims) != 1 || claims[0].claim != 400 || claims[0].isRetry {
		t.Fatalf("run 3 claims = %+v, want shrunk 400 non-retry", claims)
	}

	// Run 4 (edited again, memory spike to 600 MiB):
	// First attempt claims 2*180 = 360 MiB, watchdog kills at 600 MiB, releases
	// 360 MiB lease, silently retries once at fixed cap 2048 MiB, succeeds, and
	// records 600 MiB as the new peak estimate.
	if err := os.WriteFile(filepath.Join(projDir, "Demo/A.lean"), []byte("def a := 3\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	claims = nil
	bin4 := makeFakeWorker(t, fakeWorkerSpec{SleepMS: 80, PeakAnonBytes: 600 * mibBytes})
	r4 := Check(context.Background(), cfg,
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, MaxRamPerFileMiB: 2048, SkipReverseDeps: true},
		WithBaseEnv(baseEnv),
		withWorkerBinary(bin4),
		withSampleInterval(5*time.Millisecond),
		withMemSampleFn(func(int, int) int64 {
			return 600 * mibBytes
		}),
		obs,
	)
	if !r4.Passed || r4.Failure != nil {
		t.Fatalf("run 4 expected silent retry pass, got %+v", r4)
	}
	if len(claims) != 2 || claims[0].claim != 360 || claims[0].isRetry || claims[1].claim != 2048 || !claims[1].isRetry {
		t.Fatalf("run 4 claims = %+v, want [360(false), 2048(true)]", claims)
	}

	// Run 5 (edited again): fast-up updated estimate to 600 MiB -> claims 2*600 = 1200 MiB.
	if err := os.WriteFile(filepath.Join(projDir, "Demo/A.lean"), []byte("def a := 4\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	claims = nil
	r5 := Check(context.Background(), cfg,
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, MaxRamPerFileMiB: 2048, SkipReverseDeps: true},
		WithBaseEnv(baseEnv), withWorkerBinary(bin3), withMemSampleFn(func(int, int) int64 { return 100 * mibBytes }), obs,
	)
	if !r5.Passed || r5.Failure != nil {
		t.Fatalf("run 5 failed: %+v", r5)
	}
	if len(claims) != 1 || claims[0].claim != 1200 || claims[0].isRetry {
		t.Fatalf("run 5 claims = %+v, want [1200(false)] after fast-up", claims)
	}

	// Run 6 (retry still exceeds fixed cap): fails with ErrFileRamExceeded and never retries above fixed cap.
	if err := os.WriteFile(filepath.Join(projDir, "Demo/A.lean"), []byte("def a := 5\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	claims = nil
	bin6 := makeFakeWorker(t, fakeWorkerSpec{SleepMS: 80, PeakAnonBytes: 3000 * mibBytes})
	r6 := Check(context.Background(), cfg,
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, MaxRamPerFileMiB: 2048, SkipReverseDeps: true},
		WithBaseEnv(baseEnv),
		withWorkerBinary(bin6),
		withSampleInterval(5*time.Millisecond),
		withMemSampleFn(func(int, int) int64 { return 3000 * mibBytes }),
		obs,
	)
	if r6.Passed || r6.Failure == nil || r6.Failure.Kind != abstract.ErrFileRamExceeded {
		t.Fatalf("run 6 expected ErrFileRamExceeded, got %+v", r6)
	}
	if len(claims) != 2 || claims[1].claim != 2048 || !claims[1].isRetry {
		t.Fatalf("run 6 claims = %+v, want soft kill then fixed-cap 2048 failure", claims)
	}

	// Run 7 (dynamic_ram_multiplier = 0): disables shrinking, claims full fixed cap immediately.
	writeHostJSON(t, cacheDir, `{"max_total_ram_mib": 4096, "dynamic_ram_multiplier": 0}`)
	if err := os.WriteFile(filepath.Join(projDir, "Demo/A.lean"), []byte("def a := 6\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	claims = nil
	r7 := Check(context.Background(), cfg,
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, MaxRamPerFileMiB: 2048, SkipReverseDeps: true},
		WithBaseEnv(baseEnv), withWorkerBinary(bin3), withMemSampleFn(func(int, int) int64 { return 100 * mibBytes }), obs,
	)
	if !r7.Passed || r7.Failure != nil {
		t.Fatalf("run 7 failed: %+v", r7)
	}
	if len(claims) != 1 || claims[0].claim != 2048 || claims[0].isRetry {
		t.Fatalf("run 7 claims = %+v, want fixed 2048 when disabled", claims)
	}

	snap, err := tickets.Inspect(cacheDir)
	if err != nil || snap.ActiveChecks != 0 || snap.ReservedRamMiB != 0 {
		t.Fatalf("expected 0 leaked tickets, got (%+v, %v)", snap, err)
	}
}

func TestDynamicRamRetryQueueTimeoutRecordsKilledPeak(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "def a := 1\n",
	})
	writeHostJSON(t, cacheDir, `{"max_total_ram_mib": 1024}`)
	cfg := abstract.Config{
		ProjectDir:   abstract.DirPath(projDir),
		CacheDir:     abstract.DirPath(cacheDir),
		MaxQueueWait: 80 * time.Millisecond,
	}

	// Seed 150 MiB estimate -> next run claims 300 MiB.
	seedBin := makeFakeWorker(t, fakeWorkerSpec{PeakAnonBytes: 150 * mibBytes})
	r1 := Check(context.Background(), cfg,
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, MaxRamPerFileMiB: 1024, SkipReverseDeps: true},
		WithBaseEnv(baseEnv), withWorkerBinary(seedBin), withMemSampleFn(func(int, int) int64 { return 150 * mibBytes }),
	)
	if !r1.Passed {
		t.Fatalf("seed run failed: %+v", r1)
	}

	// Edit file and hold 500 MiB externally so 300 MiB shrunk claim fits (500+300<=1024)
	// while the 1024 MiB retry times out in queue.
	if err := os.WriteFile(filepath.Join(projDir, "Demo/A.lean"), []byte("def a := 2\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	holder, _, hFail := tickets.AcquireCheck(context.Background(), cacheDir, 500, 0)
	if hFail != nil {
		t.Fatalf("holder acquire: %+v", hFail)
	}
	defer func() { _ = holder.Release() }()

	spikeBin := makeFakeWorker(t, fakeWorkerSpec{SleepMS: 80, PeakAnonBytes: 450 * mibBytes})
	r2 := Check(context.Background(), cfg,
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, MaxRamPerFileMiB: 1024, SkipReverseDeps: true},
		WithBaseEnv(baseEnv), withWorkerBinary(spikeBin), withSampleInterval(5*time.Millisecond),
		withMemSampleFn(func(int, int) int64 { return 450 * mibBytes }),
	)
	if r2.Passed || r2.Failure == nil || r2.Failure.Kind != abstract.ErrQueueTimedOut || !r2.Failure.Retryable {
		t.Fatalf("expected retryable ErrQueueTimedOut on retry, got %+v", r2)
	}
	if r2.QueueWait < 50*time.Millisecond {
		t.Fatalf("expected QueueWait >= 50ms, got %s", r2.QueueWait)
	}
	// Verify the 450 MiB killed peak was persisted despite retry queue timeout.
	st, err := store.OpenReadOnly(context.Background(), cacheDir)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = st.Close() }()
	key := moduleRamHistoryKey(&workspace.ProjectLayout{ProjectRoot: projDir}, projDir, workspace.PlannedModule{
		Module:  "Demo.A",
		AbsFile: filepath.Join(projDir, "Demo/A.lean"),
	})
	if got, ok := loadModuleRamEstimate(context.Background(), st, key); !ok || got != 450 {
		t.Fatalf("expected recorded peak 450 after retry timeout, got (%d, %v)", got, ok)
	}
}

func TestDynamicRamBypassCacheIgnoresAndSkipsHistory(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "def a := 1\n",
	})
	writeHostJSON(t, cacheDir, `{"max_total_ram_mib": 4096}`)
	cfg := abstract.Config{
		ProjectDir: abstract.DirPath(projDir),
		CacheDir:   abstract.DirPath(cacheDir),
	}

	// Pre-seed a low estimate directly via store.
	st, err := store.Open(cacheDir)
	if err != nil {
		t.Fatal(err)
	}
	key := moduleRamHistoryKey(&workspace.ProjectLayout{ProjectRoot: projDir}, projDir, workspace.PlannedModule{
		Module:  "Demo.A",
		AbsFile: filepath.Join(projDir, "Demo/A.lean"),
	})
	if !strings.HasPrefix(key, ramHistoryKeyPrefix) {
		t.Fatalf("unexpected ram key %q", key)
	}
	if !recordModuleRamEstimate(context.Background(), st, key, 150, true) {
		t.Fatalf("seed estimate failed")
	}
	_ = st.Close()

	var claims []abstract.MiB
	bin := makeFakeWorker(t, fakeWorkerSpec{PeakAnonBytes: 900 * mibBytes})
	res := Check(context.Background(), cfg,
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, MaxRamPerFileMiB: 2048, BypassCache: true, SkipReverseDeps: true},
		WithBaseEnv(baseEnv), withWorkerBinary(bin),
		withMemSampleFn(func(int, int) int64 { return 900 * mibBytes }),
		withClaimObserver(func(_ string, c abstract.MiB, _ bool) { claims = append(claims, c) }),
	)
	if !res.Passed || res.Failure != nil {
		t.Fatalf("BypassCache run failed: %+v", res)
	}
	if len(claims) != 1 || claims[0] != 2048 {
		t.Fatalf("BypassCache must claim fixed cap 2048, got %+v", claims)
	}

	// Verify BypassCache did not overwrite the stored 150 MiB estimate.
	st2, err := store.OpenReadOnly(context.Background(), cacheDir)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = st2.Close() }()
	if got, ok := loadModuleRamEstimate(context.Background(), st2, key); !ok || got != 150 {
		t.Fatalf("BypassCache altered estimate: got (%d, %v), want (150, true)", got, ok)
	}
}

func TestDynamicRamSharedAcrossGitWorktrees(t *testing.T) {
	root := t.TempDir()
	primary := filepath.Join(root, "primary")
	wt := filepath.Join(root, "wt1")
	gitCommon := filepath.Join(primary, ".git")
	wtGitDir := filepath.Join(gitCommon, "worktrees", "wt1")
	for _, d := range []string{
		wtGitDir,
		filepath.Join(primary, "pkgA", "Demo"),
		filepath.Join(primary, "pkgB", "Demo"),
		filepath.Join(wt, "pkgA", "Demo"),
		filepath.Join(wt, "pkgB", "Demo"),
	} {
		if err := os.MkdirAll(d, 0o755); err != nil {
			t.Fatal(err)
		}
	}
	if err := os.WriteFile(filepath.Join(wt, ".git"), []byte("gitdir: "+wtGitDir+"\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(wtGitDir, "commondir"), []byte("../..\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	// Symlink alias to primary checkout must produce the exact same key.
	primaryLink := filepath.Join(root, "primary-link")
	if err := os.Symlink(primary, primaryLink); err != nil {
		t.Fatal(err)
	}

	kPrimaryA := moduleRamHistoryKey(
		&workspace.ProjectLayout{ProjectRoot: filepath.Join(primary, "pkgA")},
		filepath.Join(primary, "pkgA"),
		workspace.PlannedModule{Module: "Demo.A", AbsFile: filepath.Join(primary, "pkgA", "Demo", "A.lean")},
	)
	kLinkA := moduleRamHistoryKey(
		&workspace.ProjectLayout{ProjectRoot: filepath.Join(primaryLink, "pkgA")},
		filepath.Join(primaryLink, "pkgA"),
		workspace.PlannedModule{Module: "Demo.A", AbsFile: filepath.Join(primaryLink, "pkgA", "Demo", "A.lean")},
	)
	kWTA := moduleRamHistoryKey(
		&workspace.ProjectLayout{ProjectRoot: filepath.Join(wt, "pkgA")},
		filepath.Join(wt, "pkgA"),
		workspace.PlannedModule{Module: "Demo.A", AbsFile: filepath.Join(wt, "pkgA", "Demo", "A.lean")},
	)
	kWTB := moduleRamHistoryKey(
		&workspace.ProjectLayout{ProjectRoot: filepath.Join(wt, "pkgB")},
		filepath.Join(wt, "pkgB"),
		workspace.PlannedModule{Module: "Demo.A", AbsFile: filepath.Join(wt, "pkgB", "Demo", "A.lean")},
	)
	if kPrimaryA == "" || kPrimaryA != kWTA || kPrimaryA != kLinkA {
		t.Fatalf("worktree/symlink key mismatch: primary=%q link=%q wt=%q", kPrimaryA, kLinkA, kWTA)
	}
	if kWTA == kWTB {
		t.Fatalf("sibling subdirectory packages must not collide: pkgA=%q pkgB=%q", kWTA, kWTB)
	}
}

func TestQueueBudgetExhaustedStillGrantsUncontendedAndClassifiesErrors(t *testing.T) {
	cacheDir := t.TempDir()
	writeHostJSON(t, cacheDir, `{"max_total_ram_mib": 1024}`)
	session, _, sFail := tickets.AcquireSession(context.Background(), cacheDir, 0)
	if sFail != nil {
		t.Fatalf("AcquireSession: %+v", sFail)
	}
	defer func() { _ = session.Release() }()
	qb := &queueBudget{maxWait: 50 * time.Millisecond, waited: 60 * time.Millisecond}

	// Uncontended grant succeeds with zero wait even when budget is exhausted.
	lease, f := qb.acquireSlot(context.Background(), session, 512)
	if f != nil || lease == nil {
		t.Fatalf("expected immediate uncontended grant, got lease=%v fail=%+v", lease, f)
	}

	// Contended grant fails immediately with ErrQueueTimedOut when budget is exhausted.
	_, fBusy := qb.acquireSlot(context.Background(), session, 1024)
	if fBusy == nil || fBusy.Kind != abstract.ErrQueueTimedOut || !fBusy.Retryable {
		t.Fatalf("expected retryable ErrQueueTimedOut when contended, got %+v", fBusy)
	}
	_ = lease.Release()

	// Canceled context must be classified as ErrCanceled, not ErrQueueTimedOut.
	cctx, cancel := context.WithCancel(context.Background())
	cancel()
	_, fCan := qb.acquireSlot(cctx, session, 512)
	if fCan == nil || fCan.Kind != abstract.ErrCanceled {
		t.Fatalf("expected ErrCanceled on canceled ctx, got %+v", fCan)
	}

	// Claim over host limit must fail fast with ErrTotalRamExceeded, not ErrQueueTimedOut.
	_, fOver := qb.acquireSlot(context.Background(), session, 2048)
	if fOver == nil || fOver.Kind != abstract.ErrTotalRamExceeded {
		t.Fatalf("expected ErrTotalRamExceeded over host cap, got %+v", fOver)
	}
}

func TestCleanPartialEmittedArtifactsRemovesIRAndTmpModDirs(t *testing.T) {
	dir := t.TempDir()
	emitBase := filepath.Join(dir, "Demo.olean")
	tmpMod := filepath.Join(dir, ".tmp.mod.123.1.1.999")
	if err := os.MkdirAll(tmpMod, 0o700); err != nil {
		t.Fatal(err)
	}
	for _, p := range []string{
		emitBase,
		emitBase + ".private",
		emitBase + ".server",
		filepath.Join(dir, "Demo.ir"),
		filepath.Join(dir, "Demo.ir.sig"),
		filepath.Join(tmpMod, "partial.olean"),
	} {
		if err := os.WriteFile(p, []byte("partial"), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	unrelated := filepath.Join(dir, "Other.olean")
	if err := os.WriteFile(unrelated, []byte("keep"), 0o600); err != nil {
		t.Fatal(err)
	}

	cleanPartialEmittedArtifacts(emitBase)

	for _, p := range []string{
		emitBase, emitBase + ".private", emitBase + ".server",
		filepath.Join(dir, "Demo.ir"), filepath.Join(dir, "Demo.ir.sig"), tmpMod,
	} {
		if _, err := os.Stat(p); !os.IsNotExist(err) {
			t.Fatalf("expected %s to be removed, stat err=%v", p, err)
		}
	}
	if _, err := os.Stat(unrelated); err != nil {
		t.Fatalf("unrelated artifact should remain: %v", err)
	}
}

func TestHardRamKillDoesNotDecayHigherEstimate(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "def a := 1\n",
	})
	writeHostJSON(t, cacheDir, `{"max_total_ram_mib": 4096}`)
	cfg := abstract.Config{
		ProjectDir: abstract.DirPath(projDir),
		CacheDir:   abstract.DirPath(cacheDir),
	}

	// Seed a 1000 MiB historical estimate directly.
	st, err := store.Open(cacheDir)
	if err != nil {
		t.Fatal(err)
	}
	key := moduleRamHistoryKey(&workspace.ProjectLayout{ProjectRoot: projDir}, projDir, workspace.PlannedModule{
		Module:  "Demo.A",
		AbsFile: filepath.Join(projDir, "Demo/A.lean"),
	})
	if !recordModuleRamEstimate(context.Background(), st, key, 1000, true) {
		t.Fatal("seed estimate failed")
	}
	_ = st.Close()

	// Run with a tighter fixed cap (512 MiB < 2*1000 -> non-shrunk) that gets
	// killed at 520 MiB. The aborted run must NOT decay the stored 1000 MiB peak.
	killBin := makeFakeWorker(t, fakeWorkerSpec{SleepMS: 80, PeakAnonBytes: 520 * mibBytes})
	res := Check(context.Background(), cfg,
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, MaxRamPerFileMiB: 512, SkipReverseDeps: true},
		WithBaseEnv(baseEnv), withWorkerBinary(killBin), withSampleInterval(5*time.Millisecond),
		withMemSampleFn(func(int, int) int64 { return 520 * mibBytes }),
	)
	if res.Passed || res.Failure == nil || res.Failure.Kind != abstract.ErrFileRamExceeded {
		t.Fatalf("expected ErrFileRamExceeded, got %+v", res)
	}

	st2, err := store.OpenReadOnly(context.Background(), cacheDir)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = st2.Close() }()
	if got, ok := loadModuleRamEstimate(context.Background(), st2, key); !ok || got != 1000 {
		t.Fatalf("hard kill must not decay higher estimate: got (%d, %v), want (1000, true)", got, ok)
	}
}

func TestSessionShieldsMultiModuleCheckFromConcurrentExclusiveWithoutDeadlock(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "def a := 1\n",
		"Demo/B.lean": "import Demo.A\ndef b := a\n",
	})
	writeHostJSON(t, cacheDir, `{"max_total_ram_mib": 2048}`)
	cfg := abstract.Config{
		ProjectDir:   abstract.DirPath(projDir),
		CacheDir:     abstract.DirPath(cacheDir),
		MaxQueueWait: 5 * time.Second,
	}

	// Queue an exclusive Clean/Exec waiter as soon as module A enters its worker.
	// The outer session lease must keep AcquireExclusive blocked until BOTH A and
	// B finish, while B's in-session RAM slot acquisition must NOT deadlock behind
	// the queued exec-wait ticket.
	var exclAcquired atomic.Bool
	exclDone := make(chan *abstract.Failure, 1)
	var startExclOnce sync.Once
	bin := makeFakeWorker(t, fakeWorkerSpec{SleepMS: 40, PeakAnonBytes: 200 * mibBytes})
	res := Check(context.Background(), cfg,
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/B.lean"}, MaxRamPerFileMiB: 1024, SkipReverseDeps: true},
		WithBaseEnv(baseEnv),
		withWorkerBinary(bin),
		withMemSampleFn(func(int, int) int64 { return 200 * mibBytes }),
		withClaimObserver(func(mod string, _ abstract.MiB, _ bool) {
			if mod == "Demo.A" {
				startExclOnce.Do(func() {
					go func() {
						ex, _, f := tickets.AcquireExclusive(context.Background(), cacheDir, 5*time.Second)
						if f != nil {
							exclDone <- f
							return
						}
						exclAcquired.Store(true)
						_ = ex.Release()
						exclDone <- nil
					}()
				})
			}
			if mod == "Demo.B" && exclAcquired.Load() {
				t.Errorf("exclusive lock acquired before module B finished")
			}
		}),
	)
	if !res.Passed || res.Failure != nil || len(res.Modules) != 2 {
		t.Fatalf("multi-module check with queued exclusive waiter failed: %+v", res)
	}
	select {
	case f := <-exclDone:
		if f != nil {
			t.Fatalf("AcquireExclusive failed: %+v", f)
		}
	case <-time.After(5 * time.Second):
		t.Fatal("AcquireExclusive did not acquire after Check released session")
	}
	if !exclAcquired.Load() {
		t.Fatal("expected exclusive lock to acquire after Check finished")
	}
}

func TestEnforceBudgetStillRunsUnderCheckRamContention(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "def a := 1\n",
	})
	writeHostJSON(t, cacheDir, `{"max_total_ram_mib": 1024}`)
	cfg := abstract.Config{
		ProjectDir:   abstract.DirPath(projDir),
		CacheDir:     abstract.DirPath(cacheDir),
		MaxQueueWait: 2 * time.Second,
	}

	// Seed Demo.A first with disk eviction disabled so its CAS bundle stays cached.
	bin := makeFakeWorker(t, fakeWorkerSpec{PeakAnonBytes: 200 * mibBytes})
	r1 := Check(context.Background(), cfg,
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, MaxRamPerFileMiB: 1024, SkipReverseDeps: true},
		WithBaseEnv(baseEnv), withWorkerBinary(bin), withMemSampleFn(func(int, int) int64 { return 200 * mibBytes }),
	)
	if !r1.Passed {
		t.Fatalf("seed run failed: %+v", r1)
	}

	// Enable tight 1 MiB disk budget, insert a >1 MiB proof so EnforceBudget must
	// evict it, and saturate 100% of host RAM with another check.
	writeHostJSON(t, cacheDir, `{"max_cache_disk_mib": 1, "max_total_ram_mib": 1024}`)
	st, err := store.Open(cacheDir)
	if err != nil {
		t.Fatal(err)
	}
	bigPayload := make([]byte, 2*mibBytes)
	for i := range bigPayload {
		bigPayload[i] = byte('a' + (i % 26))
	}
	if err := st.PutProof(context.Background(), "big-proof-key", bigPayload); err != nil {
		t.Fatal(err)
	}
	_ = st.Close()

	holder, _, hFail := tickets.AcquireCheck(context.Background(), cacheDir, 1024, 0)
	if hFail != nil {
		t.Fatalf("holder acquire: %+v", hFail)
	}
	defer func() { _ = holder.Release() }()

	// Cached check runs under its session without blocking on RAM, and still runs
	// EnforceBudget and reports EvictedUnder24h despite full RAM saturation.
	r2 := Check(context.Background(), cfg,
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, MaxRamPerFileMiB: 1024, SkipReverseDeps: true},
		WithBaseEnv(baseEnv), withWorkerBinary(bin),
	)
	if !r2.Passed || r2.Failure != nil || len(r2.Modules) != 1 || !r2.Modules[0].ModuleCacheHit || r2.EvictedUnder24h == 0 {
		t.Fatalf("expected cached check under RAM contention to run EnforceBudget (EvictedUnder24h>0), got %+v", r2)
	}
}

func TestEnforceBudgetSkipsModulesWithConcurrentSessionAndEvictsWhenIdle(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "def a := 1\n",
		"Demo/B.lean": "def b := 2\n",
	})
	cfg := abstract.Config{
		ProjectDir:   abstract.DirPath(projDir),
		CacheDir:     abstract.DirPath(cacheDir),
		MaxQueueWait: 2 * time.Second,
	}

	bin := makeFakeWorker(t, fakeWorkerSpec{})
	// Seed Demo.A and Demo.B into the module CAS without disk eviction.
	for _, target := range []abstract.FilePath{"Demo/A.lean", "Demo/B.lean"} {
		res := Check(context.Background(), cfg,
			abstract.CheckRequest{Targets: []abstract.FilePath{target}, SkipReverseDeps: true},
			WithBaseEnv(baseEnv), withWorkerBinary(bin),
		)
		if !res.Passed || res.Failure != nil {
			t.Fatalf("seed %s failed: %+v", target, res)
		}
	}

	// Inflate Demo.A's cached module bundle above the 1 MiB budget and add a >1 MiB proof.
	st, err := store.Open(cacheDir)
	if err != nil {
		t.Fatal(err)
	}
	statsBefore, err := st.Stats(context.Background())
	if err != nil {
		t.Fatal(err)
	}
	if statsBefore.CachedModules < 2 {
		t.Fatalf("expected >=2 cached modules after seeding, got %+v", statsBefore)
	}
	modEntries, err := filepath.Glob(filepath.Join(cacheDir, store.ModulesDirName, "*", "*"))
	if err != nil || len(modEntries) < 2 {
		t.Fatalf("expected >=2 module bundle dirs, got %v (err=%v)", modEntries, err)
	}
	blob := make([]byte, 2*mibBytes)
	for i := range blob {
		blob[i] = byte('a' + (i % 26))
	}
	if err := os.WriteFile(filepath.Join(modEntries[0], "pad.bin"), blob, 0o600); err != nil {
		t.Fatal(err)
	}
	if err := st.PutProof(context.Background(), "proof-over-budget", blob); err != nil {
		t.Fatal(err)
	}
	_ = st.Close()

	// Tighten disk budget to 1 MiB.
	writeHostJSON(t, cacheDir, `{"max_cache_disk_mib": 1}`)

	// While another check session is active, Check must NOT evict module bundles
	// (SkipModules=true), while still evicting proofs over budget.
	peerSess, _, sFail := tickets.AcquireSession(context.Background(), cacheDir, time.Second)
	if sFail != nil {
		t.Fatalf("peer AcquireSession: %+v", sFail)
	}
	rConcurrent := Check(context.Background(), cfg,
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/B.lean"}, SkipReverseDeps: true},
		WithBaseEnv(baseEnv), withWorkerBinary(bin),
	)
	if !rConcurrent.Passed || rConcurrent.Failure != nil || rConcurrent.EvictedUnder24h == 0 {
		_ = peerSess.Release()
		t.Fatalf("expected concurrent check to pass and evict proof over budget, got %+v", rConcurrent)
	}
	st, err = store.Open(cacheDir)
	if err != nil {
		_ = peerSess.Release()
		t.Fatal(err)
	}
	statsConcurrent, err := st.Stats(context.Background())
	_ = st.Close()
	if err != nil {
		_ = peerSess.Release()
		t.Fatal(err)
	}
	if statsConcurrent.CachedModules != statsBefore.CachedModules {
		_ = peerSess.Release()
		t.Fatalf("concurrent check evicted module bundles while peer session was active: before=%d after=%d", statsBefore.CachedModules, statsConcurrent.CachedModules)
	}
	if statsConcurrent.CachedProofs != 0 {
		_ = peerSess.Release()
		t.Fatalf("expected over-budget proof evicted even under concurrent session, got %d", statsConcurrent.CachedProofs)
	}
	if _, err := os.Stat(modEntries[0]); err != nil {
		_ = peerSess.Release()
		t.Fatalf("expected module bundle dir %s preserved under concurrent session: %v", modEntries[0], err)
	}

	// Once the peer session exits, Check atomically upgrades to exclusive and
	// evicts the over-budget module bundles.
	_ = peerSess.Release()
	rIdle := Check(context.Background(), cfg,
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/B.lean"}, SkipReverseDeps: true},
		WithBaseEnv(baseEnv), withWorkerBinary(bin),
	)
	if !rIdle.Passed || rIdle.Failure != nil || rIdle.EvictedUnder24h == 0 {
		t.Fatalf("expected idle check to upgrade exclusive and evict over-budget modules, got %+v", rIdle)
	}
	st, err = store.Open(cacheDir)
	if err != nil {
		t.Fatal(err)
	}
	statsIdle, err := st.Stats(context.Background())
	_ = st.Close()
	if err != nil {
		t.Fatal(err)
	}
	if statsIdle.CachedModules >= statsBefore.CachedModules {
		t.Fatalf("expected idle check to evict over-budget module bundles: before=%d after=%d", statsBefore.CachedModules, statsIdle.CachedModules)
	}
}

func TestRecordModuleRamEstimateConcurrentMonotonicPeak(t *testing.T) {
	ctx := context.Background()
	dir := t.TempDir()
	st1, err := store.Open(dir)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = st1.Close() }()
	st2, err := store.Open(dir)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = st2.Close() }()

	const key = "ram_peak:concurrent"
	if !recordModuleRamEstimate(ctx, st1, key, 200, false) {
		t.Fatal("seed failed")
	}
	var wg sync.WaitGroup
	for i := range 20 {
		wg.Add(1)
		go func(idx int) {
			defer wg.Done()
			st := st1
			if idx%2 == 1 {
				st = st2
			}
			peak := abstract.MiB(300 + idx*20)
			if idx == 7 {
				peak = 900
			}
			recordModuleRamEstimate(ctx, st, key, peak, false)
		}(i)
	}
	wg.Wait()
	if got, ok := loadModuleRamEstimate(ctx, st1, key); !ok || got != 900 {
		t.Fatalf("final estimate = (%d, %v), want (900, true)", got, ok)
	}
}

func TestEnforceBudgetUnderBudgetDoesNotUpgradeExclusive(t *testing.T) {
	ctx := context.Background()
	cacheDir := t.TempDir()
	st, err := store.Open(cacheDir)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = st.Close() }()

	if err := st.PutProof(ctx, "small-proof", []byte("small")); err != nil {
		t.Fatal(err)
	}

	sess, _, sFail := tickets.AcquireSession(ctx, cacheDir, time.Second)
	if sFail != nil {
		t.Fatalf("AcquireSession: %+v", sFail)
	}
	run := &checkRun{
		budget: resolvedRamBudget{
			limits: abstract.HostLimits{MaxCacheDiskMiB: 64},
		},
		opts:    checkOptions{nowFn: time.Now},
		session: sess,
		store:   st,
	}
	defer func() {
		_ = run.exclLease.Release()
		_ = sess.Release()
	}()

	if evicted := run.enforceDiskBudget(ctx, true); evicted != 0 {
		t.Fatalf("under-budget EvictedUnder24h = %d, want 0", evicted)
	}
	if run.exclLease != nil {
		t.Fatal("under-budget enforceDiskBudget upgraded session to exclusive lease")
	}
	snap, err := tickets.Inspect(cacheDir)
	if err != nil {
		t.Fatalf("tickets.Inspect: %v", err)
	}
	if snap.ExclusiveActive {
		t.Fatal("tickets.Inspect reported ExclusiveActive=true after under-budget enforceDiskBudget")
	}
	peer, _, pFail := tickets.AcquireSession(ctx, cacheDir, 100*time.Millisecond)
	if pFail != nil {
		t.Fatalf("peer AcquireSession blocked after under-budget enforceDiskBudget: %+v", pFail)
	}
	_ = peer.Release()

	bigPayload := make([]byte, 2*mibBytes)
	state := uint64(0x9e3779b97f4a7c15)
	for i := range bigPayload {
		state ^= state << 13
		state ^= state >> 7
		state ^= state << 17
		bigPayload[i] = byte(state)
	}
	if err := st.PutProof(ctx, "big-proof", bigPayload); err != nil {
		t.Fatal(err)
	}
	run.budget.limits.MaxCacheDiskMiB = 1
	if evicted := run.enforceDiskBudget(ctx, true); evicted == 0 {
		t.Fatal("over-budget enforceDiskBudget did not evict recent proof")
	}
	if run.exclLease == nil {
		t.Fatal("over-budget idle enforceDiskBudget did not upgrade session to exclusive lease")
	}
}
