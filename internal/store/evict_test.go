package store

import (
	"context"
	"database/sql"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
	"time"
)

func TestEnforceBudgetEvictsFileStampsToMeetBudget(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(1_000_000)
	s, err := Open(t.TempDir(), WithNow(clk.Now), WithTouchInterval(0))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	allocOld := writeModuleBundle(t, s, "00/mod_old", 1, 128*1024)
	if err := s.RegisterModule(ctx, "mod_old", "00/mod_old", allocOld); err != nil {
		t.Fatal(err)
	}

	clk.Advance(time.Hour)
	pad := `["` + strings.Repeat("Mod", 200) + `"]`
	stamps := make([]FileStamp, 2500)
	for i := range stamps {
		stamps[i] = FileStamp{
			Path:        fmt.Sprintf("/proj/src/Mod%05d.lean", i),
			SizeBytes:   128,
			MtimeNS:     int64(i + 1),
			Ino:         uint64(i + 1),
			SHA256:      make([]byte, 32),
			ImportsJSON: pad,
		}
	}
	if err := s.UpsertFileStamps(ctx, stamps); err != nil {
		t.Fatal(err)
	}

	clk.Advance(time.Hour)
	if err := s.PutProof(ctx, "proof1", []byte("proof-payload")); err != nil {
		t.Fatal(err)
	}
	allocNew := writeModuleBundle(t, s, "ab/mod1", 8, 32*1024)
	if err := s.RegisterModule(ctx, "mod1", "ab/mod1", allocNew); err != nil {
		t.Fatal(err)
	}
	if _, err := s.walCheckpointTruncate(ctx); err != nil {
		t.Fatal(err)
	}

	totalBytes, err := s.liveDiskBytes()
	if err != nil {
		t.Fatal(err)
	}
	modOldBudget := totalBytes - allocOld/2
	repOld, err := s.EnforceBudget(ctx, modOldBudget, clk.Now())
	if err != nil {
		t.Fatalf("EnforceBudget(modOldBudget): %v", err)
	}
	if repOld.DiskBytesAfter > modOldBudget {
		t.Fatalf("DiskBytesAfter = %d, want <= %d", repOld.DiskBytesAfter, modOldBudget)
	}
	if repOld.EvictedModules != 1 {
		t.Fatalf("EvictedModules = %d, want 1 (mod_old)", repOld.EvictedModules)
	}
	if ok, err := s.HasModule(ctx, "mod_old"); err != nil || ok {
		t.Fatalf("mod_old should be evicted: ok=%v err=%v", ok, err)
	}
	stAfterOld, err := s.Stats(ctx)
	if err != nil {
		t.Fatal(err)
	}
	if stAfterOld.CachedFileStamps != len(stamps) {
		t.Fatalf("CachedFileStamps = %d, want %d preserved when older module eviction suffices", stAfterOld.CachedFileStamps, len(stamps))
	}

	tightBudget := int64(1024 * 1024)
	if repOld.DiskBytesAfter <= tightBudget {
		t.Fatalf("test setup: DiskBytesAfter = %d, want > %d", repOld.DiskBytesAfter, tightBudget)
	}
	rep, err := s.EnforceBudget(ctx, tightBudget, clk.Now())
	if err != nil {
		t.Fatalf("EnforceBudget(tightBudget): %v", err)
	}
	if rep.DiskBytesAfter > tightBudget {
		t.Fatalf("DiskBytesAfter = %d, want <= %d (report=%+v)", rep.DiskBytesAfter, tightBudget, rep)
	}
	if rep.EvictedModules != 0 || rep.EvictedProofs != 0 {
		t.Fatalf("older file_stamps should be evicted before newer mod1/proof1: %+v", rep)
	}
	if ok, err := s.HasModule(ctx, "mod1"); err != nil || !ok {
		t.Fatalf("mod1 was wiped by older file_stamps: ok=%v err=%v", ok, err)
	}
	if _, hit, err := s.GetProof(ctx, "proof1"); err != nil || !hit {
		t.Fatalf("proof1 was wiped by older file_stamps: hit=%v err=%v", hit, err)
	}
	st, err := s.Stats(ctx)
	if err != nil {
		t.Fatal(err)
	}
	if st.CachedFileStamps == 0 || st.CachedFileStamps >= len(stamps) {
		t.Fatalf("CachedFileStamps = %d, want partial trim in (0, %d)", st.CachedFileStamps, len(stamps))
	}

	stampsBeforeFollowUp := st.CachedFileStamps
	alloc2 := writeModuleBundle(t, s, "cd/mod2", 2, 256*1024)
	if err := s.RegisterModule(ctx, "mod2", "cd/mod2", alloc2); err != nil {
		t.Fatal(err)
	}
	beforeFollowUp, err := s.liveDiskBytes()
	if err != nil {
		t.Fatal(err)
	}
	if beforeFollowUp <= tightBudget {
		t.Fatalf("test setup: beforeFollowUp = %d, want > %d", beforeFollowUp, tightBudget)
	}
	repNext, err := s.EnforceBudget(ctx, tightBudget, clk.Now())
	if err != nil {
		t.Fatalf("EnforceBudget(follow-up): %v", err)
	}
	if repNext.DiskBytesAfter > tightBudget {
		t.Fatalf("follow-up DiskBytesAfter = %d, want <= %d", repNext.DiskBytesAfter, tightBudget)
	}
	if repNext.EvictedModules != 0 || repNext.EvictedProofs != 0 {
		t.Fatalf("follow-up check evicted newer module/proof instead of older stamps: %+v", repNext)
	}
	if ok, err := s.HasModule(ctx, "mod1"); err != nil || !ok {
		t.Fatalf("mod1 missing after follow-up EnforceBudget: ok=%v err=%v", ok, err)
	}
	if ok, err := s.HasModule(ctx, "mod2"); err != nil || !ok {
		t.Fatalf("mod2 missing after follow-up EnforceBudget: ok=%v err=%v", ok, err)
	}
	stFollowUp, err := s.Stats(ctx)
	if err != nil {
		t.Fatal(err)
	}
	if stFollowUp.CachedFileStamps >= stampsBeforeFollowUp {
		t.Fatalf("expected follow-up EnforceBudget to trim older stamps below %d, got %d", stampsBeforeFollowUp, stFollowUp.CachedFileStamps)
	}
}

func TestEnforceBudgetInterleavedFileStampsAndModulesLRU(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(1_000_000)
	s, err := Open(t.TempDir(), WithNow(clk.Now), WithTouchInterval(0))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	pad := `["` + strings.Repeat("Stamp", 160) + `"]`
	makeStamps := func(prefix string, n int) []FileStamp {
		out := make([]FileStamp, n)
		for i := range out {
			out[i] = FileStamp{
				Path:        filepath.Join(string(filepath.Separator), prefix, fmt.Sprintf("Mod%05d.lean", i)),
				SizeBytes:   128,
				MtimeNS:     int64(i + 1),
				Ino:         uint64(i + 1),
				SHA256:      make([]byte, 32),
				ImportsJSON: pad,
			}
		}
		return out
	}
	oldPrefix := filepath.Join(string(filepath.Separator), "old")
	newPrefix := filepath.Join(string(filepath.Separator), "new")

	if err := s.UpsertFileStamps(ctx, makeStamps("old", 400)); err != nil {
		t.Fatal(err)
	}
	clk.Advance(time.Hour)
	allocMid := writeModuleBundle(t, s, "aa/mod_mid", 10, 128*1024)
	if err := s.RegisterModule(ctx, "mod_mid", "aa/mod_mid", allocMid); err != nil {
		t.Fatal(err)
	}
	clk.Advance(time.Hour)
	if err := s.UpsertFileStamps(ctx, makeStamps("new", 400)); err != nil {
		t.Fatal(err)
	}
	allocEq := writeModuleBundle(t, s, "bb/mod_eq", 11, 128*1024)
	if err := s.RegisterModule(ctx, "mod_eq", "bb/mod_eq", allocEq); err != nil {
		t.Fatal(err)
	}
	if _, err := s.walCheckpointTruncate(ctx); err != nil {
		t.Fatal(err)
	}

	totalBytes, err := s.liveDiskBytes()
	if err != nil {
		t.Fatal(err)
	}
	oldPrefixMap, err := s.LoadFileStampsByPrefix(ctx, oldPrefix)
	if err != nil || len(oldPrefixMap) != 400 {
		t.Fatalf("setup old stamps = %d err=%v", len(oldPrefixMap), err)
	}
	budgetStage1 := totalBytes - 450*1024
	rep1, err := s.EnforceBudget(ctx, budgetStage1, clk.Now())
	if err != nil {
		t.Fatalf("EnforceBudget(stage1): %v", err)
	}
	if rep1.DiskBytesAfter > budgetStage1 {
		t.Fatalf("stage1 DiskBytesAfter = %d > %d", rep1.DiskBytesAfter, budgetStage1)
	}
	oldLeft, err := s.LoadFileStampsByPrefix(ctx, oldPrefix)
	if err != nil {
		t.Fatal(err)
	}
	if len(oldLeft) != 0 {
		t.Fatalf("expected all /old stamps evicted before mod_mid, %d remain", len(oldLeft))
	}
	if ok, err := s.HasModule(ctx, "mod_mid"); err != nil || ok {
		t.Fatalf("expected mod_mid evicted before /new stamps: ok=%v err=%v", ok, err)
	}
	newLeft1, err := s.LoadFileStampsByPrefix(ctx, newPrefix)
	if err != nil {
		t.Fatal(err)
	}
	if len(newLeft1) != 400 {
		t.Fatalf("expected all 400 /new stamps preserved when evicting /old + mod_mid sufficed, got %d", len(newLeft1))
	}
	if ok, err := s.HasModule(ctx, "mod_eq"); err != nil || !ok {
		t.Fatalf("expected mod_eq preserved in stage1: ok=%v err=%v", ok, err)
	}

	budgetStage2 := rep1.DiskBytesAfter - 100*1024
	rep2, err := s.EnforceBudget(ctx, budgetStage2, clk.Now())
	if err != nil {
		t.Fatalf("EnforceBudget(stage2): %v", err)
	}
	if rep2.DiskBytesAfter > budgetStage2 {
		t.Fatalf("stage2 DiskBytesAfter = %d > %d", rep2.DiskBytesAfter, budgetStage2)
	}
	if rep2.EvictedModules != 0 {
		t.Fatalf("expected /new stamps evicted before equal-timestamp mod_eq, got EvictedModules=%d", rep2.EvictedModules)
	}
	if ok, err := s.HasModule(ctx, "mod_eq"); err != nil || !ok {
		t.Fatalf("mod_eq was evicted before equal-timestamp /new stamps: ok=%v err=%v", ok, err)
	}
	newLeft2, err := s.LoadFileStampsByPrefix(ctx, newPrefix)
	if err != nil {
		t.Fatal(err)
	}
	if len(newLeft2) >= len(newLeft1) {
		t.Fatalf("expected /new stamps trimmed below %d, got %d", len(newLeft1), len(newLeft2))
	}
}

func TestSweepDeadWorktreesSkipsLivePIDTempDirs(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(2_000_000)
	s, err := Open(t.TempDir(), WithNow(clk.Now), WithOrphanTempGrace(time.Hour))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	cmd := exec.Command("true")
	if err := cmd.Run(); err != nil {
		t.Fatalf("run true for dead pid: %v", err)
	}
	deadPID := cmd.Process.Pid
	livePID := os.Getpid()

	liveDirs := []string{
		filepath.Join(s.ModulesDir(), fmt.Sprintf("tmp.%d.1", livePID)),
		filepath.Join(s.WorktreesDir(), fmt.Sprintf("run.%d.2", livePID)),
		filepath.Join(s.ModulesDir(), fmt.Sprintf("tmp.del.%d.3", livePID)),
	}
	deadDirs := []string{
		filepath.Join(s.ModulesDir(), fmt.Sprintf("tmp.%d.1", deadPID)),
		filepath.Join(s.WorktreesDir(), fmt.Sprintf("run.%d.2", deadPID)),
		filepath.Join(s.ModulesDir(), fmt.Sprintf("tmp.del.%d.3", deadPID)),
		filepath.Join(s.CacheDir(), "tmp.stale"),
	}

	oldTime := clk.Now().Add(-2 * time.Hour)
	for _, dir := range append(append([]string(nil), liveDirs...), deadDirs...) {
		if err := os.MkdirAll(dir, 0o700); err != nil {
			t.Fatal(err)
		}
		f := filepath.Join(dir, "artifact.tmp")
		if err := os.WriteFile(f, []byte("data"), 0o600); err != nil {
			t.Fatal(err)
		}
		_ = os.Chtimes(f, oldTime, oldTime)
		_ = os.Chtimes(dir, oldTime, oldTime)
	}

	if _, _, err := s.SweepDeadWorktrees(ctx, false); err != nil {
		t.Fatalf("SweepDeadWorktrees: %v", err)
	}

	for _, dir := range liveDirs {
		if _, err := os.Stat(dir); err != nil {
			t.Fatalf("live PID temp dir %s was removed: %v", dir, err)
		}
	}
	for _, dir := range deadDirs {
		if _, err := os.Stat(dir); !errors.Is(err, os.ErrNotExist) {
			t.Fatalf("dead/stale temp dir %s was not removed: err=%v", dir, err)
		}
	}

	clk.Advance(24 * time.Hour)
	if _, _, err := s.SweepDeadWorktrees(ctx, false); err != nil {
		t.Fatalf("SweepDeadWorktrees(after max age): %v", err)
	}
	for _, dir := range liveDirs {
		if _, err := os.Stat(dir); !errors.Is(err, os.ErrNotExist) {
			t.Fatalf("live PID temp dir %s past max age was not removed: err=%v", dir, err)
		}
	}
}

func TestOldestCandidatesBatchUsesLRUIndexes(t *testing.T) {
	s, err := Open(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	rows, err := s.readDB.Query("EXPLAIN QUERY PLAN "+oldestCandidatesQuery, evictTxBatchLimit)
	if err != nil {
		t.Fatalf("EXPLAIN QUERY PLAN: %v", err)
	}
	defer func() { _ = rows.Close() }()

	var details []string
	for rows.Next() {
		var id, parent, notused int
		var detail string
		if err := rows.Scan(&id, &parent, &notused, &detail); err != nil {
			t.Fatal(err)
		}
		details = append(details, detail)
	}
	if err := rows.Err(); err != nil {
		t.Fatal(err)
	}
	joined := strings.Join(details, "\n")
	if !strings.Contains(joined, "USING INDEX idx_modules_lru") {
		t.Fatalf("batch query plan does not use idx_modules_lru:\n%s", joined)
	}
	if !strings.Contains(joined, "USING INDEX idx_proofs_lru") {
		t.Fatalf("batch query plan does not use idx_proofs_lru:\n%s", joined)
	}
	if n := strings.Count(joined, "TEMP B-TREE"); n > 1 {
		t.Fatalf("expected at most 1 outer temp B-tree, got %d:\n%s", n, joined)
	}
}

func TestEnforceBudgetBatchedMixedLRUOrderAnd24hCounters(t *testing.T) {
	ctx := context.Background()
	const nowUnix = int64(20_000_000)
	const day = int64(86400)
	clk := newFakeClock(nowUnix)

	s, err := Open(t.TempDir(), WithNow(clk.Now))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	// Seed 360 interleaved modules and proofs (> evictTxBatchLimit=256) spanning
	// >24h old, exact 24h boundary, <24h recent, and future clock skew.
	type seededItem struct {
		kind     string
		key      string
		under24h bool
	}
	const total = 360
	items := make([]seededItem, 0, total)
	for i := 0; i < total; i++ {
		var ts int64
		switch {
		case i < 120:
			ts = nowUnix - day - 3600 + int64(i) // strictly >24h old
		case i == 120:
			ts = nowUnix - day // exact 24h boundary: NOT under 24h
		case i < total-10:
			ts = nowUnix - day + 1 + int64(i-121) // strictly <24h
		default:
			ts = nowUnix + 100 + int64(i) // future clock skew -> clamped to 0 (<24h)
		}
		clk.Set(ts)
		under := (nowUnix - ts) < day
		if i%2 == 0 {
			key := fmt.Sprintf("m-%04d", i)
			rel := fmt.Sprintf("%02x/%s", i%16, key)
			alloc := writeModuleBundle(t, s, rel, uint64(i+1), 8*1024)
			if err := s.RegisterModule(ctx, key, rel, alloc); err != nil {
				t.Fatal(err)
			}
			items = append(items, seededItem{kind: "module", key: key, under24h: under})
		} else {
			key := fmt.Sprintf("p-%04d", i)
			if err := s.PutProof(ctx, key, makeBlob(uint64(i+1), 8*1024)); err != nil {
				t.Fatal(err)
			}
			items = append(items, seededItem{kind: "proof", key: key, under24h: under})
		}
	}
	if _, err := s.walCheckpointTruncate(ctx); err != nil {
		t.Fatal(err)
	}

	before, err := s.liveDiskBytes()
	if err != nil {
		t.Fatal(err)
	}
	// Evict roughly 80% (~290+ entries, crossing multiple batches).
	budget := before / 5
	rep, err := s.EnforceBudget(ctx, budget, time.Unix(nowUnix, 0).UTC())
	if err != nil {
		t.Fatalf("EnforceBudget: %v", err)
	}
	if rep.DiskBytesAfter > budget {
		t.Fatalf("DiskBytesAfter = %d, want <= %d", rep.DiskBytesAfter, budget)
	}
	if rep.EvictedCount <= evictTxBatchLimit {
		t.Fatalf("expected multi-batch eviction (> %d), got %d", evictTxBatchLimit, rep.EvictedCount)
	}

	var wantMods, wantProofs, wantUnder24h int
	for i, it := range items {
		evicted := i < rep.EvictedCount
		if evicted {
			if it.kind == "module" {
				wantMods++
			} else {
				wantProofs++
			}
			if it.under24h {
				wantUnder24h++
			}
		}
		if it.kind == "module" {
			ok, err := s.HasModule(ctx, it.key)
			if err != nil {
				t.Fatal(err)
			}
			if ok == evicted {
				t.Fatalf("LRU order violation at index %d (%s): has=%v wantEvicted=%v", i, it.key, ok, evicted)
			}
		} else {
			_, hit, err := s.GetProof(ctx, it.key)
			if err != nil {
				t.Fatal(err)
			}
			if hit == evicted {
				t.Fatalf("LRU order violation at index %d (%s): hit=%v wantEvicted=%v", i, it.key, hit, evicted)
			}
		}
	}
	if rep.EvictedModules != wantMods || rep.EvictedProofs != wantProofs || rep.EvictedUnder24h != wantUnder24h {
		t.Fatalf("counts = (mods=%d proofs=%d under24h=%d), want (%d, %d, %d)",
			rep.EvictedModules, rep.EvictedProofs, rep.EvictedUnder24h, wantMods, wantProofs, wantUnder24h)
	}
	st, err := s.Stats(ctx)
	if err != nil {
		t.Fatal(err)
	}
	if st.EvictedTotal != rep.EvictedCount || st.EvictedUnder24h != wantUnder24h {
		t.Fatalf("persisted stats = (%d, %d), want (%d, %d)", st.EvictedTotal, st.EvictedUnder24h, rep.EvictedCount, wantUnder24h)
	}
}

func TestEnforceBudgetBatchHardlinkedInodesConverge(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("POSIX hardlinks require Unix")
	}
	ctx := context.Background()
	clk := newFakeClock(30_000_000)
	s, err := Open(t.TempDir(), WithNow(clk.Now))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	// 12 oldest modules all hardlinked to one 128 KiB inode, followed by 2 newer
	// independent 128 KiB modules. Unlinking the first 11 modules frees 0 bytes;
	// only removing the 12th actually frees the shared inode.
	var firstFile string
	for i := 0; i < 12; i++ {
		clk.Advance(time.Minute)
		rel := fmt.Sprintf("shared/m%02d", i)
		dir, err := s.ModuleDir(rel)
		if err != nil {
			t.Fatal(err)
		}
		if err := os.MkdirAll(dir, 0o700); err != nil {
			t.Fatal(err)
		}
		dst := filepath.Join(dir, "shared.olean")
		if i == 0 {
			if err := os.WriteFile(dst, makeBlob(77, 128*1024), 0o600); err != nil {
				t.Fatal(err)
			}
			firstFile = dst
		} else {
			if err := os.Link(firstFile, dst); err != nil {
				t.Fatal(err)
			}
		}
		alloc, err := ComputeAllocBytes(dir)
		if err != nil {
			t.Fatal(err)
		}
		if err := s.RegisterModule(ctx, fmt.Sprintf("hl-%02d", i), rel, alloc); err != nil {
			t.Fatal(err)
		}
	}
	for i := 0; i < 2; i++ {
		clk.Advance(time.Minute)
		rel := fmt.Sprintf("uniq/u%02d", i)
		alloc := writeModuleBundle(t, s, rel, uint64(200+i), 128*1024)
		if err := s.RegisterModule(ctx, fmt.Sprintf("uniq-%02d", i), rel, alloc); err != nil {
			t.Fatal(err)
		}
	}
	if _, err := s.walCheckpointTruncate(ctx); err != nil {
		t.Fatal(err)
	}

	before, err := s.liveDiskBytes()
	if err != nil {
		t.Fatal(err)
	}
	// Budget drops just the one 128 KiB shared inode while keeping both uniq modules.
	budget := before - 64*1024
	rep, err := s.EnforceBudget(ctx, budget, clk.Now())
	if err != nil {
		t.Fatalf("EnforceBudget: %v", err)
	}
	if rep.DiskBytesAfter > budget {
		t.Fatalf("DiskBytesAfter = %d > budget %d", rep.DiskBytesAfter, budget)
	}
	if rep.EvictedModules != 12 {
		t.Fatalf("EvictedModules = %d, want 12 (all shared links, 0 uniq overshoot)", rep.EvictedModules)
	}
	for i := 0; i < 2; i++ {
		if ok, err := s.HasModule(ctx, fmt.Sprintf("uniq-%02d", i)); err != nil || !ok {
			t.Fatalf("uniq-%02d was over-evicted: ok=%v err=%v", i, ok, err)
		}
	}
}

func TestEnforceBudgetBatchOverlappingRelDirsAndRollback(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(40_000_000)
	s, err := Open(t.TempDir(), WithNow(clk.Now))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	// 1. Duplicate rel_dir pair: both evicted in one batch -> dir removed.
	dupAlloc := writeModuleBundle(t, s, "dup/mod", 1, 32*1024)
	if err := s.RegisterModule(ctx, "dup-1", "dup/mod", dupAlloc); err != nil {
		t.Fatal(err)
	}
	clk.Advance(time.Minute)
	if err := s.RegisterModule(ctx, "dup-2", "dup/mod", dupAlloc); err != nil {
		t.Fatal(err)
	}

	// 2. Child older than parent: both evicted in one batch -> whole parent tree removed.
	clk.Advance(time.Minute)
	cpParentAlloc := writeModuleBundle(t, s, "cp", 2, 32*1024)
	cpChildAlloc := writeModuleBundle(t, s, "cp/sub", 3, 32*1024)
	if err := s.RegisterModule(ctx, "cp-child", "cp/sub", cpChildAlloc); err != nil {
		t.Fatal(err)
	}
	clk.Advance(time.Minute)
	if err := s.RegisterModule(ctx, "cp-parent", "cp", cpParentAlloc+cpChildAlloc); err != nil {
		t.Fatal(err)
	}

	// 3. Parent older than surviving child: parent evicted, child kept intact on disk.
	clk.Advance(time.Minute)
	pcParentAlloc := writeModuleBundle(t, s, "pc", 4, 32*1024)
	pcChildAlloc := writeModuleBundle(t, s, "pc/sub", 5, 32*1024)
	if err := s.RegisterModule(ctx, "pc-parent", "pc", pcParentAlloc+pcChildAlloc); err != nil {
		t.Fatal(err)
	}
	clk.Advance(10 * time.Minute)
	if err := s.RegisterModule(ctx, "pc-child", "pc/sub", pcChildAlloc); err != nil {
		t.Fatal(err)
	}
	if _, err := s.walCheckpointTruncate(ctx); err != nil {
		t.Fatal(err)
	}

	// Budget keeps pc/sub (and pc's un-removed parent file) while forcing dup-1..pc-parent out.
	before, err := s.liveDiskBytes()
	if err != nil {
		t.Fatal(err)
	}
	budget := before - dupAlloc - cpParentAlloc - cpChildAlloc + 4096
	rep, err := s.EnforceBudget(ctx, budget, clk.Now())
	if err != nil {
		t.Fatalf("EnforceBudget: %v", err)
	}
	if rep.DiskBytesAfter > budget {
		t.Fatalf("DiskBytesAfter = %d > budget %d", rep.DiskBytesAfter, budget)
	}
	if _, err := os.Stat(filepath.Join(s.ModulesDir(), "dup", "mod")); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("duplicate rel_dir was not removed after both keys evicted: %v", err)
	}
	if _, err := os.Stat(filepath.Join(s.ModulesDir(), "cp")); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("child-then-parent tree was not removed: %v", err)
	}
	if _, err := os.Stat(filepath.Join(s.ModulesDir(), "pc", "sub", "module.olean")); err != nil {
		t.Fatalf("surviving child pc/sub lost when parent evicted: %v", err)
	}

	// 4. Atomic batch rollback: valid candidate followed by tampered rel_dir in
	//    the same batch must restore the valid candidate's staged directory.
	clk.Advance(time.Minute)
	validAlloc := writeModuleBundle(t, s, "rb/valid", 6, 32*1024)
	if err := s.RegisterModule(ctx, "rb-valid", "rb/valid", validAlloc); err != nil {
		t.Fatal(err)
	}
	if _, err := s.writeDB.ExecContext(ctx,
		`INSERT INTO modules (key, rel_dir, alloc_bytes, last_used_unix, created_unix) VALUES (?, ?, ?, ?, ?)`,
		"rb-bad", "../escape", 32*1024, clk.Now().Unix()+1, clk.Now().Unix()+1,
	); err != nil {
		t.Fatal(err)
	}
	if _, err := s.EnforceBudget(ctx, 1, clk.Now()); !errors.Is(err, ErrPathEscape) {
		t.Fatalf("EnforceBudget with tampered rel_dir err = %v, want ErrPathEscape", err)
	}
	if ok, err := s.HasModule(ctx, "rb-valid"); err != nil || !ok {
		t.Fatalf("rb-valid row was not rolled back: ok=%v err=%v", ok, err)
	}
	if _, err := os.Stat(filepath.Join(s.ModulesDir(), "rb", "valid", "module.olean")); err != nil {
		t.Fatalf("rb-valid staged dir was not restored on batch rollback: %v", err)
	}
}

type cancelAfterTrashSeqCtx struct {
	context.Context
	cancel    context.CancelFunc
	store     *Store
	targetSeq uint64
}

func (c *cancelAfterTrashSeqCtx) Err() error {
	if c.store.trashSeq.Load() >= c.targetSeq {
		c.cancel()
	}
	return c.Context.Err()
}

func TestEnforceBudgetMidEvictionCancelAndRecover(t *testing.T) {
	base := context.Background()
	clk := newFakeClock(50_000_000)
	s, err := Open(t.TempDir(), WithNow(clk.Now))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	// Seed 400 modules (> evictTxBatchLimit=256) so Batch 1 commits 256 modules
	// and Batch 2 cancels mid-batch, exercising both partial-commit reporting and
	// atomic mid-batch rollback of staged renames.
	const total = 400
	var oneAlloc int64
	for i := 0; i < total; i++ {
		clk.Advance(time.Second)
		rel := fmt.Sprintf("%02x/m%04d", i%16, i)
		alloc := writeModuleBundle(t, s, rel, uint64(i+1), 8*1024)
		if i == 0 {
			oneAlloc = alloc
		}
		if err := s.RegisterModule(base, fmt.Sprintf("m-%04d", i), rel, alloc); err != nil {
			t.Fatal(err)
		}
	}
	if _, err := s.walCheckpointTruncate(base); err != nil {
		t.Fatal(err)
	}
	before, err := s.liveDiskBytes()
	if err != nil {
		t.Fatal(err)
	}
	budget := before - 350*oneAlloc

	inner, cancel := context.WithCancel(base)
	defer cancel()
	// Cancel after Batch 1 commits (256 staged) and Batch 2 has staged 20 modules.
	cancelCtx := &cancelAfterTrashSeqCtx{
		Context:   inner,
		cancel:    cancel,
		store:     s,
		targetSeq: uint64(evictTxBatchLimit + 20),
	}

	rep1, err1 := s.EnforceBudget(cancelCtx, budget, clk.Now())
	if !errors.Is(err1, context.Canceled) {
		t.Fatalf("EnforceBudget err = %v, want context.Canceled", err1)
	}
	if rep1.EvictedCount != evictTxBatchLimit {
		t.Fatalf("partial EvictedCount = %d, want %d (Batch 1 committed, Batch 2 rolled back)", rep1.EvictedCount, evictTxBatchLimit)
	}

	// Verify no tmp.del.* left behind and every remaining DB row still exists on disk.
	entries, err := os.ReadDir(s.ModulesDir())
	if err != nil {
		t.Fatal(err)
	}
	for _, e := range entries {
		if strings.HasPrefix(e.Name(), "tmp.del.") {
			t.Fatalf("leaked staged dir %q after mid-batch cancellation", e.Name())
		}
	}
	for i := rep1.EvictedCount; i < total; i++ {
		rel := fmt.Sprintf("%02x/m%04d", i%16, i)
		if _, err := os.Stat(filepath.Join(s.ModulesDir(), filepath.FromSlash(rel), "module.olean")); err != nil {
			t.Fatalf("surviving/rolled-back module %s missing on disk: %v", rel, err)
		}
	}

	// Recovery pass with fresh context must converge cleanly to <= budget.
	rep2, err2 := s.EnforceBudget(base, budget, clk.Now())
	if err2 != nil {
		t.Fatalf("recovery EnforceBudget: %v", err2)
	}
	if rep2.DiskBytesAfter > budget {
		t.Fatalf("recovery DiskBytesAfter = %d > budget %d", rep2.DiskBytesAfter, budget)
	}
	st, err := s.Stats(base)
	if err != nil {
		t.Fatal(err)
	}
	if st.EvictedTotal != rep1.EvictedCount+rep2.EvictedCount {
		t.Fatalf("persisted EvictedTotal = %d, want %d", st.EvictedTotal, rep1.EvictedCount+rep2.EvictedCount)
	}
}

func TestEnforceBudgetFastPathSkipsWalkAndReconcilesPeriodically(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(60_000_000)
	dir := t.TempDir()
	s, err := Open(dir, WithNow(clk.Now), WithExactWalkInterval(time.Hour))
	if err != nil {
		t.Fatal(err)
	}

	var sumAlloc int64
	for i := 0; i < 4; i++ {
		clk.Advance(time.Minute)
		rel := fmt.Sprintf("%02x/mod%d", i, i)
		alloc := writeModuleBundle(t, s, rel, uint64(i+1), 64*1024)
		sumAlloc += alloc
		if err := s.RegisterModule(ctx, fmt.Sprintf("mod%d", i), rel, alloc); err != nil {
			t.Fatal(err)
		}
	}
	if _, err := s.walCheckpointTruncate(ctx); err != nil {
		t.Fatal(err)
	}

	dbBytes, err := s.dbDiskBytes()
	if err != nil {
		t.Fatal(err)
	}
	budget := dbBytes + sumAlloc + 64*1024

	rep0, err := s.EnforceBudget(ctx, budget, clk.Now())
	if err != nil {
		t.Fatalf("initial EnforceBudget: %v", err)
	}
	if rep0.EvictedCount != 0 {
		t.Fatalf("initial EvictedCount = %d, want 0", rep0.EvictedCount)
	}

	unregDir := filepath.Join(s.ModulesDir(), "ff", "crash_orphan")
	if err := os.MkdirAll(unregDir, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(unregDir, "orphan.olean"), makeBlob(999, 192*1024), 0o600); err != nil {
		t.Fatal(err)
	}
	actualBytes, err := s.liveDiskBytes()
	if err != nil {
		t.Fatal(err)
	}
	if actualBytes <= budget {
		t.Fatalf("setup: actualBytes = %d, want > budget %d", actualBytes, budget)
	}

	clk.Advance(30 * time.Minute)
	repFast, err := s.EnforceBudget(ctx, budget, clk.Now())
	if err != nil {
		t.Fatalf("fast-path EnforceBudget: %v", err)
	}
	if repFast.EvictedCount != 0 {
		t.Fatalf("fast-path EvictedCount = %d, want 0 (expected walk skipped)", repFast.EvictedCount)
	}
	dbNow, err := s.dbDiskBytes()
	if err != nil {
		t.Fatal(err)
	}
	wantEstimate := dbNow + sumAlloc
	if repFast.DiskBytesAfter != wantEstimate {
		t.Fatalf("fast-path DiskBytesAfter = %d, want estimate %d", repFast.DiskBytesAfter, wantEstimate)
	}

	if err := s.Close(); err != nil {
		t.Fatal(err)
	}
	s2, err := Open(dir, WithNow(clk.Now), WithExactWalkInterval(time.Hour))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s2.Close() }()

	clk.Advance(15 * time.Minute)
	repReopen, err := s2.EnforceBudget(ctx, budget, clk.Now())
	if err != nil {
		t.Fatalf("reopened fast-path EnforceBudget: %v", err)
	}
	if repReopen.EvictedCount != 0 {
		t.Fatalf("reopened fast-path EvictedCount = %d, want 0", repReopen.EvictedCount)
	}

	clk.Advance(15 * time.Minute)
	repPeriodic, err := s2.EnforceBudget(ctx, budget, clk.Now())
	if err != nil {
		t.Fatalf("periodic exact-walk EnforceBudget: %v", err)
	}
	if repPeriodic.EvictedModules == 0 {
		t.Fatalf("expected periodic exact walk to catch unregistered bytes and evict, got %+v", repPeriodic)
	}
	if repPeriodic.DiskBytesAfter > budget {
		t.Fatalf("periodic DiskBytesAfter = %d, want <= %d", repPeriodic.DiskBytesAfter, budget)
	}
	exactAfter, err := s2.liveDiskBytes()
	if err != nil {
		t.Fatal(err)
	}
	if exactAfter > budget {
		t.Fatalf("liveDiskBytes after periodic walk = %d, want <= %d", exactAfter, budget)
	}
}

func TestEnforceBudgetFastPathSweepsDeadWorktreesAndOrphanTemps(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(61_000_000)
	root := t.TempDir()
	s, err := Open(filepath.Join(root, "cache"), WithNow(clk.Now), WithOrphanTempGrace(time.Hour), WithExactWalkInterval(time.Hour))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	liveTmpAlloc := writeModuleBundle(t, s, "tmp.live-mod", 1, 32*1024)
	if err := s.RegisterModule(ctx, "tmp.live-mod", "tmp.live-mod", liveTmpAlloc); err != nil {
		t.Fatal(err)
	}
	runTmpAlloc := writeModuleBundle(t, s, "run.live-mod", 2, 32*1024)
	if err := s.RegisterModule(ctx, "run.live-mod", "run.live-mod", runTmpAlloc); err != nil {
		t.Fatal(err)
	}

	const largeBudget = int64(64 << 20)
	if _, err := s.EnforceBudget(ctx, largeBudget, clk.Now()); err != nil {
		t.Fatal(err)
	}

	deadRepo := filepath.Join(root, "dead-wt")
	if err := os.MkdirAll(deadRepo, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := s.RecordWorktree(ctx, "dead", deadRepo); err != nil {
		t.Fatal(err)
	}
	deadOverlay := filepath.Join(s.WorktreesDir(), "dead")
	if err := os.MkdirAll(deadOverlay, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.RemoveAll(deadRepo); err != nil {
		t.Fatal(err)
	}

	staleDir := filepath.Join(s.ModulesDir(), "tmp.stale-orphan")
	if err := os.MkdirAll(staleDir, 0o700); err != nil {
		t.Fatal(err)
	}
	staleFile := filepath.Join(staleDir, "part.tmp")
	if err := os.WriteFile(staleFile, []byte("orphan"), 0o600); err != nil {
		t.Fatal(err)
	}
	oldTime := clk.Now().Add(-2 * time.Hour)
	_ = os.Chtimes(staleFile, oldTime, oldTime)
	_ = os.Chtimes(staleDir, oldTime, oldTime)

	clk.Advance(5 * time.Minute)
	rep, err := s.EnforceBudget(ctx, largeBudget, clk.Now())
	if err != nil {
		t.Fatalf("fast-path EnforceBudget: %v", err)
	}
	if rep.DeadWorktreesRemoved != 1 {
		t.Fatalf("DeadWorktreesRemoved = %d, want 1", rep.DeadWorktreesRemoved)
	}
	if _, err := os.Stat(deadOverlay); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("dead overlay not removed on fast path: %v", err)
	}
	if _, err := os.Stat(staleDir); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("stale orphan temp not removed on fast path: %v", err)
	}
	for _, keep := range []string{"tmp.live-mod", "run.live-mod"} {
		if _, err := os.Stat(filepath.Join(s.ModulesDir(), keep, "module.olean")); err != nil {
			t.Fatalf("registered module %s removed during fast-path sweep: %v", keep, err)
		}
	}
}

func TestEnforceBudgetFastPathOverCountFallsBackWithoutFalseEviction(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(62_000_000)
	s, err := Open(t.TempDir(), WithNow(clk.Now), WithExactWalkInterval(time.Hour))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	alloc := writeModuleBundle(t, s, "aa/shared", 1, 128*1024)
	if err := s.RegisterModule(ctx, "k1", "aa/shared", alloc); err != nil {
		t.Fatal(err)
	}
	if err := s.RegisterModule(ctx, "k2", "aa/shared", alloc); err != nil {
		t.Fatal(err)
	}
	if _, err := s.walCheckpointTruncate(ctx); err != nil {
		t.Fatal(err)
	}

	if _, err := s.EnforceBudget(ctx, 64<<20, clk.Now()); err != nil {
		t.Fatal(err)
	}

	exactBytes, err := s.liveDiskBytes()
	if err != nil {
		t.Fatal(err)
	}
	budget := exactBytes + alloc/2
	clk.Advance(5 * time.Minute)
	rep, err := s.EnforceBudget(ctx, budget, clk.Now())
	if err != nil {
		t.Fatalf("EnforceBudget: %v", err)
	}
	if rep.EvictedCount != 0 {
		t.Fatalf("over-count fallback falsely evicted %d entries: %+v", rep.EvictedCount, rep)
	}
	if rep.DiskBytesAfter > budget {
		t.Fatalf("DiskBytesAfter = %d, want <= %d", rep.DiskBytesAfter, budget)
	}
}

func TestEnforceBudgetFastPathDelayedAllocUnderCountAndClockSkew(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(63_000_000)
	s, err := Open(t.TempDir(), WithNow(clk.Now), WithExactWalkInterval(time.Hour))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	if _, err := s.EnforceBudget(ctx, 64<<20, clk.Now()); err != nil {
		t.Fatal(err)
	}

	for i := 0; i < 3; i++ {
		clk.Advance(time.Minute)
		rel := fmt.Sprintf("%02x/delayed%d", i, i)
		_ = writeModuleBundle(t, s, rel, uint64(i+10), 128*1024)
		if err := s.RegisterModule(ctx, fmt.Sprintf("d%d", i), rel, 0); err != nil {
			t.Fatal(err)
		}
	}
	if _, err := s.walCheckpointTruncate(ctx); err != nil {
		t.Fatal(err)
	}

	dbBytes, err := s.dbDiskBytes()
	if err != nil {
		t.Fatal(err)
	}
	budget := dbBytes + 160*1024

	repFast, err := s.EnforceBudget(ctx, budget, clk.Now())
	if err != nil {
		t.Fatal(err)
	}
	if repFast.EvictedCount != 0 {
		t.Fatalf("expected fast path before interval elapsed, evicted %d", repFast.EvictedCount)
	}

	backwardTime := clk.Now().Add(-10 * time.Minute)
	repBack, err := s.EnforceBudget(ctx, budget, backwardTime)
	if err != nil {
		t.Fatalf("backward-clock EnforceBudget: %v", err)
	}
	if repBack.EvictedModules == 0 || repBack.DiskBytesAfter > budget {
		t.Fatalf("expected backward clock skew to trigger exact walk and evict, got %+v", repBack)
	}
}

func TestEnforceBudgetZeroExactWalkIntervalAlwaysWalks(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(64_000_000)
	s, err := Open(t.TempDir(), WithNow(clk.Now), WithExactWalkInterval(0))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	alloc := writeModuleBundle(t, s, "01/m1", 1, 64*1024)
	if err := s.RegisterModule(ctx, "m1", "01/m1", alloc); err != nil {
		t.Fatal(err)
	}
	if _, err := s.walCheckpointTruncate(ctx); err != nil {
		t.Fatal(err)
	}
	dbBytes, err := s.dbDiskBytes()
	if err != nil {
		t.Fatal(err)
	}
	budget := dbBytes + alloc + 32*1024
	if _, err := s.EnforceBudget(ctx, budget, clk.Now()); err != nil {
		t.Fatal(err)
	}

	unreg := filepath.Join(s.ModulesDir(), "ee", "unreg")
	if err := os.MkdirAll(unreg, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(unreg, "blob.olean"), makeBlob(7, 128*1024), 0o600); err != nil {
		t.Fatal(err)
	}

	rep, err := s.EnforceBudget(ctx, budget, clk.Now())
	if err != nil {
		t.Fatal(err)
	}
	if rep.EvictedModules != 1 {
		t.Fatalf("WithExactWalkInterval(0) EvictedModules = %d, want 1", rep.EvictedModules)
	}
}

func TestOpenMigratesV1DBAddsLastExactWalkColumn(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(65_000_000)
	dir := t.TempDir()

	s, err := Open(dir, WithNow(clk.Now))
	if err != nil {
		t.Fatal(err)
	}
	if _, err := s.writeDB.ExecContext(ctx, `
		DROP TABLE eviction_counters;
		CREATE TABLE eviction_counters (
			id INTEGER PRIMARY KEY CHECK (id = 1),
			evicted_total INTEGER NOT NULL DEFAULT 0 CHECK (evicted_total >= 0),
			evicted_under_24h INTEGER NOT NULL DEFAULT 0 CHECK (evicted_under_24h >= 0)
		);
		INSERT INTO eviction_counters (id, evicted_total, evicted_under_24h) VALUES (1, 11, 4);
	`); err != nil {
		t.Fatal(err)
	}
	if err := s.Close(); err != nil {
		t.Fatal(err)
	}

	roBefore, err := OpenReadOnly(ctx, dir)
	if err != nil {
		t.Fatalf("OpenReadOnly pre-migration: %v", err)
	}
	stRO, err := roBefore.Stats(ctx)
	if err != nil {
		t.Fatalf("Stats pre-migration: %v", err)
	}
	if stRO.EvictedTotal != 11 || stRO.EvictedUnder24h != 4 {
		t.Fatalf("pre-migration Stats counters = (%d, %d), want (11, 4)", stRO.EvictedTotal, stRO.EvictedUnder24h)
	}
	_ = roBefore.Close()

	clk.Advance(time.Hour)
	s2, err := Open(dir, WithNow(clk.Now), WithExactWalkInterval(time.Hour))
	if err != nil {
		t.Fatalf("reopen v1 DB: %v", err)
	}
	defer func() { _ = s2.Close() }()

	var ver int
	var updatedUnix int64
	if err := s2.readDB.QueryRowContext(ctx, `SELECT version, updated_unix FROM schema_meta WHERE id = 1`).Scan(&ver, &updatedUnix); err != nil {
		t.Fatal(err)
	}
	if ver != SchemaVersion || updatedUnix != 65_000_000 {
		t.Fatalf("schema_meta = (v%d, %d), want (v%d, 65000000)", ver, updatedUnix, SchemaVersion)
	}
	stAfter, err := s2.Stats(ctx)
	if err != nil {
		t.Fatal(err)
	}
	if stAfter.EvictedTotal != 11 || stAfter.EvictedUnder24h != 4 {
		t.Fatalf("post-migration counters = (%d, %d), want (11, 4)", stAfter.EvictedTotal, stAfter.EvictedUnder24h)
	}
	if _, err := s2.EnforceBudget(ctx, 64<<20, clk.Now()); err != nil {
		t.Fatalf("post-migration EnforceBudget: %v", err)
	}
	var lastWalk int64
	if err := s2.readDB.QueryRowContext(ctx, `SELECT last_exact_walk_unix FROM eviction_counters WHERE id = 1`).Scan(&lastWalk); err != nil {
		t.Fatalf("read last_exact_walk_unix: %v", err)
	}
	if lastWalk != clk.Now().Unix() {
		t.Fatalf("last_exact_walk_unix = %d, want %d", lastWalk, clk.Now().Unix())
	}
}

func TestTempModuleRelDirsQueryUsesCoveringIndex(t *testing.T) {
	s, err := Open(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	rows, err := s.readDB.Query("EXPLAIN QUERY PLAN " + tempModuleRelDirsQuery)
	if err != nil {
		t.Fatalf("EXPLAIN QUERY PLAN: %v", err)
	}
	defer func() { _ = rows.Close() }()

	var details []string
	for rows.Next() {
		var id, parent, notused int
		var detail string
		if err := rows.Scan(&id, &parent, &notused, &detail); err != nil {
			t.Fatal(err)
		}
		details = append(details, detail)
	}
	if err := rows.Err(); err != nil {
		t.Fatal(err)
	}
	joined := strings.Join(details, "\n")
	if strings.Contains(joined, "SCAN modules") {
		t.Fatalf("tempModuleRelDirsQuery performs full table scan:\n%s", joined)
	}
	if strings.Count(joined, "USING COVERING INDEX idx_modules_rel_dir") != 2 {
		t.Fatalf("expected 2 covering index searches on idx_modules_rel_dir:\n%s", joined)
	}
}

func TestEnforceBudgetPrepareModuleEvictionDeferredUntilNeeded(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(66_000_000)
	s, err := Open(t.TempDir(), WithNow(clk.Now), WithTouchInterval(0), WithOrphanTempGrace(0), WithExactWalkInterval(time.Hour))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	modAlloc := writeModuleBundle(t, s, "aa/mod1", 1, 128*1024)
	if err := s.RegisterModule(ctx, "mod1", "aa/mod1", modAlloc); err != nil {
		t.Fatal(err)
	}
	clk.Advance(time.Minute)
	if err := s.PutProof(ctx, "p1", makeBlob(2, 128*1024)); err != nil {
		t.Fatal(err)
	}
	if _, err := s.walCheckpointTruncate(ctx); err != nil {
		t.Fatal(err)
	}

	calls := 0
	prepTrue := func(context.Context) bool {
		calls++
		return true
	}

	repExact, err := s.EnforceBudgetWithOptions(ctx, 64<<20, clk.Now(), BudgetOptions{PrepareModuleEviction: prepTrue})
	if err != nil {
		t.Fatalf("under-budget exact walk: %v", err)
	}
	if calls != 0 || repExact.EvictedCount != 0 {
		t.Fatalf("under-budget exact walk: calls=%d rep=%+v, want 0 calls and 0 evictions", calls, repExact)
	}

	clk.Advance(5 * time.Minute)
	repFast, err := s.EnforceBudgetWithOptions(ctx, 64<<20, clk.Now(), BudgetOptions{PrepareModuleEviction: prepTrue})
	if err != nil {
		t.Fatalf("under-budget fast path: %v", err)
	}
	if calls != 0 || repFast.EvictedCount != 0 {
		t.Fatalf("under-budget fast path: calls=%d rep=%+v, want 0 calls and 0 evictions", calls, repFast)
	}

	clk.Advance(time.Minute)
	for i := range 8 {
		if err := s.PutProof(ctx, fmt.Sprintf("slack-%d", i), makeBlob(uint64(10+i), 64*1024)); err != nil {
			t.Fatal(err)
		}
	}
	if _, err := s.walCheckpointTruncate(ctx); err != nil {
		t.Fatal(err)
	}
	bloatedBytes, err := s.liveDiskBytes()
	if err != nil {
		t.Fatal(err)
	}
	for i := range 8 {
		if err := s.DeleteProof(ctx, fmt.Sprintf("slack-%d", i)); err != nil {
			t.Fatal(err)
		}
	}
	freelistBudget := bloatedBytes - 256*1024
	repFreelist, err := s.EnforceBudgetWithOptions(ctx, freelistBudget, clk.Now(), BudgetOptions{PrepareModuleEviction: prepTrue})
	if err != nil {
		t.Fatalf("freelist reclaim: %v", err)
	}
	if calls != 0 || repFreelist.EvictedCount != 0 || repFreelist.DiskBytesAfter > freelistBudget {
		t.Fatalf("freelist reclaim: calls=%d rep=%+v budget=%d", calls, repFreelist, freelistBudget)
	}

	clk.Advance(2 * time.Hour)
	unregOrphan := filepath.Join(s.ModulesDir(), "bb", "orphan_mod")
	if err := os.MkdirAll(unregOrphan, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(unregOrphan, "module.olean"), makeBlob(20, 128*1024), 0o600); err != nil {
		t.Fatal(err)
	}

	var prevWalk int64
	if err := s.readDB.QueryRowContext(ctx, `SELECT last_exact_walk_unix FROM eviction_counters WHERE id = 1`).Scan(&prevWalk); err != nil {
		t.Fatal(err)
	}

	denyCalls := 0
	repDeny, err := s.EnforceBudgetWithOptions(ctx, 1, clk.Now(), BudgetOptions{
		PrepareModuleEviction: func(context.Context) bool {
			denyCalls++
			return false
		},
	})
	if err != nil {
		t.Fatalf("denied module eviction: %v", err)
	}
	if denyCalls != 1 || repDeny.EvictedModules != 0 || repDeny.EvictedProofs != 1 {
		t.Fatalf("denied module eviction: calls=%d rep=%+v", denyCalls, repDeny)
	}
	if ok, err := s.HasModule(ctx, "mod1"); err != nil || !ok {
		t.Fatalf("mod1 lost when PrepareModuleEviction denied: ok=%v err=%v", ok, err)
	}
	if _, err := os.Stat(filepath.Join(unregOrphan, "module.olean")); err != nil {
		t.Fatalf("orphan removed when PrepareModuleEviction denied: %v", err)
	}
	var walkAfterDeny int64
	if err := s.readDB.QueryRowContext(ctx, `SELECT last_exact_walk_unix FROM eviction_counters WHERE id = 1`).Scan(&walkAfterDeny); err != nil {
		t.Fatal(err)
	}
	if walkAfterDeny != prevWalk {
		t.Fatalf("last_exact_walk_unix updated on denied module eviction: got %d, want %d", walkAfterDeny, prevWalk)
	}

	skipCalls := 0
	if _, err := s.EnforceBudgetWithOptions(ctx, 1, clk.Now(), BudgetOptions{
		SkipModules: true,
		PrepareModuleEviction: func(context.Context) bool {
			skipCalls++
			return true
		},
	}); err != nil {
		t.Fatalf("SkipModules with PrepareModuleEviction: %v", err)
	}
	if skipCalls != 0 {
		t.Fatalf("PrepareModuleEviction called %d times when SkipModules=true, want 0", skipCalls)
	}

	cancelCtx, cancel := context.WithCancel(ctx)
	repCancel, err := s.EnforceBudgetWithOptions(cancelCtx, 1, clk.Now(), BudgetOptions{
		PrepareModuleEviction: func(context.Context) bool {
			cancel()
			return false
		},
	})
	if !errors.Is(err, context.Canceled) {
		t.Fatalf("canceled PrepareModuleEviction err = %v (rep=%+v), want context.Canceled", err, repCancel)
	}

	repGrant, err := s.EnforceBudgetWithOptions(ctx, 1, clk.Now(), BudgetOptions{PrepareModuleEviction: prepTrue})
	if err != nil {
		t.Fatalf("granted module eviction: %v", err)
	}
	if calls != 1 || repGrant.EvictedModules != 1 {
		t.Fatalf("granted module eviction: calls=%d rep=%+v", calls, repGrant)
	}
	if _, err := os.Stat(unregOrphan); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("orphan not swept after PrepareModuleEviction granted: %v", err)
	}
	var walkAfterGrant int64
	if err := s.readDB.QueryRowContext(ctx, `SELECT last_exact_walk_unix FROM eviction_counters WHERE id = 1`).Scan(&walkAfterGrant); err != nil {
		t.Fatal(err)
	}
	if walkAfterGrant != clk.Now().Unix() {
		t.Fatalf("last_exact_walk_unix = %d, want %d", walkAfterGrant, clk.Now().Unix())
	}
}

func TestEnforceBudgetPrepareModuleEvictionReMeasuresAfterUpgrade(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(67_000_000)
	dir := t.TempDir()
	s, err := Open(dir, WithNow(clk.Now), WithTouchInterval(0), WithOrphanTempGrace(time.Hour), WithExactWalkInterval(0))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()
	peer, err := Open(dir, WithNow(clk.Now), WithTouchInterval(0), WithOrphanTempGrace(time.Hour), WithExactWalkInterval(0))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = peer.Close() }()

	if err := s.PutProof(ctx, "p-old", makeBlob(1, 128*1024)); err != nil {
		t.Fatal(err)
	}
	clk.Advance(time.Minute)
	mod1Alloc := writeModuleBundle(t, s, "aa/mod1", 2, 128*1024)
	if err := s.RegisterModule(ctx, "mod1", "aa/mod1", mod1Alloc); err != nil {
		t.Fatal(err)
	}
	if _, err := s.walCheckpointTruncate(ctx); err != nil {
		t.Fatal(err)
	}
	beforeBytes, err := s.liveDiskBytes()
	if err != nil {
		t.Fatal(err)
	}

	budget := beforeBytes - 32*1024
	rep, err := s.EnforceBudgetWithOptions(ctx, budget, clk.Now(), BudgetOptions{
		PrepareModuleEviction: func(context.Context) bool {
			clk.Advance(time.Minute)
			mod2Alloc := writeModuleBundle(t, peer, "bb/mod2", 3, 128*1024)
			if err := peer.RegisterModule(ctx, "mod2", "bb/mod2", mod2Alloc); err != nil {
				t.Errorf("peer RegisterModule: %v", err)
				return false
			}
			return true
		},
	})
	if err != nil {
		t.Fatalf("EnforceBudgetWithOptions: %v", err)
	}
	if rep.DiskBytesAfter > budget {
		t.Fatalf("DiskBytesAfter = %d, want <= %d after concurrent module publication", rep.DiskBytesAfter, budget)
	}
	liveAfter, err := s.liveDiskBytes()
	if err != nil {
		t.Fatal(err)
	}
	if liveAfter > budget {
		t.Fatalf("liveDiskBytes = %d, want <= %d", liveAfter, budget)
	}
	if ok, err := s.HasModule(ctx, "mod1"); err != nil || ok {
		t.Fatalf("expected older mod1 evicted after peer published mod2: ok=%v err=%v", ok, err)
	}
	if ok, err := s.HasModule(ctx, "mod2"); err != nil || !ok {
		t.Fatalf("expected newer peer mod2 preserved: ok=%v err=%v", ok, err)
	}
}

func TestEnforceBudgetPrepareModuleEvictionRetriesWALAfterUpgrade(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(68_000_000)
	dir := t.TempDir()
	s, err := Open(dir, WithNow(clk.Now), WithTouchInterval(0), WithOrphanTempGrace(0), WithExactWalkInterval(0))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	if err := s.PutProof(ctx, "p-keep", makeBlob(1, 64*1024)); err != nil {
		t.Fatal(err)
	}
	if _, err := s.walCheckpointTruncate(ctx); err != nil {
		t.Fatal(err)
	}
	baseBytes, err := s.liveDiskBytes()
	if err != nil {
		t.Fatal(err)
	}

	if _, err := s.writeDB.ExecContext(ctx, `PRAGMA busy_timeout = 50;`); err != nil {
		t.Fatal(err)
	}
	pinDB, err := sql.Open("sqlite", buildDSN(s.DBPath(), true, false))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = pinDB.Close() }()
	pinTx, err := pinDB.BeginTx(ctx, &sql.TxOptions{ReadOnly: true})
	if err != nil {
		t.Fatal(err)
	}
	var dummy int
	if err := pinTx.QueryRowContext(ctx, `SELECT COUNT(*) FROM proofs`).Scan(&dummy); err != nil {
		_ = pinTx.Rollback()
		t.Fatal(err)
	}
	defer func() { _ = pinTx.Rollback() }()

	if err := s.PutProof(ctx, "p-temp", makeBlob(2, 512*1024)); err != nil {
		t.Fatal(err)
	}
	if err := s.DeleteProof(ctx, "p-temp"); err != nil {
		t.Fatal(err)
	}
	bloatedBytes, err := s.liveDiskBytes()
	if err != nil {
		t.Fatal(err)
	}
	budget := baseBytes + 64*1024
	if bloatedBytes <= budget {
		t.Fatalf("setup: bloatedBytes=%d want > budget=%d", bloatedBytes, budget)
	}

	rep, err := s.EnforceBudgetWithOptions(ctx, budget, clk.Now(), BudgetOptions{
		PrepareModuleEviction: func(context.Context) bool {
			_ = pinTx.Rollback()
			return true
		},
	})
	if err != nil {
		t.Fatalf("EnforceBudgetWithOptions: %v", err)
	}
	if rep.EvictedCount != 0 {
		t.Fatalf("EvictedCount = %d, want 0 after WAL unpinned on upgrade", rep.EvictedCount)
	}
	if rep.DiskBytesAfter > budget {
		t.Fatalf("DiskBytesAfter = %d, want <= %d", rep.DiskBytesAfter, budget)
	}
	if _, ok, err := s.GetProof(ctx, "p-keep"); err != nil || !ok {
		t.Fatalf("p-keep lost after WAL unpin: ok=%v err=%v", ok, err)
	}
}

func TestEnforceBudgetInodeTrackerHardlinksAndMultiRound(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("POSIX hardlinks require Unix")
	}
	ctx := context.Background()
	clk := newFakeClock(1_700_000_000)
	s, err := Open(t.TempDir(), WithNow(clk.Now), WithOrphanTempGrace(0))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	regMod := func(key string, populate func(dir string) error) ModuleEntry {
		t.Helper()
		rel := "00/" + key
		dir := filepath.Join(s.ModulesDir(), "00", key)
		if err := os.MkdirAll(dir, 0o700); err != nil {
			t.Fatal(err)
		}
		if err := populate(dir); err != nil {
			t.Fatal(err)
		}
		alloc, err := ComputeAllocBytes(dir)
		if err != nil {
			t.Fatal(err)
		}
		if err := s.RegisterModule(ctx, key, rel, alloc); err != nil {
			t.Fatal(err)
		}
		rec, ok, err := s.GetModule(ctx, key)
		if err != nil || !ok {
			t.Fatalf("GetModule(%s): ok=%v err=%v", key, ok, err)
		}
		return rec
	}

	m1Rec := regMod("m1", func(dir string) error {
		return os.WriteFile(filepath.Join(dir, "shared.olean"), makeBlob(1, 128*1024), 0o600)
	})
	clk.Advance(time.Second)
	regMod("m2", func(dir string) error {
		return os.Link(filepath.Join(s.ModulesDir(), filepath.FromSlash(m1Rec.RelDir), "shared.olean"), filepath.Join(dir, "shared.olean"))
	})
	clk.Advance(time.Second)
	regMod("m3", func(dir string) error {
		p := filepath.Join(dir, "a.olean")
		if err := os.WriteFile(p, makeBlob(2, 128*1024), 0o600); err != nil {
			return err
		}
		return os.Link(p, filepath.Join(dir, "b.olean"))
	})
	clk.Advance(time.Second)
	extPath := filepath.Join(t.TempDir(), "ext.olean")
	regMod("m4", func(dir string) error {
		p := filepath.Join(dir, "ext.olean")
		if err := os.WriteFile(p, makeBlob(3, 128*1024), 0o600); err != nil {
			return err
		}
		return os.Link(p, extPath)
	})
	clk.Advance(time.Second)
	m5Rec := regMod("m5", func(dir string) error {
		return os.WriteFile(filepath.Join(dir, "keep.olean"), makeBlob(4, 128*1024), 0o600)
	})

	if _, err := s.walCheckpointTruncate(ctx); err != nil {
		t.Fatal(err)
	}
	dbBytes, err := s.dbDiskBytes()
	if err != nil {
		t.Fatal(err)
	}
	budget := dbBytes + m5Rec.AllocBytes + 16*1024

	rep, err := s.EnforceBudgetWithOptions(ctx, budget, clk.Now(), BudgetOptions{
		PrepareModuleEviction: func(context.Context) bool { return true },
	})
	if err != nil {
		t.Fatalf("EnforceBudgetWithOptions: %v", err)
	}
	exactAfter, err := s.liveDiskBytes()
	if err != nil {
		t.Fatal(err)
	}
	if rep.DiskBytesAfter != exactAfter {
		t.Fatalf("DiskBytesAfter = %d, want exact liveDiskBytes %d", rep.DiskBytesAfter, exactAfter)
	}
	if rep.EvictedModules != 4 {
		t.Fatalf("EvictedModules = %d, want 4 (m1+m2 shared link, m3 intra-bundle dup link, m4 ext link)", rep.EvictedModules)
	}
	if ok, err := s.HasModule(ctx, "m5"); err != nil || !ok {
		t.Fatalf("m5 should survive: ok=%v err=%v", ok, err)
	}
}

func TestEnforceBudgetInodeTrackerDeepOrphanAndFallback(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(1_700_000_000)
	s, err := Open(t.TempDir(), WithNow(clk.Now), WithOrphanTempGrace(0))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	deepRegDir := filepath.Join(s.ModulesDir(), "a", "b", "c", "reg")
	if err := os.MkdirAll(deepRegDir, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(deepRegDir, "m.olean"), makeBlob(5, 64*1024), 0o600); err != nil {
		t.Fatal(err)
	}
	regAlloc, err := ComputeAllocBytes(deepRegDir)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := s.writeDB.ExecContext(ctx, `
		INSERT INTO modules (key, rel_dir, alloc_bytes, last_used_unix, created_unix)
		VALUES ('deep-reg', 'a/b/c/reg', ?, ?, ?)
	`, regAlloc, clk.Now().Unix(), clk.Now().Unix()); err != nil {
		t.Fatal(err)
	}

	deepOrphan := filepath.Join(s.ModulesDir(), "a", "b", "c", "orphan")
	if err := os.MkdirAll(deepOrphan, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(deepOrphan, "junk.olean"), makeBlob(6, 128*1024), 0o600); err != nil {
		t.Fatal(err)
	}
	shardOrphan := filepath.Join(s.ModulesDir(), "00", "stray")
	if err := os.MkdirAll(shardOrphan, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(shardOrphan, "junk.olean"), makeBlob(7, 128*1024), 0o600); err != nil {
		t.Fatal(err)
	}
	if _, err := s.walCheckpointTruncate(ctx); err != nil {
		t.Fatal(err)
	}
	dbBytes, err := s.dbDiskBytes()
	if err != nil {
		t.Fatal(err)
	}
	budget := dbBytes + regAlloc + 16*1024

	rep, err := s.EnforceBudget(ctx, budget, clk.Now())
	if err != nil {
		t.Fatalf("EnforceBudget: %v", err)
	}
	exactAfter, err := s.liveDiskBytes()
	if err != nil {
		t.Fatal(err)
	}
	if rep.DiskBytesAfter != exactAfter {
		t.Fatalf("DiskBytesAfter = %d, want exact %d", rep.DiskBytesAfter, exactAfter)
	}
	if rep.EvictedModules != 0 {
		t.Fatalf("EvictedModules = %d, want 0 after sweeping both shallow and deep orphans", rep.EvictedModules)
	}
	if _, statErr := os.Stat(deepOrphan); !os.IsNotExist(statErr) {
		t.Fatalf("deep orphan still exists: %v", statErr)
	}
	if _, statErr := os.Stat(shardOrphan); !os.IsNotExist(statErr) {
		t.Fatalf("shard orphan still exists: %v", statErr)
	}

	tracker := &modInodeTracker{
		dbInodes:  map[inodeKey]struct{}{},
		modInodes: map[inodeKey]modInodeEntry{{dev: 1, ino: 10}: {alloc: 4096, links: 1}},
		modBytes:  4096,
		valid:     true,
	}
	if tracker.removeInodes([]inodeKey{{dev: 1, ino: 999}}) {
		t.Fatal("expected unknown inode removal to invalidate tracker")
	}
	if tracker.valid {
		t.Fatal("expected tracker.valid == false after unknown inode")
	}
}
