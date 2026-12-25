package store

import (
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"sort"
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
	alloc := writeModuleBundle(t, s, "ab/mod1", 8, 32*1024)
	if err := s.RegisterModule(ctx, "mod1", "ab/mod1", alloc); err != nil {
		t.Fatal(err)
	}

	stampsOnlyBytes, err := s.liveDiskBytes()
	if err != nil {
		t.Fatal(err)
	}
	modBudget := stampsOnlyBytes - alloc/2
	repMod, err := s.EnforceBudget(ctx, modBudget, clk.Now())
	if err != nil {
		t.Fatalf("EnforceBudget(modBudget): %v", err)
	}
	if repMod.DiskBytesAfter > modBudget {
		t.Fatalf("DiskBytesAfter = %d, want <= %d", repMod.DiskBytesAfter, modBudget)
	}
	stAfterMod, err := s.Stats(ctx)
	if err != nil {
		t.Fatal(err)
	}
	if stAfterMod.CachedFileStamps != len(stamps) {
		t.Fatalf("CachedFileStamps = %d, want %d preserved when module eviction suffices", stAfterMod.CachedFileStamps, len(stamps))
	}

	tightBudget := int64(512 * 1024)
	if repMod.DiskBytesAfter <= tightBudget {
		t.Fatalf("test setup: DiskBytesAfter = %d, want > %d", repMod.DiskBytesAfter, tightBudget)
	}
	rep, err := s.EnforceBudget(ctx, tightBudget, clk.Now())
	if err != nil {
		t.Fatalf("EnforceBudget(tightBudget): %v", err)
	}
	if rep.DiskBytesAfter > tightBudget {
		t.Fatalf("DiskBytesAfter = %d, want <= %d (report=%+v)", rep.DiskBytesAfter, tightBudget, rep)
	}
	st, err := s.Stats(ctx)
	if err != nil {
		t.Fatal(err)
	}
	if st.CachedFileStamps >= len(stamps) {
		t.Fatalf("CachedFileStamps = %d, expected eviction below %d", st.CachedFileStamps, len(stamps))
	}

	alloc2 := writeModuleBundle(t, s, "cd/mod2", 2, 16*1024)
	if err := s.RegisterModule(ctx, "mod2", "cd/mod2", alloc2); err != nil {
		t.Fatal(err)
	}
	repNext, err := s.EnforceBudget(ctx, tightBudget, clk.Now())
	if err != nil {
		t.Fatalf("EnforceBudget(follow-up): %v", err)
	}
	if repNext.EvictedModules != 0 {
		t.Fatalf("follow-up check evicted new module due to zero headroom after file_stamps trim: %+v", repNext)
	}
	if ok, err := s.HasModule(ctx, "mod2"); err != nil || !ok {
		t.Fatalf("mod2 missing after follow-up EnforceBudget: ok=%v err=%v", ok, err)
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

func TestHasOverlappingModuleRefIndexedAndQueryPlan(t *testing.T) {
	ctx := context.Background()
	s, err := Open(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	// Verify EXPLAIN QUERY PLAN uses covering index idx_modules_rel_dir and LRU indexes.
	explain := func(q string, args ...any) string {
		rows, err := s.readDB.QueryContext(ctx, "EXPLAIN QUERY PLAN "+q, args...)
		if err != nil {
			t.Fatalf("EXPLAIN QUERY PLAN %q: %v", q, err)
		}
		defer func() { _ = rows.Close() }()
		var lines []string
		for rows.Next() {
			var id, parent, notused int
			var detail string
			if err := rows.Scan(&id, &parent, &notused, &detail); err != nil {
				t.Fatal(err)
			}
			lines = append(lines, detail)
		}
		if err := rows.Err(); err != nil {
			t.Fatal(err)
		}
		return strings.Join(lines, "\n")
	}

	for _, tc := range []struct {
		name string
		sql  string
		args []any
		want string
	}{
		{"depth1", overlapQueryDepth1, []any{"k1", "mod1", "mod1/", "mod10"}, "USING COVERING INDEX idx_modules_rel_dir"},
		{"depth2", overlapQueryDepth2, []any{"k1", "ab/foo", "ab", "ab/foo/", "ab/foo0"}, "USING COVERING INDEX idx_modules_rel_dir"},
		{"desc", overlapDescendantQuery, []any{"k1", "a/b/c/", "a/b/c0"}, "USING COVERING INDEX idx_modules_rel_dir"},
		{"oldest_modules", oldestModulesQuery, []any{evictionTxBatchLimit}, "USING INDEX idx_modules_lru"},
		{"oldest_proofs", oldestProofsQuery, []any{evictionTxBatchLimit}, "USING INDEX idx_proofs_lru"},
	} {
		plan := explain(tc.sql, tc.args...)
		if !strings.Contains(plan, tc.want) {
			t.Errorf("%s plan missing %q:\n%s", tc.name, tc.want, plan)
		}
		if strings.HasPrefix(tc.name, "depth") || tc.name == "desc" {
			if strings.Contains(plan, "SCAN modules") {
				t.Errorf("%s plan unexpectedly performs full SCAN modules:\n%s", tc.name, plan)
			}
		}
	}

	// Seed exact, ancestor, descendant, sibling-prefix, and wildcard entries.
	entries := []struct {
		key string
		rel string
	}{
		{"k-exact-1", "ab/foo"},
		{"k-exact-2", "ab/foo"},
		{"k-sib-bar", "ab/foobar"},
		{"k-sib-zero", "ab/foo0"},
		{"k-sib-dash", "ab/foo-bar"},
		{"k-sib-dot", "ab/foo.bar"},
		{"k-only", "ab/only"},
		{"k-anc", "top"},
		{"k-deep-child", "nest/mid/leaf"},
		{"k-wild-us", "a_b/m1"},
		{"k-wild-x", "axb/m1"},
		{"k-wild-pct", "p%q/m1"},
	}
	for _, e := range entries {
		if err := s.RegisterModule(ctx, e.key, e.rel, 4096); err != nil {
			t.Fatalf("RegisterModule(%q, %q): %v", e.key, e.rel, err)
		}
	}

	tx, err := s.writeDB.BeginTx(ctx, nil)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = tx.Rollback() }()

	cases := []struct {
		name       string
		relDir     string
		excludeKey string
		want       bool
	}{
		{"exact_other_key", "ab/foo", "k-exact-1", true},
		{"exact_only_self", "ab/only", "k-only", false},
		{"sibling_foobar_not_overlap", "ab/foobar", "k-sib-bar", false},
		{"sibling_foo0_not_overlap", "ab/foo0", "k-sib-zero", false},
		{"sibling_foo_dash_not_overlap", "ab/foo-bar", "k-sib-dash", false},
		{"sibling_foo_dot_not_overlap", "ab/foo.bar", "k-sib-dot", false},
		{"ancestor_match_depth2", "top/sub", "k-none", true},
		{"ancestor_match_depth3", "top/sub/deep", "k-none", true},
		{"ancestor_non_match_prefix", "top2/sub", "k-none", false},
		{"descendant_match_depth1", "nest", "k-none", true},
		{"descendant_match_depth2", "nest/mid", "k-none", true},
		{"descendant_non_match_sibling", "nest/mi", "k-none", false},
		{"wildcard_underscore_literal", "a_b/m1", "k-wild-us", false},
		{"wildcard_percent_literal", "p%q/m1", "k-wild-pct", false},
	}
	var stmts overlapStmts
	defer stmts.close()
	for _, tc := range cases {
		got, err := hasOverlappingModuleRef(ctx, tx, tc.relDir, tc.excludeKey)
		if err != nil {
			t.Fatalf("%s: %v", tc.name, err)
		}
		if got != tc.want {
			t.Errorf("%s (unprepared): hasOverlappingModuleRef(%q, %q) = %v, want %v", tc.name, tc.relDir, tc.excludeKey, got, tc.want)
		}
		gotPrep, err := hasOverlappingModuleRefWithStmts(ctx, tx, &stmts, tc.relDir, tc.excludeKey)
		if err != nil {
			t.Fatalf("%s (prepared): %v", tc.name, err)
		}
		if gotPrep != tc.want {
			t.Errorf("%s (prepared): hasOverlappingModuleRef(%q, %q) = %v, want %v", tc.name, tc.relDir, tc.excludeKey, gotPrep, tc.want)
		}
	}
}

func TestOpenSchemaV1BackfillsRelDirIndex(t *testing.T) {
	ctx := context.Background()
	dir := t.TempDir()
	s, err := Open(dir)
	if err != nil {
		t.Fatal(err)
	}
	if err := s.RegisterModule(ctx, "m1", "ab/m1", 4096); err != nil {
		t.Fatal(err)
	}
	if _, err := s.writeDB.ExecContext(ctx, `UPDATE eviction_counters SET evicted_total = 7, evicted_under_24h = 3 WHERE id = 1`); err != nil {
		t.Fatal(err)
	}
	// Simulate a pre-existing schema v1 database created before idx_modules_rel_dir existed.
	if _, err := s.writeDB.ExecContext(ctx, `DROP INDEX IF EXISTS idx_modules_rel_dir`); err != nil {
		t.Fatal(err)
	}
	if err := s.Close(); err != nil {
		t.Fatal(err)
	}

	s2, err := Open(dir)
	if err != nil {
		t.Fatalf("re-Open schema v1 without idx_modules_rel_dir: %v", err)
	}
	defer func() { _ = s2.Close() }()

	var idxCount int
	if err := s2.readDB.QueryRowContext(ctx, `SELECT COUNT(*) FROM sqlite_master WHERE type = 'index' AND name = 'idx_modules_rel_dir'`).Scan(&idxCount); err != nil {
		t.Fatal(err)
	}
	if idxCount != 1 {
		t.Fatalf("idx_modules_rel_dir count = %d, want 1", idxCount)
	}
	st, err := s2.Stats(ctx)
	if err != nil {
		t.Fatal(err)
	}
	if st.SchemaVersion != SchemaVersion || st.CachedModules != 1 || st.EvictedTotal != 7 || st.EvictedUnder24h != 3 {
		t.Fatalf("unexpected stats after v1 index backfill: %+v", st)
	}
}

func TestCollapseNestedPathsEquivalence(t *testing.T) {
	naive := func(paths []string) []string {
		cleaned := make([]string, 0, len(paths))
		for _, p := range paths {
			if p == "" {
				continue
			}
			cleaned = append(cleaned, filepath.Clean(p))
		}
		sort.Slice(cleaned, func(i, j int) bool {
			if len(cleaned[i]) != len(cleaned[j]) {
				return len(cleaned[i]) < len(cleaned[j])
			}
			return cleaned[i] < cleaned[j]
		})
		out := make([]string, 0, len(cleaned))
		sep := string(filepath.Separator)
		for _, p := range cleaned {
			covered := false
			for _, prev := range out {
				if p == prev || strings.HasPrefix(p, prev+sep) {
					covered = true
					break
				}
			}
			if !covered {
				out = append(out, p)
			}
		}
		return out
	}

	cases := [][]string{
		nil,
		{"", ""},
		{"/a/b", "/a/b/", "/a/b/c", "/a/b/c/d", "/a/bc", "/a/b-c", "/a/b.c", "/a/b0"},
		{"/cache/modules/ab/foo", "/cache/modules/ab/foobar", "/cache/modules/ab/foo-bar", "/cache/modules/ab/foo/sub", "/cache/modules/ab/foo"},
		{"a/b", "a/b/c", "a/bc", "a", "b/c", "b/c/d"},
		{".", "../foo", "../foo/bar", "rel/sub"},
	}
	for i, tc := range cases {
		got := collapseNestedPaths(tc)
		want := naive(tc)
		if !slices.Equal(got, want) {
			t.Errorf("case %d: got=%v want=%v", i, got, want)
		}
	}

	// Root path "/" covers absolute descendants.
	rootGot := collapseNestedPaths([]string{"/a/b", "/", "/c"})
	if !slices.Equal(rootGot, []string{"/"}) {
		t.Errorf("root collapse got=%v want=[/]", rootGot)
	}
}

func TestEnforceBudgetBatchedLRUChurnCountersAndHardlinks(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("POSIX hardlinks require Unix")
	}
	ctx := context.Background()
	const day = int64(86400)
	const nowUnix = int64(20_000_000)
	clk := newFakeClock(nowUnix)
	cacheDir := filepath.Join(t.TempDir(), "cache")
	s, err := Open(cacheDir, WithNow(clk.Now))
	if err != nil {
		t.Fatal(err)
	}

	// Seed 310 entries (> evictionTxBatchLimit=256):
	//   - 200 old (>24h): 100 modules + 100 proofs interleaved
	//   - 110 recent (<24h): 55 modules + 55 proofs interleaved, including
	//     hardlinked module pairs and overlapping rel_dir rows.
	const blobSz = 8 * 1024
	blob := makeBlob(11, blobSz)
	var prevPairFile string
	for i := 0; i < 310; i++ {
		var ts int64
		if i < 200 {
			ts = nowUnix - day - 1000 + int64(i)
		} else {
			ts = nowUnix - 500 + int64(i-200)
		}
		clk.Set(ts)
		if i%2 == 0 {
			rel := fmt.Sprintf("%02x/mod-%03d", i%32, i)
			dir, err := s.ModuleDir(rel)
			if err != nil {
				t.Fatal(err)
			}
			if err := os.MkdirAll(dir, 0o700); err != nil {
				t.Fatal(err)
			}
			fp := filepath.Join(dir, "module.olean")
			if i >= 200 && i < 220 && i%4 == 2 && prevPairFile != "" {
				if err := os.Link(prevPairFile, fp); err != nil {
					t.Fatal(err)
				}
			} else {
				if err := os.WriteFile(fp, blob, 0o600); err != nil {
					t.Fatal(err)
				}
				prevPairFile = fp
			}
			alloc, err := ComputeAllocBytes(dir)
			if err != nil {
				t.Fatal(err)
			}
			if err := s.RegisterModule(ctx, fmt.Sprintf("m-%03d", i), rel, alloc); err != nil {
				t.Fatal(err)
			}
		} else {
			if err := s.PutProof(ctx, fmt.Sprintf("p-%03d", i), blob); err != nil {
				t.Fatal(err)
			}
		}
	}

	// Add two keys sharing the same rel_dir in the oldest window so both get evicted
	// in the same batch: first delete must keep the directory, second must remove it.
	clk.Set(nowUnix - day - 2000)
	sharedAlloc := writeModuleBundle(t, s, "sh/shared", 99, blobSz)
	if err := s.RegisterModule(ctx, "shared-a", "sh/shared", sharedAlloc); err != nil {
		t.Fatal(err)
	}
	clk.Set(nowUnix - day - 1999)
	if err := s.RegisterModule(ctx, "shared-b", "sh/shared", sharedAlloc); err != nil {
		t.Fatal(err)
	}

	if err := s.walCheckpointTruncate(ctx); err != nil {
		t.Fatal(err)
	}
	before, err := s.liveDiskBytes()
	if err != nil {
		t.Fatal(err)
	}

	// Under-budget check first: 0 evictions and exact DiskBytesAfter == DiskBytesBefore.
	underRep, err := s.EnforceBudget(ctx, before+1<<20, time.Unix(nowUnix, 0).UTC())
	if err != nil {
		t.Fatalf("under-budget EnforceBudget: %v", err)
	}
	if underRep.EvictedCount != 0 || underRep.DiskBytesAfter != underRep.DiskBytesBefore {
		t.Fatalf("unexpected under-budget report: %+v", underRep)
	}

	// Tight budget forcing > 256 evictions (multiple batches), spanning both >24h
	// and <24h entries as well as hardlinked pairs and shared rel_dir rows.
	budget := before / 6
	rep, err := s.EnforceBudget(ctx, budget, time.Unix(nowUnix, 0).UTC())
	if err != nil {
		t.Fatalf("over-budget EnforceBudget: %v", err)
	}
	if rep.DiskBytesAfter > budget {
		t.Fatalf("DiskBytesAfter = %d > budget %d (report=%+v)", rep.DiskBytesAfter, budget, rep)
	}
	if rep.EvictedCount <= evictionTxBatchLimit {
		t.Fatalf("expected multi-batch eviction (> %d), got %d", evictionTxBatchLimit, rep.EvictedCount)
	}
	if rep.EvictedCount != rep.EvictedModules+rep.EvictedProofs {
		t.Fatalf("eviction sum mismatch: %+v", rep)
	}
	// Exactly 202 entries are >= 24h old (shared-a, shared-b, and i=0..199);
	// every eviction beyond those 202 must be counted in EvictedUnder24h.
	wantUnder24h := rep.EvictedCount - 202
	if rep.EvictedUnder24h != wantUnder24h {
		t.Fatalf("EvictedUnder24h = %d, want %d (EvictedCount=%d)", rep.EvictedUnder24h, wantUnder24h, rep.EvictedCount)
	}
	if _, err := os.Stat(filepath.Join(s.ModulesDir(), "sh", "shared")); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("shared rel_dir not removed after both shared-a and shared-b evicted in same batch: err=%v", err)
	}

	// Newest entry (i=309, proof) must survive; oldest (shared-a, m-000, p-001) must be gone.
	if _, hit, err := s.GetProof(ctx, "p-309"); err != nil || !hit {
		t.Fatalf("newest proof p-309 evicted: hit=%v err=%v", hit, err)
	}
	if ok, err := s.HasModule(ctx, "m-000"); err != nil || ok {
		t.Fatalf("oldest module m-000 survived: ok=%v err=%v", ok, err)
	}

	// Counters must match persisted DB state after reopen.
	if err := s.Close(); err != nil {
		t.Fatal(err)
	}
	s2, err := Open(cacheDir)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s2.Close() }()
	st, err := s2.Stats(ctx)
	if err != nil {
		t.Fatal(err)
	}
	if st.EvictedTotal != rep.EvictedCount || st.EvictedUnder24h != rep.EvictedUnder24h {
		t.Fatalf("persisted counters = (%d, %d), want (%d, %d)", st.EvictedTotal, st.EvictedUnder24h, rep.EvictedCount, rep.EvictedUnder24h)
	}
}
