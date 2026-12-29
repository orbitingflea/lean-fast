package store

import (
	"context"
	"database/sql"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"
)

// Issue #61: interleaved file_stamps deletions inside evictCandidatesBatchTx
// must credit freed stamp freelist bytes to batch.estimatedFreed so subsequent
// proof evictions in the same batch do not over-evict newer entries.
func TestEnforceBudgetInterleavedStampsCreditEstimatedFreed(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(70_000_000)
	s, err := Open(t.TempDir(), WithNow(clk.Now), WithTouchInterval(0), WithExactWalkInterval(0))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	// Seed old file_stamps occupying ~250 KiB in SQLite (fewer than fileStampEvictBatchLimit=512
	// so all old stamps are deleted in one interleaved step and the batch continues to proofs).
	pad := `["` + strings.Repeat("S", 700) + `"]`
	stamps := make([]FileStamp, 300)
	for i := range stamps {
		stamps[i] = FileStamp{
			Path:        fmt.Sprintf("/proj/old/Mod%04d.lean", i),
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
	if _, err := s.walCheckpointTruncate(ctx); err != nil {
		t.Fatal(err)
	}
	afterStamps, err := s.liveDiskBytes()
	if err != nil {
		t.Fatal(err)
	}

	// Seed 10 newer proofs (32 KiB each).
	const proofCount = 10
	const proofSize = 32 * 1024
	for i := 0; i < proofCount; i++ {
		clk.Advance(time.Minute)
		if err := s.PutProof(ctx, fmt.Sprintf("p%02d", i), makeBlob(uint64(i+1), proofSize)); err != nil {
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

	// Set budget so freeing all old stamps plus 1-2 proofs suffices.
	// Before the #61 fix, freed stamp bytes are omitted from batch.estimatedFreed,
	// so the batch keeps evicting proofs until proof bytes alone cover the entire
	// target (~250 KiB -> 8+ proofs evicted instead of 1-2).
	stampBytes := afterStamps - 32*1024
	if stampBytes < 100*1024 {
		t.Fatalf("setup: expected >= 100 KiB of stamps, afterStamps=%d", afterStamps)
	}
	budget := before - stampBytes - proofSize/2
	rep, err := s.EnforceBudget(ctx, budget, clk.Now())
	if err != nil {
		t.Fatalf("EnforceBudget: %v", err)
	}
	if rep.DiskBytesAfter > budget {
		t.Fatalf("DiskBytesAfter = %d > budget %d", rep.DiskBytesAfter, budget)
	}
	if rep.EvictedProofs > 3 {
		t.Fatalf("over-evicted proofs after interleaved stamp deletion: EvictedProofs = %d (want <= 3)", rep.EvictedProofs)
	}
}

// Issue #75 item 1: when a concurrent reader pins the WAL so
// PRAGMA wal_checkpoint(TRUNCATE) reports busy == 1, EnforceBudget must stop
// instead of wiping all live rows.
func TestEnforceBudgetStopsOnWALPinnedReader(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(71_000_000)
	dir := t.TempDir()
	s, err := Open(dir, WithNow(clk.Now), WithTouchInterval(0), WithExactWalkInterval(0))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	// Seed live proofs and modules.
	for i := 0; i < 6; i++ {
		clk.Advance(time.Minute)
		if err := s.PutProof(ctx, fmt.Sprintf("p%d", i), makeBlob(uint64(i+1), 64*1024)); err != nil {
			t.Fatal(err)
		}
	}
	if _, err := s.walCheckpointTruncate(ctx); err != nil {
		t.Fatal(err)
	}

	// Set short busy_timeout so PRAGMA wal_checkpoint(TRUNCATE) reports busy=1 quickly.
	if _, err := s.writeDB.ExecContext(ctx, `PRAGMA busy_timeout = 50;`); err != nil {
		t.Fatal(err)
	}

	// Open a separate SQLite reader holding an active read transaction so
	// wal_checkpoint(TRUNCATE) returns busy == 1.
	pinDB, err := sql.Open("sqlite", buildDSN(s.DBPath(), true, false))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = pinDB.Close() }()
	pinTx, err := pinDB.BeginTx(ctx, &sql.TxOptions{ReadOnly: true})
	if err != nil {
		t.Fatal(err)
	}
	var cnt int
	if err := pinTx.QueryRowContext(ctx, `SELECT COUNT(*) FROM proofs`).Scan(&cnt); err != nil {
		_ = pinTx.Rollback()
		t.Fatal(err)
	}
	if cnt != 6 {
		_ = pinTx.Rollback()
		t.Fatalf("pin reader saw %d proofs, want 6", cnt)
	}

	// Write one more proof so -wal grows while pinned, then ask EnforceBudget
	// for an impossibly tight budget.
	clk.Advance(time.Minute)
	if err := s.PutProof(ctx, "p-new", makeBlob(99, 128*1024)); err != nil {
		_ = pinTx.Rollback()
		t.Fatal(err)
	}

	rep, err := s.EnforceBudget(ctx, 1, clk.Now())
	_ = pinTx.Rollback()
	if err != nil {
		t.Fatalf("EnforceBudget while WAL pinned: %v", err)
	}
	if rep.EvictedCount > 0 {
		t.Fatalf("EnforceBudget evicted %d live entries while WAL was pinned (want 0)", rep.EvictedCount)
	}
	st, err := s.Stats(ctx)
	if err != nil {
		t.Fatal(err)
	}
	if st.CachedProofs != 7 {
		t.Fatalf("CachedProofs = %d, want all 7 preserved while WAL was pinned", st.CachedProofs)
	}
}

// Issue #75 item 2: stale unregistered modules/<xx>/<key> orphans must be
// reaped before live entries are evicted, while fresh in-flight directories
// within orphanTempGrace are preserved.
func TestEnforceBudgetReapsStaleUnregisteredModuleOrphansBeforeLive(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(72_000_000)
	s, err := Open(t.TempDir(), WithNow(clk.Now), WithOrphanTempGrace(time.Hour), WithExactWalkInterval(0))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	liveAlloc := writeModuleBundle(t, s, "aa/live_mod", 1, 64*1024)
	if err := s.RegisterModule(ctx, "live_mod", "aa/live_mod", liveAlloc); err != nil {
		t.Fatal(err)
	}
	if _, err := s.walCheckpointTruncate(ctx); err != nil {
		t.Fatal(err)
	}
	baseBytes, err := s.liveDiskBytes()
	if err != nil {
		t.Fatal(err)
	}

	// Create a stale unregistered orphan under modules/aa/ and modules/ff/.
	staleOrphan := filepath.Join(s.ModulesDir(), "ff", "stale_orphan")
	if err := os.MkdirAll(staleOrphan, 0o700); err != nil {
		t.Fatal(err)
	}
	orphanFile := filepath.Join(staleOrphan, "module.olean")
	if err := os.WriteFile(orphanFile, makeBlob(77, 256*1024), 0o600); err != nil {
		t.Fatal(err)
	}
	oldTime := clk.Now().Add(-2 * time.Hour)
	_ = os.Chtimes(orphanFile, oldTime, oldTime)
	_ = os.Chtimes(staleOrphan, oldTime, oldTime)

	// Also create a fresh in-flight unregistered bundle in the same shard "ff".
	freshDir := filepath.Join(s.ModulesDir(), "ff", "fresh_inflight")
	if err := os.MkdirAll(freshDir, 0o700); err != nil {
		t.Fatal(err)
	}
	freshFile := filepath.Join(freshDir, "module.olean")
	if err := os.WriteFile(freshFile, makeBlob(88, 16*1024), 0o600); err != nil {
		t.Fatal(err)
	}
	freshTime := clk.Now().Add(-5 * time.Minute)
	_ = os.Chtimes(freshFile, freshTime, freshTime)
	_ = os.Chtimes(freshDir, freshTime, freshTime)

	// Budget comfortably holds live_mod + fresh_inflight, but not stale_orphan.
	freshAlloc, err := ComputeAllocBytes(freshDir)
	if err != nil {
		t.Fatal(err)
	}
	budget := baseBytes + freshAlloc + 32*1024
	rep, err := s.EnforceBudget(ctx, budget, clk.Now())
	if err != nil {
		t.Fatalf("EnforceBudget: %v", err)
	}
	if rep.DiskBytesAfter > budget {
		t.Fatalf("DiskBytesAfter = %d > budget %d", rep.DiskBytesAfter, budget)
	}
	if rep.EvictedModules != 0 {
		t.Fatalf("evicted %d live modules instead of reaping stale unregistered orphan", rep.EvictedModules)
	}
	if _, err := os.Stat(staleOrphan); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("stale unregistered orphan still exists: err=%v", err)
	}
	if _, err := os.Stat(freshFile); err != nil {
		t.Fatalf("fresh in-flight unregistered bundle was deleted: %v", err)
	}
	if ok, err := s.HasModule(ctx, "live_mod"); err != nil || !ok {
		t.Fatalf("live_mod lost: ok=%v err=%v", ok, err)
	}
}

// Issue #75 item 3: RegisterModule must reject missing bundle directories so
// concurrent eviction cannot leave a ghost row pointing to a missing dir.
func TestRegisterModuleRejectsMissingDirectory(t *testing.T) {
	ctx := context.Background()
	s, err := Open(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	if err := s.RegisterModule(ctx, "ghost", "aa/missing", 0); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("RegisterModule on missing dir err = %v, want os.ErrNotExist", err)
	}
	if ok, err := s.HasModule(ctx, "ghost"); err != nil || ok {
		t.Fatalf("ghost row inserted for missing dir: ok=%v err=%v", ok, err)
	}

	// Regular file instead of directory must also be rejected.
	fileTarget := filepath.Join(s.ModulesDir(), "aa", "not_a_dir")
	if err := os.MkdirAll(filepath.Dir(fileTarget), 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(fileTarget, []byte("x"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := s.RegisterModule(ctx, "notdir", "aa/not_a_dir", 1); !errors.Is(err, ErrInvalidPath) {
		t.Fatalf("RegisterModule on file err = %v, want ErrInvalidPath", err)
	}
}

// Issue #76 item 2: OpenReadOnly on a writable directory with cache.sqlite and
// non-empty cache.sqlite-wal (no cache.sqlite-shm) must read WAL frames without
// creating cache.sqlite-shm in cacheDir.
func TestOpenReadOnlyWALWithoutSHMCreatesNoFiles(t *testing.T) {
	ctx := context.Background()
	srcDir := t.TempDir()
	s, err := Open(srcDir)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := s.writeDB.ExecContext(ctx, `PRAGMA wal_autocheckpoint = 0;`); err != nil {
		t.Fatal(err)
	}
	if err := s.PutProof(ctx, "base", []byte("base-payload")); err != nil {
		t.Fatal(err)
	}
	if _, err := s.walCheckpointTruncate(ctx); err != nil {
		t.Fatal(err)
	}
	if err := s.PutProof(ctx, "wal-only", []byte("wal-payload")); err != nil {
		t.Fatal(err)
	}

	dbBytes, err := os.ReadFile(s.DBPath())
	if err != nil {
		t.Fatal(err)
	}
	walBytes, err := os.ReadFile(s.DBPath() + "-wal")
	if err != nil {
		t.Fatal(err)
	}
	if len(walBytes) == 0 {
		t.Fatal("setup: expected non-empty -wal")
	}
	if err := s.Close(); err != nil {
		t.Fatal(err)
	}

	// Materialize a writable cache dir containing only cache.sqlite + cache.sqlite-wal (no -shm).
	walOnlyDir := t.TempDir()
	if err := os.WriteFile(filepath.Join(walOnlyDir, DBFileName), dbBytes, 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(walOnlyDir, DBFileName+"-wal"), walBytes, 0o600); err != nil {
		t.Fatal(err)
	}

	st, err := StatsOffline(ctx, walOnlyDir)
	if err != nil {
		t.Fatalf("StatsOffline on WAL-only dir: %v", err)
	}
	if st.CachedProofs != 2 {
		t.Fatalf("StatsOffline CachedProofs = %d, want 2 (including uncheckpointed WAL)", st.CachedProofs)
	}
	if _, err := os.Lstat(filepath.Join(walOnlyDir, DBFileName+"-shm")); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("StatsOffline created -shm in cacheDir: err=%v", err)
	}
}

// Issue #76 item 1: OpenReadOnly on a quiet database must not observe a torn
// cross-table snapshot or SQLITE_CORRUPT when a concurrent writer begins
// mutating and checkpointing the database.
func TestOpenReadOnlyNoTornSnapshotAgainstConcurrentWriter(t *testing.T) {
	ctx := context.Background()
	dir := t.TempDir()

	// Create quiet DB with state (modules=0, proofs=0).
	initStore, err := Open(dir)
	if err != nil {
		t.Fatal(err)
	}
	modDir := filepath.Join(initStore.ModulesDir(), "aa", "m1")
	if err := os.MkdirAll(modDir, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(modDir, "module.olean"), makeBlob(1, 4096), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := initStore.Close(); err != nil {
		t.Fatal(err)
	}
	_ = os.Remove(filepath.Join(dir, DBFileName+"-wal"))
	_ = os.Remove(filepath.Join(dir, DBFileName+"-shm"))

	// Open a read-only handle on the quiet DB, then concurrently toggle atomic
	// (modules=1, proofs=1) <-> (modules=0, proofs=0) with checkpoints and
	// verify every snapshot observed via OpenReadOnly/StatsOffline is consistent.
	var stop atomic.Bool
	var wg sync.WaitGroup
	writerErrCh := make(chan error, 1)

	// Also specifically test holding a quiet OpenReadOnly handle while a writer
	// opens, commits (1,1), checkpoints, and closes.
	roQuiet, err := OpenReadOnly(ctx, dir)
	if err != nil {
		t.Fatalf("OpenReadOnly(quiet): %v", err)
	}
	defer func() { _ = roQuiet.Close() }()

	// Warm only the modules B-tree page in roQuiet's cache before the concurrent
	// writer updates both tables and checkpoints. Under lockless immutable=1,
	// SQLite retains the stale modules page while loading the newly written
	// proofs page, exposing a torn (modules=0, proofs=1) snapshot.
	if has, err := roQuiet.HasModule(ctx, "m1"); err != nil || has {
		t.Fatalf("initial HasModule = (%v, %v), want (false, nil)", has, err)
	}

	w, err := Open(dir)
	if err != nil {
		t.Fatal(err)
	}
	tx, err := w.writeDB.BeginTx(ctx, nil)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := tx.ExecContext(ctx, `INSERT INTO modules (key, rel_dir, alloc_bytes, last_used_unix, created_unix) VALUES ('m1', 'aa/m1', 4096, 100, 100)`); err != nil {
		t.Fatal(err)
	}
	if _, err := tx.ExecContext(ctx, `INSERT INTO proofs (key, payload, size_bytes, last_used_unix, created_unix) VALUES ('p1', ?, 65536, 100, 100)`, makeBlob(5, 65536)); err != nil {
		t.Fatal(err)
	}
	if err := tx.Commit(); err != nil {
		t.Fatal(err)
	}
	if _, err := w.walCheckpointTruncate(ctx); err != nil {
		t.Fatal(err)
	}
	if err := w.Close(); err != nil {
		t.Fatal(err)
	}

	stQuiet, err := roQuiet.Stats(ctx)
	if err != nil {
		t.Fatalf("roQuiet.Stats after concurrent write+checkpoint: %v", err)
	}
	if stQuiet.CachedModules != stQuiet.CachedProofs {
		t.Fatalf("torn cross-table snapshot on quiet OpenReadOnly: modules=%d proofs=%d", stQuiet.CachedModules, stQuiet.CachedProofs)
	}

	// Stress concurrent open/toggle/checkpoint/close against StatsOffline.
	wg.Add(1)
	go func() {
		defer wg.Done()
		state := 1
		for !stop.Load() {
			ws, oerr := Open(dir)
			if oerr != nil {
				writerErrCh <- oerr
				return
			}
			for j := 0; j < 5; j++ {
				wtx, berr := ws.writeDB.BeginTx(ctx, nil)
				if berr != nil {
					_ = ws.Close()
					writerErrCh <- berr
					return
				}
				if state == 1 {
					_, _ = wtx.ExecContext(ctx, `DELETE FROM modules; DELETE FROM proofs;`)
					state = 0
				} else {
					_, _ = wtx.ExecContext(ctx, `INSERT INTO modules (key, rel_dir, alloc_bytes, last_used_unix, created_unix) VALUES ('m1', 'aa/m1', 4096, 100, 100)`)
					_, _ = wtx.ExecContext(ctx, `INSERT INTO proofs (key, payload, size_bytes, last_used_unix, created_unix) VALUES ('p1', ?, 16384, 100, 100)`, makeBlob(7, 16384))
					state = 1
				}
				if cerr := wtx.Commit(); cerr != nil {
					_ = ws.Close()
					writerErrCh <- cerr
					return
				}
				_, _ = ws.walCheckpointTruncate(ctx)
			}
			_ = ws.Close()
		}
	}()

	for i := 0; i < 60; i++ {
		st, serr := StatsOffline(ctx, dir)
		if serr != nil {
			stop.Store(true)
			wg.Wait()
			t.Fatalf("StatsOffline iter %d error: %v", i, serr)
		}
		if st.CachedModules != st.CachedProofs {
			stop.Store(true)
			wg.Wait()
			t.Fatalf("StatsOffline iter %d torn snapshot: modules=%d proofs=%d", i, st.CachedModules, st.CachedProofs)
		}
	}
	stop.Store(true)
	wg.Wait()
	select {
	case werr := <-writerErrCh:
		t.Fatalf("writer error: %v", werr)
	default:
	}
}

// Issue #75 item 4: EnforceBudgetWithOptions with SkipModules preserves all
// registered and unregistered module directories while still evicting proofs
// and file_stamps and reclaiming SQLite space.
func TestEnforceBudgetSkipModulesPreservesModulesAndEvictsProofsAndStamps(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(73_000_000)
	s, err := Open(t.TempDir(), WithNow(clk.Now), WithTouchInterval(0), WithOrphanTempGrace(0), WithExactWalkInterval(0))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	// Verify oldestProofCandidatesQuery uses idx_proofs_lru directly.
	rows, err := s.readDB.Query("EXPLAIN QUERY PLAN "+oldestProofCandidatesQuery, evictTxBatchLimit)
	if err != nil {
		t.Fatalf("EXPLAIN QUERY PLAN: %v", err)
	}
	var planLines []string
	for rows.Next() {
		var id, parent, notused int
		var detail string
		if err := rows.Scan(&id, &parent, &notused, &detail); err != nil {
			_ = rows.Close()
			t.Fatal(err)
		}
		planLines = append(planLines, detail)
	}
	_ = rows.Close()
	if joined := strings.Join(planLines, "\n"); !strings.Contains(joined, "USING INDEX idx_proofs_lru") {
		t.Fatalf("oldestProofCandidatesQuery plan missing idx_proofs_lru:\n%s", joined)
	}

	// Seed an old module (oldest timestamp), an unregistered module orphan,
	// newer proofs, and newer file_stamps.
	modAlloc := writeModuleBundle(t, s, "aa/mod_old", 1, 128*1024)
	if err := s.RegisterModule(ctx, "mod_old", "aa/mod_old", modAlloc); err != nil {
		t.Fatal(err)
	}
	unregOrphan := filepath.Join(s.ModulesDir(), "bb", "unreg_orphan")
	if err := os.MkdirAll(unregOrphan, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(unregOrphan, "module.olean"), makeBlob(2, 64*1024), 0o600); err != nil {
		t.Fatal(err)
	}

	clk.Advance(time.Hour)
	for i := 0; i < 4; i++ {
		clk.Advance(time.Minute)
		if err := s.PutProof(ctx, fmt.Sprintf("p%d", i), makeBlob(uint64(10+i), 64*1024)); err != nil {
			t.Fatal(err)
		}
	}
	clk.Advance(time.Minute)
	pad := `["` + strings.Repeat("X", 400) + `"]`
	stamps := make([]FileStamp, 200)
	for i := range stamps {
		stamps[i] = FileStamp{
			Path:        fmt.Sprintf("/proj/Skip%04d.lean", i),
			SizeBytes:   64,
			MtimeNS:     int64(i + 1),
			Ino:         uint64(i + 1),
			SHA256:      make([]byte, 32),
			ImportsJSON: pad,
		}
	}
	if err := s.UpsertFileStamps(ctx, stamps); err != nil {
		t.Fatal(err)
	}
	if _, err := s.walCheckpointTruncate(ctx); err != nil {
		t.Fatal(err)
	}

	// Enforce an impossibly tight budget with SkipModules: true.
	rep, err := s.EnforceBudgetWithOptions(ctx, 1, clk.Now(), BudgetOptions{SkipModules: true})
	if err != nil {
		t.Fatalf("EnforceBudgetWithOptions(SkipModules): %v", err)
	}
	if rep.EvictedModules != 0 {
		t.Fatalf("EvictedModules = %d, want 0 under SkipModules", rep.EvictedModules)
	}
	if rep.EvictedProofs != 4 {
		t.Fatalf("EvictedProofs = %d, want 4", rep.EvictedProofs)
	}
	if ok, err := s.HasModule(ctx, "mod_old"); err != nil || !ok {
		t.Fatalf("mod_old lost under SkipModules: ok=%v err=%v", ok, err)
	}
	if _, err := os.Stat(filepath.Join(s.ModulesDir(), "aa", "mod_old", "module.olean")); err != nil {
		t.Fatalf("mod_old bundle missing under SkipModules: %v", err)
	}
	if _, err := os.Stat(filepath.Join(unregOrphan, "module.olean")); err != nil {
		t.Fatalf("unregistered module dir removed under SkipModules: %v", err)
	}
	st, err := s.Stats(ctx)
	if err != nil {
		t.Fatal(err)
	}
	if st.CachedProofs != 0 || st.CachedFileStamps != 0 || st.CachedModules != 1 {
		t.Fatalf("unexpected stats after SkipModules eviction: %+v", st)
	}
}

// Issue #76: OpenReadOnly reads uncheckpointed WAL on 0555 read-only dirs
// without creating sidecars or copying the DB, and unregisters its VFS on Close.
func TestOpenReadOnlyVFSOnReadOnlyWALDir(t *testing.T) {
	ctx := context.Background()
	srcDir := t.TempDir()
	s, err := Open(srcDir)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := s.writeDB.ExecContext(ctx, `PRAGMA wal_autocheckpoint = 0;`); err != nil {
		t.Fatal(err)
	}
	if err := s.PutProof(ctx, "p1", []byte("one")); err != nil {
		t.Fatal(err)
	}
	if _, err := s.walCheckpointTruncate(ctx); err != nil {
		t.Fatal(err)
	}
	if err := s.PutProof(ctx, "p2", []byte("two")); err != nil {
		t.Fatal(err)
	}
	dbBytes, err := os.ReadFile(s.DBPath())
	if err != nil {
		t.Fatal(err)
	}
	walBytes, err := os.ReadFile(s.DBPath() + "-wal")
	if err != nil {
		t.Fatal(err)
	}
	if err := s.Close(); err != nil {
		t.Fatal(err)
	}

	roDir := filepath.Join(t.TempDir(), "ro-wal")
	if err := os.MkdirAll(roDir, 0o700); err != nil {
		t.Fatal(err)
	}
	dbFile := filepath.Join(roDir, DBFileName)
	walFile := dbFile + "-wal"
	if err := os.WriteFile(dbFile, dbBytes, 0o444); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(walFile, walBytes, 0o444); err != nil {
		t.Fatal(err)
	}
	if os.Geteuid() != 0 {
		t.Cleanup(func() {
			_ = os.Chmod(roDir, 0o700)
			_ = os.Chmod(dbFile, 0o600)
			_ = os.Chmod(walFile, 0o600)
		})
		if err := os.Chmod(roDir, 0o555); err != nil {
			t.Fatal(err)
		}
	}

	ro, err := OpenReadOnly(ctx, roDir)
	if err != nil {
		t.Fatalf("OpenReadOnly on 0555 WAL-only dir: %v", err)
	}
	st, err := ro.Stats(ctx)
	if err != nil {
		_ = ro.Close()
		t.Fatalf("Stats: %v", err)
	}
	if st.CachedProofs != 2 {
		_ = ro.Close()
		t.Fatalf("CachedProofs = %d, want 2", st.CachedProofs)
	}
	if err := ro.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}
	if _, err := os.Lstat(dbFile + "-shm"); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("unexpected -shm created in 0555 WAL-only dir: err=%v", err)
	}
}

// Issue #76: read-only inspection and dry-run helpers on an idle writable cache
// directory must not create or remove any files (not even transiently), so
// cacheDir and cache.sqlite mtimes remain unchanged and concurrent readers run
// without blocking each other.
func TestOfflineReadOnlyZeroTransientWritesAndConcurrentReaders(t *testing.T) {
	ctx := context.Background()
	dir := t.TempDir()

	s, err := Open(dir)
	if err != nil {
		t.Fatal(err)
	}
	if err := s.PutProof(ctx, "p1", makeBlob(3, 4096)); err != nil {
		t.Fatal(err)
	}
	alloc := writeModuleBundle(t, s, "ab/mod1", 5, 2048)
	if err := s.RegisterModule(ctx, "mod1", "ab/mod1", alloc); err != nil {
		t.Fatal(err)
	}
	if err := s.UpsertFileStamps(ctx, []FileStamp{{
		Path:        "Foo.olean",
		SizeBytes:   512,
		MtimeNS:     123,
		Ino:         45,
		SHA256:      []byte{1, 2, 3},
		ImportsJSON: `["Init"]`,
	}}); err != nil {
		t.Fatal(err)
	}
	if err := s.Close(); err != nil {
		t.Fatal(err)
	}
	dbPath := filepath.Join(dir, DBFileName)
	_ = os.Remove(dbPath + "-wal")
	_ = os.Remove(dbPath + "-shm")

	past := time.Now().Add(-5 * time.Second).Truncate(time.Second)
	if err := os.Chtimes(dbPath, past, past); err != nil {
		t.Fatal(err)
	}
	if err := os.Chtimes(dir, past, past); err != nil {
		t.Fatal(err)
	}
	dirBefore, err := os.Stat(dir)
	if err != nil {
		t.Fatal(err)
	}
	dbBefore, err := os.Stat(dbPath)
	if err != nil {
		t.Fatal(err)
	}

	assertUntouched := func(step string) {
		t.Helper()
		dirAfter, err := os.Stat(dir)
		if err != nil {
			t.Fatalf("%s: stat dir: %v", step, err)
		}
		if !dirAfter.ModTime().Equal(dirBefore.ModTime()) {
			t.Fatalf("%s: cacheDir mtime changed from %v to %v (transient file write)", step, dirBefore.ModTime(), dirAfter.ModTime())
		}
		dbAfter, err := os.Stat(dbPath)
		if err != nil {
			t.Fatalf("%s: stat db: %v", step, err)
		}
		if !dbAfter.ModTime().Equal(dbBefore.ModTime()) {
			t.Fatalf("%s: cache.sqlite mtime changed from %v to %v", step, dbBefore.ModTime(), dbAfter.ModTime())
		}
		for _, sidecar := range []string{dbPath + "-wal", dbPath + "-shm"} {
			if _, serr := os.Lstat(sidecar); !errors.Is(serr, os.ErrNotExist) {
				t.Fatalf("%s: unexpected sidecar %s: %v", step, sidecar, serr)
			}
		}
	}

	st, err := StatsOffline(ctx, dir)
	if err != nil || st.CachedProofs != 1 || st.CachedModules != 1 || st.CachedFileStamps != 1 {
		t.Fatalf("StatsOffline = (%+v, %v)", st, err)
	}
	if !strings.EqualFold(st.JournalMode, "wal") {
		t.Fatalf("StatsOffline JournalMode = %q, want wal", st.JournalMode)
	}
	assertUntouched("StatsOffline")

	sst, err := StatusStatsOffline(ctx, dir)
	if err != nil || sst.CachedProofs != 1 || sst.CachedModules != 1 {
		t.Fatalf("StatusStatsOffline = (%+v, %v)", sst, err)
	}
	assertUntouched("StatusStatsOffline")

	dry, err := DryRunCleanOffline(ctx, dir, CleanOptions{RemoveProofs: true, RemoveModules: true})
	if err != nil || dry.ProofsRemoved != 1 || dry.ModulesRemoved != 1 {
		t.Fatalf("DryRunCleanOffline = (%+v, %v)", dry, err)
	}
	assertUntouched("DryRunCleanOffline")

	ro, err := OpenReadOnly(ctx, dir)
	if err != nil {
		t.Fatalf("OpenReadOnly: %v", err)
	}
	if _, hit, err := ro.GetProof(ctx, "p1"); err != nil || !hit {
		_ = ro.Close()
		t.Fatalf("ro.GetProof = (%v, %v)", hit, err)
	}
	if ok, err := ro.HasModule(ctx, "mod1"); err != nil || !ok {
		_ = ro.Close()
		t.Fatalf("ro.HasModule = (%v, %v)", ok, err)
	}
	if _, ok, err := ro.GetModule(ctx, "mod1"); err != nil || !ok {
		_ = ro.Close()
		t.Fatalf("ro.GetModule = (%v, %v)", ok, err)
	}
	if stamps, err := ro.LoadFileStamps(ctx, []string{"Foo.olean"}); err != nil || len(stamps) != 1 {
		_ = ro.Close()
		t.Fatalf("ro.LoadFileStamps = (%d, %v)", len(stamps), err)
	}
	if err := ro.Close(); err != nil {
		t.Fatalf("ro.Close: %v", err)
	}
	assertUntouched("OpenReadOnly lifecycle")

	// Concurrent offline readers on an idle cache must all succeed with zero writes.
	var wg sync.WaitGroup
	errCh := make(chan error, 8)
	for i := 0; i < 8; i++ {
		wg.Add(1)
		go func(idx int) {
			defer wg.Done()
			for j := 0; j < 5; j++ {
				if (idx+j)%2 == 0 {
					got, serr := StatsOffline(ctx, dir)
					if serr != nil || got.CachedProofs != 1 || got.CachedModules != 1 {
						errCh <- fmt.Errorf("StatsOffline(%d,%d) = (%+v, %v)", idx, j, got, serr)
						return
					}
				} else {
					rep, cerr := DryRunCleanOffline(ctx, dir, CleanOptions{RemoveProofs: true})
					if cerr != nil || rep.ProofsRemoved != 1 {
						errCh <- fmt.Errorf("DryRunCleanOffline(%d,%d) = (%+v, %v)", idx, j, rep, cerr)
						return
					}
				}
			}
		}(i)
	}
	wg.Wait()
	close(errCh)
	for rerr := range errCh {
		t.Fatal(rerr)
	}
	assertUntouched("concurrent offline readers")
}

// Regression test: when both -wal and -shm exist in a read-only cache
// directory where -shm cannot be mapped read-write, OpenReadOnly and
// StatsOffline fall back to the read-only VFS without waiting or mutating.
func TestOpenReadOnlyInaccessibleSHMFallsBackToVFS(t *testing.T) {
	if os.Geteuid() == 0 {
		t.Skip("root bypasses 0444/0555 permission restrictions")
	}
	ctx := context.Background()
	srcDir := t.TempDir()
	s, err := Open(srcDir)
	if err != nil {
		t.Fatal(err)
	}
	if err := s.PutProof(ctx, "p1", makeBlob(1, 2048)); err != nil {
		t.Fatal(err)
	}
	if err := s.PutProof(ctx, "p2", makeBlob(2, 2048)); err != nil {
		t.Fatal(err)
	}
	srcDB := filepath.Join(srcDir, DBFileName)
	dbBytes, err := os.ReadFile(srcDB)
	if err != nil {
		t.Fatal(err)
	}
	walBytes, err := os.ReadFile(srcDB + "-wal")
	if err != nil {
		t.Fatal(err)
	}
	shmBytes, err := os.ReadFile(srcDB + "-shm")
	if err != nil {
		t.Fatal(err)
	}
	if err := s.Close(); err != nil {
		t.Fatal(err)
	}

	roDir := filepath.Join(t.TempDir(), "ro-wal-shm")
	if err := os.MkdirAll(roDir, 0o700); err != nil {
		t.Fatal(err)
	}
	dbFile := filepath.Join(roDir, DBFileName)
	walFile := dbFile + "-wal"
	shmFile := dbFile + "-shm"
	if err := os.WriteFile(dbFile, dbBytes, 0o444); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(walFile, walBytes, 0o444); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(shmFile, shmBytes, 0o444); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() {
		_ = os.Chmod(roDir, 0o700)
		_ = os.Chmod(dbFile, 0o600)
		_ = os.Chmod(walFile, 0o600)
		_ = os.Chmod(shmFile, 0o600)
	})
	if err := os.Chmod(roDir, 0o555); err != nil {
		t.Fatal(err)
	}

	start := time.Now()
	st, err := StatsOffline(ctx, roDir)
	if err != nil {
		t.Fatalf("StatsOffline on 0555 dir with 0444 -wal/-shm: %v", err)
	}
	if st.CachedProofs != 2 {
		t.Fatalf("CachedProofs = %d, want 2", st.CachedProofs)
	}
	if elapsed := time.Since(start); elapsed > 2*time.Second {
		t.Fatalf("StatsOffline took %v, expected immediate VFS fallback", elapsed)
	}
}
