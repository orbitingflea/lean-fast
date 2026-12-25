package store

import (
	"context"
	"database/sql"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"time"
)

// EvictionReport describes the outcome of an EnforceBudget pass.
type EvictionReport struct {
	DiskBytesBefore      int64
	DiskBytesAfter       int64
	DeadWorktreesRemoved int
	DeadWorktreeFiles    int
	DeadWorktreeBytes    int64
	EvictedCount         int
	EvictedProofs        int
	EvictedModules       int
	EvictedUnder24h      int
	VacuumPagesReclaimed int
}

// CleanOptions selects which cache artifacts Clean should target.
type CleanOptions struct {
	RemoveProofs        bool
	RemoveModules       bool
	RemoveDeadWorktrees bool
	Compact             bool
	DryRun              bool
}

// CleanReport summarizes what Clean reclaimed (or would reclaim when DryRun is true).
type CleanReport struct {
	DiskBytesBefore int64
	DiskBytesAfter  int64
	ReclaimedBytes  int64
	FilesRemoved    int
	ProofsRemoved   int
	ModulesRemoved  int
	DeadWorktrees   int
	Compacted       bool
}

type lruCandidate struct {
	kind         string
	key          string
	relDir       string
	byteSize     int64
	lastUsedUnix int64
	createdUnix  int64
}

const (
	evictionTxBatchLimit     = 256
	fileStampEvictBatchLimit = 512
)

// EnforceBudget enforces an upper disk budget on live cache bytes (cache.sqlite,
// -wal, -shm, and <cacheDir>/modules/, deduplicated by inode). Live worktree
// scratch overlays under <cacheDir>/worktrees/ sit outside the LRU budget; dead
// worktrees and stale orphaned temp entries (age >= orphanTempGrace relative to
// now) are swept first.
//
// When maxDiskBytes <= 0 the cache is unlimited and EnforceBudget returns a
// no-op report without evicting entries or running an idle timer. Otherwise it
// reclaims existing SQLite freelist/WAL slack before evicting the globally
// oldest last_used_unix entries across BOTH modules and proofs (tie-breaking by
// created_unix, key, kind) until live allocated disk bytes fall to <= maxDiskBytes
// (or no entries remain). Freed SQLite pages are reclaimed in bounded
// PRAGMA incremental_vacuum(N) batches plus PRAGMA wal_checkpoint(TRUNCATE).
func (s *Store) EnforceBudget(ctx context.Context, maxDiskBytes int64, now time.Time) (EvictionReport, error) {
	if err := ctx.Err(); err != nil {
		return EvictionReport{}, err
	}
	if err := s.lockWrite(); err != nil {
		return EvictionReport{}, err
	}
	defer s.opMu.Unlock()

	if maxDiskBytes <= 0 {
		return EvictionReport{}, nil
	}
	if now.IsZero() {
		now = s.now()
	}
	nowUnix := now.Unix()

	var report EvictionReport
	dbBytes, modBytes, err := s.liveDiskBytesSplit()
	if err != nil {
		return report, err
	}
	report.DiskBytesBefore = dbBytes + modBytes
	curBytes := report.DiskBytesBefore

	wtFiles, wtBytes, deadRows, err := s.sweepDeadWorktreesLocked(ctx, now, false)
	if err != nil {
		return report, err
	}
	report.DeadWorktreesRemoved = deadRows
	report.DeadWorktreeFiles = wtFiles
	report.DeadWorktreeBytes = wtBytes

	if wtFiles > 0 {
		dbBytes, modBytes, err = s.liveDiskBytesSplit()
		if err != nil {
			return report, err
		}
		curBytes = dbBytes + modBytes
	} else if deadRows > 0 {
		dbBytes, err = s.dbDiskBytes()
		if err != nil {
			return report, err
		}
		curBytes = dbBytes + modBytes
	}

	if curBytes <= maxDiskBytes {
		report.DiskBytesAfter = curBytes
		return report, nil
	}

	// Reclaim any pre-existing freelist/WAL slack before evicting live entries.
	// This only touches SQLite files, so modulesDir does not need re-walking.
	reclaimed, rerr := s.reclaimFreelistAndWAL(ctx)
	if rerr != nil {
		return report, rerr
	}
	report.VacuumPagesReclaimed += reclaimed
	dbBytes, err = s.dbDiskBytes()
	if err != nil {
		return report, err
	}
	curBytes = dbBytes + modBytes
	if curBytes <= maxDiskBytes {
		report.DiskBytesAfter = curBytes
		return report, nil
	}

	var pageSize int64
	if err := s.writeDB.QueryRowContext(ctx, `PRAGMA page_size;`).Scan(&pageSize); err != nil {
		return report, err
	}
	if pageSize <= 0 {
		pageSize = 4096
	}

	var (
		pendingDeletes int
		modulesDirty   bool
		dbDirty        bool
		loopErr        error
	)

	flushAndMeasure := func() error {
		reclaimed, rerr := s.reclaimFreelistAndWAL(ctx)
		if rerr != nil {
			return rerr
		}
		report.VacuumPagesReclaimed += reclaimed
		pendingDeletes = 0
		if modulesDirty {
			dbBytes, modBytes, rerr = s.liveDiskBytesSplit()
			if rerr != nil {
				return rerr
			}
			modulesDirty = false
		} else {
			dbBytes, rerr = s.dbDiskBytes()
			if rerr != nil {
				return rerr
			}
		}
		dbDirty = false
		curBytes = dbBytes + modBytes
		return nil
	}

	for curBytes > maxDiskBytes {
		estimatedBytes := curBytes
		var modulesFreedInPass int64
		exhausted := false

		for estimatedBytes > maxDiskBytes {
			if cerr := ctx.Err(); cerr != nil {
				loopErr = cerr
				break
			}

			needBytes := estimatedBytes - maxDiskBytes
			batch, ok, serr := s.evictCandidateBatchTx(ctx, nowUnix, needBytes, evictionTxBatchLimit)
			if serr != nil {
				loopErr = serr
				break
			}
			if !ok {
				exhausted = true
				break
			}

			report.EvictedCount += batch.evictedCount
			report.EvictedModules += batch.evictedModules
			report.EvictedProofs += batch.evictedProofs
			report.EvictedUnder24h += batch.evictedUnder24h
			pendingDeletes += batch.evictedCount
			dbDirty = true
			estimatedBytes -= batch.estimatedFreedBytes

			if len(batch.staged) > 0 {
				modulesDirty = true
				modulesFreedInPass += batch.modulesFreedBytes
				for _, st := range batch.staged {
					if rerr := os.RemoveAll(st.trash); rerr != nil {
						loopErr = rerr
						break
					}
					pruneEmptyParents(filepath.Dir(st.orig), s.modulesDir)
				}
				if loopErr != nil {
					break
				}
			}

			if estimatedBytes <= maxDiskBytes ||
				curBytes-modulesFreedInPass-s.freelistBytes(ctx, pageSize) <= maxDiskBytes {
				break
			}
		}
		if loopErr != nil {
			break
		}
		if pendingDeletes > 0 {
			if ferr := flushAndMeasure(); ferr != nil {
				loopErr = ferr
				break
			}
		}
		if exhausted {
			break
		}
	}

	if loopErr == nil && curBytes > maxDiskBytes {
		stampTarget := maxDiskBytes / 2
		for curBytes > stampTarget {
			if cerr := ctx.Err(); cerr != nil {
				loopErr = cerr
				break
			}
			deleted, derr := s.evictFileStampsBatch(ctx, fileStampEvictBatchLimit)
			if derr != nil {
				loopErr = derr
				break
			}
			if deleted == 0 {
				break
			}
			pendingDeletes += deleted
			dbDirty = true
			if ferr := flushAndMeasure(); ferr != nil {
				loopErr = ferr
				break
			}
		}
	}

	// Reclaim any trailing deletions (e.g. after mid-eviction context cancel)
	// and truncate WAL before final measurement.
	if pendingDeletes > 0 {
		reclaimCtx := ctx
		if reclaimCtx.Err() != nil {
			reclaimCtx = context.Background()
		}
		if reclaimed, rerr := s.reclaimFreelistAndWAL(reclaimCtx); rerr == nil {
			report.VacuumPagesReclaimed += reclaimed
		} else if loopErr == nil {
			loopErr = rerr
		}
		dbDirty = true
	}

	if modulesDirty {
		if after, aerr := s.liveDiskBytes(); aerr == nil {
			report.DiskBytesAfter = after
		} else if loopErr == nil {
			loopErr = aerr
		}
	} else if dbDirty {
		if dbAfter, aerr := s.dbDiskBytes(); aerr == nil {
			report.DiskBytesAfter = dbAfter + modBytes
		} else if loopErr == nil {
			loopErr = aerr
		}
	} else {
		report.DiskBytesAfter = curBytes
	}
	return report, loopErr
}

type evictedStep struct {
	kind       string
	target     string
	trashPath  string
	staged     bool
	freedBytes int64
	under24h   bool
}

type stagedModuleDelete struct {
	orig  string
	trash string
}

type evictedBatch struct {
	evictedCount        int
	evictedModules      int
	evictedProofs       int
	evictedUnder24h     int
	estimatedFreedBytes int64
	modulesFreedBytes   int64
	staged              []stagedModuleDelete
	lastKind            string
	lastTarget          string
	lastFreedBytes      int64
}

// evictOldestCandidateTx evicts the single globally oldest LRU candidate inside
// an IMMEDIATE transaction without deleting the staged directory on disk.
func (s *Store) evictOldestCandidateTx(ctx context.Context, nowUnix int64) (evictedStep, bool, error) {
	batch, ok, err := s.evictCandidateBatchTx(ctx, nowUnix, 1, 1)
	if err != nil || !ok {
		return evictedStep{}, ok, err
	}
	step := evictedStep{
		kind:       batch.lastKind,
		target:     batch.lastTarget,
		freedBytes: batch.lastFreedBytes,
		under24h:   batch.evictedUnder24h > 0,
	}
	if len(batch.staged) == 1 {
		step.staged = true
		step.trashPath = batch.staged[0].trash
	}
	return step, true, nil
}

// evictCandidateBatchTx selects up to maxBatch globally oldest LRU candidates
// across modules and proofs (stopping once estimatedFreedBytes >= needBytes),
// checks overlapping module refs, stages unshared module directories to
// tmp.del.*, deletes the rows, and updates eviction_counters inside a single
// IMMEDIATE transaction. On rollback, any staged renames are restored in
// reverse order.
func (s *Store) evictCandidateBatchTx(ctx context.Context, nowUnix, needBytes int64, maxBatch int) (evictedBatch, bool, error) {
	if maxBatch <= 0 {
		maxBatch = 1
	}
	tx, err := s.writeDB.BeginTx(ctx, nil)
	if err != nil {
		return evictedBatch{}, false, err
	}
	defer func() { _ = tx.Rollback() }()

	modCands, err := fetchOldestModulesTx(ctx, tx, maxBatch)
	if err != nil {
		return evictedBatch{}, false, err
	}
	proofCands, err := fetchOldestProofsTx(ctx, tx, maxBatch)
	if err != nil {
		return evictedBatch{}, false, err
	}
	if len(modCands) == 0 && len(proofCands) == 0 {
		return evictedBatch{}, false, nil
	}

	var (
		batch        evictedBatch
		delModStmt   *sql.Stmt
		delProofStmt *sql.Stmt
		ovStmts      overlapStmts
	)
	closeStmts := func() {
		ovStmts.close()
		if delModStmt != nil {
			_ = delModStmt.Close()
			delModStmt = nil
		}
		if delProofStmt != nil {
			_ = delProofStmt.Close()
			delProofStmt = nil
		}
	}
	defer closeStmts()

	restoreStaged := func() {
		for i := len(batch.staged) - 1; i >= 0; i-- {
			_ = os.Rename(batch.staged[i].trash, batch.staged[i].orig)
		}
	}
	failTx := func(err error) (evictedBatch, bool, error) {
		restoreStaged()
		if cerr := ctx.Err(); cerr != nil {
			return evictedBatch{}, false, cerr
		}
		return evictedBatch{}, false, err
	}

	mi, pi := 0, 0
	for batch.evictedCount < maxBatch && (mi < len(modCands) || pi < len(proofCands)) {
		if batch.evictedCount > 0 && batch.estimatedFreedBytes >= needBytes {
			break
		}
		if cerr := ctx.Err(); cerr != nil {
			return failTx(cerr)
		}

		var cand lruCandidate
		if pi >= len(proofCands) || (mi < len(modCands) && moduleBeforeProof(modCands[mi], proofCands[pi])) {
			cand = modCands[mi]
			mi++
		} else {
			cand = proofCands[pi]
			pi++
		}

		age := nowUnix - cand.lastUsedUnix
		if age < 0 {
			// Clamp future last_used_unix caused by clock skew to 0 (recent).
			age = 0
		}
		isUnder24h := age < under24hSeconds

		switch cand.kind {
		case "module":
			target, perr := s.resolveModulePath(cand.relDir)
			if perr != nil {
				return failTx(perr)
			}
			hasOther, cerr := hasOverlappingModuleRefWithStmts(ctx, tx, &ovStmts, cand.relDir, cand.key)
			if cerr != nil {
				return failTx(cerr)
			}
			var freed int64
			if !hasOther {
				// Use ComputeAllocBytes so modules hardlinked to external trees
				// (e.g. worktrees or donor checkouts) still drop estimatedBytes
				// and trigger an exact liveDiskBytes re-check without over-evicting.
				allocBytes, merr := ComputeAllocBytes(target)
				if merr != nil {
					return failTx(merr)
				}
				tp, ok, serr := s.stageModuleForDeletion(target)
				if serr != nil {
					return failTx(serr)
				}
				freed = allocBytes
				if ok {
					batch.staged = append(batch.staged, stagedModuleDelete{orig: target, trash: tp})
					batch.modulesFreedBytes += allocBytes
				}
			}
			if delModStmt == nil {
				delModStmt, err = tx.PrepareContext(ctx, `DELETE FROM modules WHERE key = ?`)
				if err != nil {
					return failTx(err)
				}
			}
			if _, derr := delModStmt.ExecContext(ctx, cand.key); derr != nil {
				return failTx(derr)
			}
			batch.evictedModules++
			batch.lastTarget = target
			batch.lastFreedBytes = freed
			delta := freed
			if delta <= 0 {
				delta = 1
			}
			batch.estimatedFreedBytes += delta
		case "proof":
			if delProofStmt == nil {
				delProofStmt, err = tx.PrepareContext(ctx, `DELETE FROM proofs WHERE key = ?`)
				if err != nil {
					return failTx(err)
				}
			}
			if _, derr := delProofStmt.ExecContext(ctx, cand.key); derr != nil {
				return failTx(derr)
			}
			batch.evictedProofs++
			batch.lastTarget = ""
			batch.lastFreedBytes = cand.byteSize
			delta := cand.byteSize
			if delta <= 0 {
				delta = 1
			}
			batch.estimatedFreedBytes += delta
		default:
			return failTx(fmt.Errorf("store: unexpected candidate kind %q", cand.kind))
		}

		batch.evictedCount++
		batch.lastKind = cand.kind
		if isUnder24h {
			batch.evictedUnder24h++
		}
	}

	closeStmts()

	if _, cerr := tx.ExecContext(ctx, `
		UPDATE eviction_counters
		SET evicted_total = evicted_total + ?,
		    evicted_under_24h = evicted_under_24h + ?
		WHERE id = 1
	`, batch.evictedCount, batch.evictedUnder24h); cerr != nil {
		return failTx(cerr)
	}
	if err := tx.Commit(); err != nil {
		return failTx(err)
	}
	return batch, true, nil
}

func fetchOldestModulesTx(ctx context.Context, tx *sql.Tx, limit int) ([]lruCandidate, error) {
	rows, err := tx.QueryContext(ctx, oldestModulesQuery, limit)
	if err != nil {
		return nil, err
	}
	defer func() { _ = rows.Close() }()

	var out []lruCandidate
	for rows.Next() {
		cand := lruCandidate{kind: "module"}
		if err := rows.Scan(&cand.key, &cand.relDir, &cand.byteSize, &cand.lastUsedUnix, &cand.createdUnix); err != nil {
			return nil, err
		}
		out = append(out, cand)
	}
	if err := rows.Err(); err != nil {
		return nil, err
	}
	return out, nil
}

func fetchOldestProofsTx(ctx context.Context, tx *sql.Tx, limit int) ([]lruCandidate, error) {
	rows, err := tx.QueryContext(ctx, oldestProofsQuery, limit)
	if err != nil {
		return nil, err
	}
	defer func() { _ = rows.Close() }()

	var out []lruCandidate
	for rows.Next() {
		cand := lruCandidate{kind: "proof"}
		if err := rows.Scan(&cand.key, &cand.byteSize, &cand.lastUsedUnix, &cand.createdUnix); err != nil {
			return nil, err
		}
		out = append(out, cand)
	}
	if err := rows.Err(); err != nil {
		return nil, err
	}
	return out, nil
}

// moduleBeforeProof matches oldestCandidateQuery's tie-break ordering
// (last_used_unix ASC, created_unix ASC, key ASC, kind ASC where 'module' < 'proof').
func moduleBeforeProof(m, p lruCandidate) bool {
	if m.lastUsedUnix != p.lastUsedUnix {
		return m.lastUsedUnix < p.lastUsedUnix
	}
	if m.createdUnix != p.createdUnix {
		return m.createdUnix < p.createdUnix
	}
	return m.key <= p.key
}

const (
	oldestModulesQuery = `
		SELECT key, rel_dir, alloc_bytes, last_used_unix, created_unix
		FROM modules
		ORDER BY last_used_unix ASC, created_unix ASC, key ASC
		LIMIT ?
	`
	oldestProofsQuery = `
		SELECT key, size_bytes, last_used_unix, created_unix
		FROM proofs
		ORDER BY last_used_unix ASC, created_unix ASC, key ASC
		LIMIT ?
	`
)

const oldestCandidateQuery = `
SELECT kind, key, rel_dir, byte_size, last_used_unix, created_unix FROM (
	SELECT * FROM (
		SELECT 'module' AS kind, key, rel_dir, alloc_bytes AS byte_size, last_used_unix, created_unix
		FROM modules
		ORDER BY last_used_unix ASC, created_unix ASC, key ASC
		LIMIT 1
	)
	UNION ALL
	SELECT * FROM (
		SELECT 'proof' AS kind, key, '' AS rel_dir, size_bytes AS byte_size, last_used_unix, created_unix
		FROM proofs
		ORDER BY last_used_unix ASC, created_unix ASC, key ASC
		LIMIT 1
	)
)
ORDER BY last_used_unix ASC, created_unix ASC, key ASC, kind ASC
LIMIT 1
`

func (s *Store) evictFileStampsBatch(ctx context.Context, limit int) (int, error) {
	res, err := s.writeDB.ExecContext(ctx, `
		DELETE FROM file_stamps
		WHERE path IN (
			SELECT path FROM file_stamps
			ORDER BY updated_unix ASC, path ASC
			LIMIT ?
		)
	`, limit)
	if err != nil {
		return 0, err
	}
	n, err := res.RowsAffected()
	if err != nil {
		return 0, err
	}
	return int(n), nil
}

// reclaimFreelistAndWAL runs bounded PRAGMA incremental_vacuum(N) batches until
// all reclaimable freelist pages are released, then checkpoints and truncates WAL.
func (s *Store) reclaimFreelistAndWAL(ctx context.Context) (int, error) {
	batch := s.incVacuumBatchPages
	if batch <= 0 {
		batch = defaultIncrementalVacuumPages
	}

	var totalReclaimed int
	stmt := fmt.Sprintf("PRAGMA incremental_vacuum(%d);", batch)

	var freelist int
	if err := s.writeDB.QueryRowContext(ctx, `PRAGMA freelist_count;`).Scan(&freelist); err != nil {
		return 0, err
	}
	for freelist > 0 {
		if err := ctx.Err(); err != nil {
			return totalReclaimed, err
		}
		if _, err := s.writeDB.ExecContext(ctx, stmt); err != nil {
			return totalReclaimed, err
		}
		var after int
		if err := s.writeDB.QueryRowContext(ctx, `PRAGMA freelist_count;`).Scan(&after); err != nil {
			return totalReclaimed, err
		}
		if after >= freelist {
			// Guard against pinned or non-shrinking free pages avoiding an infinite loop.
			break
		}
		totalReclaimed += freelist - after
		freelist = after
	}

	if err := s.walCheckpointTruncate(ctx); err != nil {
		return totalReclaimed, err
	}
	return totalReclaimed, nil
}

func (s *Store) freelistBytes(ctx context.Context, pageSize int64) int64 {
	var freelist int64
	if err := s.writeDB.QueryRowContext(ctx, `PRAGMA freelist_count;`).Scan(&freelist); err != nil || freelist <= 0 {
		return 0
	}
	return freelist * pageSize
}

func (s *Store) walCheckpointTruncate(ctx context.Context) error {
	var busy, logFrames, checkpointed int
	return s.writeDB.QueryRowContext(ctx, `PRAGMA wal_checkpoint(TRUNCATE);`).Scan(&busy, &logFrames, &checkpointed)
}

// Clean reclaims requested parts of the cache store and optionally compacts
// cache.sqlite via full VACUUM + wal_checkpoint(TRUNCATE).
// When opts.DryRun is true, zero disk or database mutations occur.
func (s *Store) Clean(ctx context.Context, opts CleanOptions) (CleanReport, error) {
	if err := ctx.Err(); err != nil {
		return CleanReport{}, err
	}
	if opts.DryRun {
		if err := s.rlock(); err != nil {
			return CleanReport{}, err
		}
		defer s.opMu.RUnlock()
		return s.dryRunCleanLocked(ctx, opts)
	}

	if err := s.lockWrite(); err != nil {
		return CleanReport{}, err
	}
	defer s.opMu.Unlock()

	var report CleanReport
	beforeAll, err := s.cleanFootprintBytes()
	if err != nil {
		return report, err
	}
	report.DiskBytesBefore = beforeAll

	if opts.RemoveDeadWorktrees {
		wtFiles, _, deadRows, serr := s.sweepDeadWorktreesLocked(ctx, s.now(), false)
		if serr != nil {
			return report, serr
		}
		report.FilesRemoved += wtFiles
		report.DeadWorktrees = deadRows
	}

	if opts.RemoveModules {
		if err := ctx.Err(); err != nil {
			return report, err
		}
		modRows, modFiles, serr := s.removeAllModulesLocked(ctx)
		report.ModulesRemoved = modRows
		if serr != nil {
			return report, serr
		}
		report.FilesRemoved += modFiles
	}

	if opts.RemoveProofs {
		if err := ctx.Err(); err != nil {
			return report, err
		}
		res, err := s.writeDB.ExecContext(ctx, `DELETE FROM proofs`)
		if err != nil {
			return report, err
		}
		if n, rerr := res.RowsAffected(); rerr == nil {
			report.ProofsRemoved = int(n)
		}
		if !opts.Compact {
			if _, err := s.reclaimFreelistAndWAL(ctx); err != nil {
				return report, err
			}
		}
	}

	if opts.Compact {
		if err := ctx.Err(); err != nil {
			return report, err
		}
		if _, err := s.writeDB.ExecContext(ctx, `VACUUM;`); err != nil {
			return report, err
		}
		if err := s.walCheckpointTruncate(ctx); err != nil {
			return report, err
		}
		_ = tightenFileMode0600(s.dbPath)
		_ = tightenFileMode0600(s.dbPath + "-wal")
		_ = tightenFileMode0600(s.dbPath + "-shm")
		report.Compacted = true
	} else if report.ModulesRemoved > 0 || report.DeadWorktrees > 0 {
		if _, err := s.reclaimFreelistAndWAL(ctx); err != nil {
			return report, err
		}
	}

	afterAll, err := s.cleanFootprintBytes()
	if err != nil {
		return report, err
	}
	report.DiskBytesAfter = afterAll
	if beforeAll > afterAll {
		report.ReclaimedBytes = beforeAll - afterAll
	}
	return report, nil
}

func (s *Store) dryRunCleanLocked(ctx context.Context, opts CleanOptions) (CleanReport, error) {
	var report CleanReport
	beforeAll, err := s.cleanFootprintBytes()
	if err != nil {
		return report, err
	}
	report.DiskBytesBefore = beforeAll
	report.DiskBytesAfter = beforeAll

	var removePaths []string
	if opts.RemoveDeadWorktrees {
		plan, err := s.planDeadWorktreeSweep(ctx, s.now())
		if err != nil {
			return report, err
		}
		report.DeadWorktrees = len(plan.deadKeys)
		removePaths = append(removePaths, plan.removePaths...)
	}

	if opts.RemoveModules {
		modCount, liveRoots, err := s.validateAllModuleTargets(ctx, s.readDB)
		if err != nil {
			return report, err
		}
		children, err := s.moduleChildrenToRemove(liveRoots)
		if err != nil {
			return report, err
		}
		report.ModulesRemoved = modCount
		removePaths = append(removePaths, children...)
	}

	if len(removePaths) > 0 {
		files, diskReclaimed, err := measureRemovableTrees(removePaths)
		if err != nil {
			return report, err
		}
		report.FilesRemoved = files
		report.ReclaimedBytes += diskReclaimed
	}

	if opts.RemoveProofs {
		var count int
		var proofBytes int64
		if err := s.readDB.QueryRowContext(ctx,
			`SELECT COUNT(*), COALESCE(SUM(size_bytes), 0) FROM proofs`,
		).Scan(&count, &proofBytes); err != nil {
			return report, err
		}
		report.ProofsRemoved = count
		report.ReclaimedBytes += proofBytes
	}

	if opts.Compact {
		var freelist, pageSize int64
		if err := s.readDB.QueryRowContext(ctx, `PRAGMA freelist_count;`).Scan(&freelist); err != nil {
			return report, err
		}
		if err := s.readDB.QueryRowContext(ctx, `PRAGMA page_size;`).Scan(&pageSize); err != nil {
			return report, err
		}
		if freelist > 0 && pageSize > 0 {
			report.ReclaimedBytes += freelist * pageSize
		}
	}
	return report, nil
}

// cleanFootprintBytes measures all cacheDir allocations including worktrees/
// and cache-root temp entries (wider than liveDiskBytes used for LRU budgeting)
// so CleanReport.ReclaimedBytes reflects dead-worktree and orphan reclamation.
func (s *Store) cleanFootprintBytes() (int64, error) {
	paths := []string{
		s.dbPath,
		s.dbPath + "-wal",
		s.dbPath + "-shm",
		s.modulesDir,
		s.worktreesDir,
	}
	seen := make(map[string]struct{})
	if err := collectOrphanTemps(s.cacheDir, nil, seen, time.Time{}, 0, &paths); err != nil {
		return 0, err
	}
	return ComputeAllocBytes(paths...)
}

type rowQuerier interface {
	QueryContext(ctx context.Context, query string, args ...any) (*sql.Rows, error)
}

func (s *Store) removeAllModulesLocked(ctx context.Context) (modRows int, modFiles int, err error) {
	tx, err := s.writeDB.BeginTx(ctx, nil)
	if err != nil {
		return 0, 0, err
	}
	defer func() { _ = tx.Rollback() }()

	modRows, liveRoots, err := s.validateAllModuleTargets(ctx, tx)
	if err != nil {
		return 0, 0, err
	}
	targets, err := s.moduleChildrenToRemove(liveRoots)
	if err != nil {
		return 0, 0, err
	}
	modFiles, _, err = measureRemovableTrees(targets)
	if err != nil {
		return 0, 0, err
	}

	type stagedRename struct {
		orig  string
		trash string
	}
	staged := make([]stagedRename, 0, len(targets))
	restoreAll := func() {
		for i := len(staged) - 1; i >= 0; i-- {
			_ = os.Rename(staged[i].trash, staged[i].orig)
		}
	}

	for _, p := range targets {
		trashPath, ok, serr := s.stageModuleForDeletion(p)
		if serr != nil {
			restoreAll()
			return 0, 0, serr
		}
		if ok {
			staged = append(staged, stagedRename{orig: p, trash: trashPath})
		}
	}

	if _, err := tx.ExecContext(ctx, `DELETE FROM modules`); err != nil {
		restoreAll()
		return 0, 0, err
	}
	if err := tx.Commit(); err != nil {
		restoreAll()
		return 0, 0, err
	}

	// Rows are already gone and trees are staged under modules/tmp.del.*;
	// any crash or RemoveAll error leaves only reapable temp entries.
	for _, st := range staged {
		if rerr := os.RemoveAll(st.trash); rerr != nil {
			return modRows, 0, rerr
		}
	}
	return modRows, modFiles, nil
}

func (s *Store) validateAllModuleTargets(ctx context.Context, q rowQuerier) (int, map[string]struct{}, error) {
	rows, err := q.QueryContext(ctx, `SELECT rel_dir FROM modules ORDER BY key ASC`)
	if err != nil {
		return 0, nil, err
	}
	defer func() { _ = rows.Close() }()

	var relDirs []string
	liveRoots := make(map[string]struct{})
	for rows.Next() {
		var rel string
		if err := rows.Scan(&rel); err != nil {
			return 0, nil, err
		}
		relDirs = append(relDirs, rel)
		liveRoots[firstSegment(rel)] = struct{}{}
	}
	if err := rows.Err(); err != nil {
		return 0, nil, err
	}

	for _, rel := range relDirs {
		if _, err := s.resolveModulePath(rel); err != nil {
			return 0, nil, err
		}
	}
	return len(relDirs), liveRoots, nil
}

// moduleChildrenToRemove returns direct children under modulesDir that belong
// to module cleanup, skipping unregistered tmp.*/run.* entries so active
// in-flight scratch directories remain governed by SweepDeadWorktrees and its
// orphanTempGrace window.
func (s *Store) moduleChildrenToRemove(liveRoots map[string]struct{}) ([]string, error) {
	entries, err := os.ReadDir(s.modulesDir)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return nil, nil
		}
		return nil, err
	}
	out := make([]string, 0, len(entries))
	for _, e := range entries {
		name := e.Name()
		if isOrphanTempName(name) {
			if _, registered := liveRoots[name]; !registered {
				continue
			}
		}
		p := filepath.Join(s.modulesDir, name)
		if err := ensureNoSymlinkUnder(s.modulesDir, p); err != nil {
			return nil, err
		}
		out = append(out, p)
	}
	return out, nil
}

// pruneEmptyParents removes empty shard directories up toward (never removing) root.
func pruneEmptyParents(dir, root string) {
	cleanRoot := filepath.Clean(root)
	cur := filepath.Clean(dir)
	sep := string(filepath.Separator)
	for cur != cleanRoot && strings.HasPrefix(cur, cleanRoot+sep) {
		if err := os.Remove(cur); err != nil {
			return
		}
		cur = filepath.Dir(cur)
	}
}
