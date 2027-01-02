package store

import (
	"context"
	"database/sql"
	"errors"
	"fmt"
	"io/fs"
	"math"
	"os"
	"path/filepath"
	"strings"
	"time"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/rattlepolicy"
)

// EvictionReport describes the outcome of an EnforceBudget pass.
// DiskBytesAfter is exact after a full disk walk and an estimate on the
// SQLite-metadata fast path.
type EvictionReport struct {
	DiskBytesAfter       int64
	DeadWorktreesRemoved int
	EvictedCount         int
	EvictedProofs        int
	EvictedModules       int
	EvictedUnder24h      int
	VacuumPagesReclaimed int
}

// BudgetOptions configures optional EnforceBudgetWithOptions behavior.
type BudgetOptions struct {
	SkipModules bool
	// PrepareModuleEviction, when non-nil and SkipModules is false, runs only
	// after live bytes remain over budget following dead-worktree and
	// freelist/WAL reclamation; returning false falls back to SkipModules.
	// Callbacks must not invoke methods on the same *Store instance.
	PrepareModuleEviction func(ctx context.Context) bool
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
	evictTxBatchLimit        = 256
	freelistCheckInterval    = 32
	fileStampEvictBatchLimit = 512

	phaseAfterExactMeasure   = 0
	phaseAfterInitialReclaim = 1
	phaseAfterUpgradeReclaim = 2
	phaseAfterOrphanSweep    = 3
)

// EnforceBudget enforces an upper disk budget on live cache bytes (cache.sqlite,
// -wal, -shm, and <cacheDir>/modules/, deduplicated by inode). Live worktree
// scratch overlays under <cacheDir>/worktrees/ sit outside the LRU budget; dead
// worktrees and stale orphaned temp entries (age >= orphanTempGrace relative to
// now, keeping entries owned by a live PID for up to max(24h, orphanTempGrace))
// are swept first.
//
// When maxDiskBytes <= 0 the cache is unlimited and EnforceBudget returns a
// no-op report without evicting entries or running an idle timer. Otherwise it
// reclaims existing SQLite freelist/WAL slack before evicting globally oldest
// entries across modules, proofs (ordered by last_used_unix, created_unix, key,
// kind), and file_stamps (ordered by updated_unix, path; evicted whenever a
// stamp is as old as or older than the oldest module or proof, or no modules or
// proofs remain) until live allocated disk bytes fall to <= maxDiskBytes (or no
// entries remain). EvictionReport and eviction_counters track evicted modules
// and proofs. Freed SQLite pages are reclaimed in bounded
// PRAGMA incremental_vacuum(N) batches plus PRAGMA wal_checkpoint(TRUNCATE).
func (s *Store) EnforceBudget(ctx context.Context, maxDiskBytes int64, now time.Time) (EvictionReport, error) {
	return s.EnforceBudgetWithOptions(ctx, maxDiskBytes, now, BudgetOptions{})
}

// EnforceBudgetWithOptions enforces maxDiskBytes using opts. When opts.SkipModules
// is true, module rows and module bundle directories are left untouched while
// proofs, file_stamps, dead worktrees, and SQLite freelist/WAL slack are still
// reclaimed. Eviction stops early without error when PRAGMA wal_checkpoint(TRUNCATE)
// reports a concurrent reader pinning the WAL.
func (s *Store) EnforceBudgetWithOptions(ctx context.Context, maxDiskBytes int64, now time.Time, opts BudgetOptions) (EvictionReport, error) {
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
	nowUnix := now.Unix()

	var report EvictionReport
	_, _, deadRows, err := s.sweepDeadWorktreesLocked(ctx, now, false)
	if err != nil {
		return report, err
	}
	report.DeadWorktreesRemoved = deadRows

	estBytes, fastOK, recordWalk, err := s.tryBudgetFastPath(ctx, maxDiskBytes, nowUnix)
	if err != nil {
		return report, err
	}
	if fastOK {
		report.DiskBytesAfter = estBytes
		return report, nil
	}

	wantTracker := !opts.SkipModules && opts.PrepareModuleEviction == nil
	var (
		baseDataVersion int64
		dataVerOK       bool
	)
	if wantTracker {
		baseDataVersion, dataVerOK = s.queryDataVersion(ctx)
	}
	dbBytes, modBytes, tracker, err := s.measureLiveDiskSplitTracked(wantTracker)
	if err != nil {
		return report, err
	}
	finishUnderBudget := func(shouldRecord bool) (EvictionReport, error) {
		if shouldRecord {
			if err := s.recordExactWalk(ctx, nowUnix, true); err != nil {
				return report, err
			}
			dbBytes, err = s.dbDiskBytes()
			if err != nil {
				return report, err
			}
		}
		report.DiskBytesAfter = dbBytes + modBytes
		return report, nil
	}
	trackerFresh := func(qctx context.Context) bool {
		return tracker != nil && tracker.valid && dataVerOK && s.dataVersionMatches(qctx, baseDataVersion)
	}
	curBytes := dbBytes + modBytes
	walBusy := false
	skipModules := opts.SkipModules
	hasPrepareCB := opts.PrepareModuleEviction != nil
	phase := phaseAfterExactMeasure

	for {
		var phaseRecord bool
		action, perr := rattlepolicy.Query(ctx, fmt.Sprintf("EP %d %d %d %s %s %s",
			phase, maxDiskBytes, curBytes,
			rattlepolicy.BoolArg(walBusy), rattlepolicy.BoolArg(skipModules), rattlepolicy.BoolArg(hasPrepareCB)), &phaseRecord)
		if perr != nil {
			return report, perr
		}
		switch action {
		case "NOOP":
			return EvictionReport{}, nil
		case "UNDER":
			return finishUnderBudget(recordWalk && phaseRecord)
		case "WAL_BUSY":
			report.DiskBytesAfter = curBytes
			return report, nil
		case "RECLAIM":
			var reclaimed int
			reclaimed, walBusy, err = s.reclaimFreelistAndWAL(ctx)
			if err != nil {
				return report, err
			}
			report.VacuumPagesReclaimed += reclaimed
			dbBytes, err = s.dbDiskBytes()
			if err != nil {
				return report, err
			}
			curBytes = dbBytes + modBytes
			phase = phaseAfterInitialReclaim
		case "UPGRADE":
			if !opts.PrepareModuleEviction(ctx) {
				skipModules = true
			}
			if cerr := ctx.Err(); cerr != nil {
				report.DiskBytesAfter = curBytes
				return report, cerr
			}
			if !skipModules || !walBusy {
				var reclaimed int
				reclaimed, walBusy, err = s.reclaimFreelistAndWAL(ctx)
				if err != nil {
					return report, err
				}
				report.VacuumPagesReclaimed += reclaimed
			}
			if !skipModules {
				baseDataVersion, dataVerOK = s.queryDataVersion(ctx)
			} else {
				dataVerOK = false
			}
			dbBytes, modBytes, tracker, err = s.measureLiveDiskSplitTracked(!skipModules)
			if err != nil {
				return report, err
			}
			curBytes = dbBytes + modBytes
			phase = phaseAfterUpgradeReclaim
		case "ORPHANS":
			dirTreeOK := trackerFresh(ctx)
			if !dirTreeOK && tracker != nil {
				tracker.valid = false
			}
			sweptOrphans, serr := s.sweepUnregisteredModulesLocked(ctx, now, tracker, dirTreeOK)
			if serr != nil {
				return report, serr
			}
			if sweptOrphans {
				if trackerFresh(ctx) {
					dbBytes, err = s.dbDiskBytes()
					if err != nil {
						return report, err
					}
					modBytes = tracker.modBytes
				} else {
					if tracker != nil {
						tracker.valid = false
					}
					dbBytes, modBytes, err = s.measureLiveDiskSplit()
					if err != nil {
						return report, err
					}
				}
				curBytes = dbBytes + modBytes
			}
			phase = phaseAfterOrphanSweep
		case "EVICT":
			goto evictLoop
		default:
			return report, fmt.Errorf("store: unexpected budget action %q", action)
		}
	}

evictLoop:

	var pageSize int64
	if err := s.writeDB.QueryRowContext(ctx, `PRAGMA page_size;`).Scan(&pageSize); err != nil {
		return report, err
	}

	var (
		pendingDeletes int
		modulesDirty   bool
		reclaimFailed  bool
		measureFailed  bool
		modulesFreed   int64
		lastFreelist   int64
		estimatedBytes = curBytes
		loopErr        error
	)

	flushAndMeasure := func() (bool, error) {
		reclaimed, busy, rerr := s.reclaimFreelistAndWAL(ctx)
		if rerr != nil {
			if ctx.Err() == nil {
				reclaimFailed = true
			}
			return false, rerr
		}
		report.VacuumPagesReclaimed += reclaimed
		pendingDeletes = 0
		modulesFreed = 0
		lastFreelist = 0
		if modulesDirty {
			if trackerFresh(ctx) {
				nextDB, merr := s.dbDiskBytes()
				if merr != nil {
					measureFailed = true
					return false, merr
				}
				dbBytes = nextDB
				modBytes = tracker.modBytes
				modulesDirty = false
			} else {
				if tracker != nil {
					tracker.valid = false
				}
				nextDB, nextMod, merr := s.measureLiveDiskSplit()
				if merr != nil {
					measureFailed = true
					return false, merr
				}
				dbBytes = nextDB
				modBytes = nextMod
				modulesDirty = false
			}
		} else {
			nextDB, merr := s.dbDiskBytes()
			if merr != nil {
				measureFailed = true
				return false, merr
			}
			dbBytes = nextDB
		}
		curBytes = dbBytes + modBytes
		estimatedBytes = curBytes
		return busy, nil
	}

	for curBytes > maxDiskBytes {
		if cerr := ctx.Err(); cerr != nil {
			loopErr = cerr
			break
		}

		var targetFree, freelistStop int64
		if berr := rattlepolicy.QueryOK(ctx, fmt.Sprintf("EB %d %d %d %d %d", curBytes, estimatedBytes, modulesFreed, lastFreelist, maxDiskBytes), &targetFree, &freelistStop); berr != nil {
			loopErr = berr
			break
		}
		batch, serr := s.evictCandidatesBatchTx(ctx, nowUnix, evictTxBatchLimit, fileStampEvictBatchLimit, targetFree, pageSize, freelistStop, skipModules)
		if serr != nil {
			loopErr = serr
			break
		}
		if batch.evictedCount == 0 && batch.evictedStamps == 0 {
			break
		}

		report.EvictedCount += batch.evictedCount
		report.EvictedModules += batch.evictedModules
		report.EvictedProofs += batch.evictedProofs
		report.EvictedUnder24h += batch.evictedUnder24h
		pendingDeletes += batch.evictedCount + batch.evictedStamps
		estimatedBytes -= batch.estimatedFreed

		for _, st := range batch.staged {
			modulesDirty = true
			if rerr := os.RemoveAll(st.trashPath); rerr != nil {
				if tracker != nil {
					tracker.valid = false
				}
				loopErr = rerr
				break
			}
			if tracker != nil && tracker.valid {
				if !st.inodesValid || !tracker.removeInodes(st.inodes) {
					tracker.valid = false
				}
			}
			pruneEmptyParents(filepath.Dir(st.target), s.modulesDir)
			modulesFreed += st.freedBytes
		}
		if loopErr != nil {
			break
		}

		lastFreelist = s.freelistBytes(ctx, pageSize)
		var flush bool
		if flerr := rattlepolicy.QueryOK(ctx, fmt.Sprintf("EL %d %d %d %d %d %d", estimatedBytes, curBytes, modulesFreed, lastFreelist, maxDiskBytes, pendingDeletes), &flush); flerr != nil {
			loopErr = flerr
			break
		}
		if flush {
			busy, ferr := flushAndMeasure()
			if ferr != nil {
				loopErr = ferr
				break
			}
			if busy {
				walBusy = true
				break
			}
		}
	}

	recordedWalk := false
	if loopErr == nil && !walBusy && recordWalk && !skipModules {
		if rerr := s.recordExactWalk(ctx, nowUnix, pendingDeletes == 0); rerr != nil {
			loopErr = rerr
		} else {
			recordedWalk = true
		}
	}

	if pendingDeletes > 0 && !reclaimFailed {
		reclaimCtx := ctx
		if reclaimCtx.Err() != nil {
			reclaimCtx = context.Background()
		}
		if reclaimed, _, rerr := s.reclaimFreelistAndWAL(reclaimCtx); rerr == nil {
			report.VacuumPagesReclaimed += reclaimed
		} else if loopErr == nil {
			loopErr = rerr
		}
	}

	if !measureFailed {
		if modulesDirty {
			if trackerFresh(context.Background()) {
				if afterDB, aerr := s.dbDiskBytes(); aerr == nil {
					report.DiskBytesAfter = afterDB + tracker.modBytes
				} else if loopErr == nil {
					loopErr = aerr
				}
			} else if after, aerr := s.liveDiskBytes(); aerr == nil {
				report.DiskBytesAfter = after
			} else if loopErr == nil {
				loopErr = aerr
			}
		} else if pendingDeletes > 0 || recordedWalk {
			if afterDB, aerr := s.dbDiskBytes(); aerr == nil {
				report.DiskBytesAfter = afterDB + modBytes
			} else if loopErr == nil {
				loopErr = aerr
			}
		} else {
			report.DiskBytesAfter = curBytes
		}
	}
	return report, loopErr
}

func (s *Store) tryBudgetFastPath(ctx context.Context, maxDiskBytes, nowUnix int64) (estBytes int64, ok, recordWalk bool, err error) {
	ask := func(hasLast bool, lastWalk, dbBytes, sqlMod int64) (int64, bool, bool, error) {
		var v int64
		tag, qerr := rattlepolicy.Query(ctx, fmt.Sprintf("EF %d %d %s %d %d %d %d",
			maxDiskBytes, int64(s.exactWalkInterval), rattlepolicy.BoolArg(hasLast), lastWalk, nowUnix, dbBytes, sqlMod), &v)
		if qerr != nil {
			return 0, false, false, qerr
		}
		switch tag {
		case "SKIP":
			return v, true, false, nil
		case "WALK":
			return v, false, v != 0, nil
		default:
			return 0, false, false, fmt.Errorf("store: unexpected policy EF reply %q", tag)
		}
	}
	if _, _, rec, ferr := ask(false, 0, 0, 0); ferr != nil || !rec {
		return 0, false, false, ferr
	}
	var lastWalk sql.NullInt64
	if err = s.writeDB.QueryRowContext(ctx, `SELECT last_exact_walk_unix FROM eviction_counters WHERE id = 1`).Scan(&lastWalk); errors.Is(err, sql.ErrNoRows) {
		return 0, false, true, nil
	} else if err != nil {
		return 0, false, false, err
	}
	if _, skip, rec, ferr := ask(lastWalk.Valid, lastWalk.Int64, 0, 0); ferr != nil || !skip {
		return 0, false, rec, ferr
	}
	dbBytes, err := s.dbDiskBytes()
	if err != nil {
		return 0, false, false, err
	}
	if _, skip, rec, ferr := ask(true, lastWalk.Int64, dbBytes, 0); ferr != nil || !skip {
		return 0, false, rec, ferr
	}
	var sqlModBytes int64
	if err := s.writeDB.QueryRowContext(ctx, `SELECT COALESCE(SUM(alloc_bytes), 0) FROM modules`).Scan(&sqlModBytes); err != nil {
		return 0, false, false, err
	}
	return ask(true, lastWalk.Int64, dbBytes, sqlModBytes)
}

func (s *Store) recordExactWalk(ctx context.Context, nowUnix int64, checkpoint bool) error {
	if _, err := s.writeDB.ExecContext(ctx, `
		INSERT INTO eviction_counters (id, evicted_total, evicted_under_24h, last_exact_walk_unix)
		VALUES (1, 0, 0, ?)
		ON CONFLICT(id) DO UPDATE SET last_exact_walk_unix = excluded.last_exact_walk_unix
	`, nowUnix); err != nil {
		return err
	}
	if checkpoint {
		_, err := s.walCheckpointTruncate(ctx)
		return err
	}
	return nil
}

type orphanModuleCandidate struct {
	rel string
	abs string
}

func (s *Store) sweepUnregisteredModulesLocked(ctx context.Context, now time.Time, tracker *modInodeTracker, useCachedTree bool) (bool, error) {
	rows, err := s.readDB.QueryContext(ctx, `SELECT rel_dir FROM modules`)
	if err != nil {
		return false, err
	}
	registered := make(map[string]struct{})
	ancestors := make(map[string]struct{})
	for rows.Next() {
		var rel string
		if err := rows.Scan(&rel); err != nil {
			_ = rows.Close()
			return false, err
		}
		registered[rel] = struct{}{}
		for off := 0; off < len(rel); {
			idx := strings.IndexByte(rel[off:], '/')
			if idx < 0 {
				break
			}
			pos := off + idx
			ancestors[rel[:pos]] = struct{}{}
			off = pos + 1
		}
	}
	if err := rows.Err(); err != nil {
		_ = rows.Close()
		return false, err
	}
	if err := rows.Close(); err != nil {
		return false, err
	}

	var dirChildren map[string][]modDirChild
	if useCachedTree && tracker != nil && tracker.valid && tracker.dirChildren != nil {
		dirChildren = tracker.dirChildren
	}
	var candidates []orphanModuleCandidate
	if err := s.collectUnregisteredModuleOrphans(ctx, s.modulesDir, "", 0, registered, ancestors, dirChildren, now, &candidates); err != nil {
		return false, err
	}
	if len(candidates) == 0 {
		return false, nil
	}

	tx, err := s.writeDB.BeginTx(ctx, nil)
	if err != nil {
		return false, err
	}
	type stagedOrphan struct {
		orig  string
		trash string
	}
	staged := make([]stagedOrphan, 0, len(candidates))
	restoreStaged := func() {
		for i := len(staged) - 1; i >= 0; i-- {
			_ = os.Rename(staged[i].trash, staged[i].orig)
		}
	}
	for _, cand := range candidates {
		if err := ctx.Err(); err != nil {
			restoreStaged()
			_ = tx.Rollback()
			return false, err
		}
		if err := ensureNoSymlinkUnder(s.modulesDir, cand.abs); err != nil {
			continue
		}
		hasRef, cerr := hasOverlappingModuleRef(ctx, tx, cand.rel, "")
		if cerr != nil {
			restoreStaged()
			_ = tx.Rollback()
			return false, cerr
		}
		if hasRef {
			continue
		}
		if s.orphanTempGrace > 0 {
			newest, exists, merr := pathMaxModTime(cand.abs)
			if merr != nil {
				restoreStaged()
				_ = tx.Rollback()
				return false, merr
			}
			if !exists || now.Sub(newest) < s.orphanTempGrace {
				continue
			}
		}
		trashPath, ok, serr := s.stageModuleForDeletion(cand.abs)
		if serr != nil {
			restoreStaged()
			_ = tx.Rollback()
			return false, serr
		}
		if ok {
			staged = append(staged, stagedOrphan{orig: cand.abs, trash: trashPath})
		}
	}
	_ = tx.Rollback()

	for _, st := range staged {
		var (
			keys        []inodeKey
			inodesValid bool
		)
		if tracker != nil && tracker.valid {
			var kerr error
			keys, inodesValid, kerr = collectRegularInodeKeys(st.trash)
			if kerr != nil {
				inodesValid = false
			}
		}
		if rerr := os.RemoveAll(st.trash); rerr != nil {
			if tracker != nil {
				tracker.valid = false
			}
			return len(staged) > 0, rerr
		}
		if tracker != nil && tracker.valid {
			if !inodesValid || !tracker.removeInodes(keys) {
				tracker.valid = false
			}
		}
		pruneEmptyParents(filepath.Dir(st.orig), s.modulesDir)
	}
	return len(staged) > 0, nil
}

func (s *Store) collectUnregisteredModuleOrphans(
	ctx context.Context,
	dir, relPrefix string,
	depth int,
	registered, ancestors map[string]struct{},
	dirChildren map[string][]modDirChild,
	now time.Time,
	out *[]orphanModuleCandidate,
) error {
	var children []modDirChild
	if cached, ok := dirChildren[relPrefix]; ok {
		children = cached
	} else {
		entries, err := os.ReadDir(dir)
		if err != nil {
			if errors.Is(err, os.ErrNotExist) {
				return nil
			}
			return err
		}
		children = make([]modDirChild, len(entries))
		for i, de := range entries {
			children[i] = modDirChild{
				name:      de.Name(),
				isDir:     de.IsDir(),
				isSymlink: de.Type()&os.ModeSymlink != 0,
			}
		}
	}
	for _, de := range children {
		if err := ctx.Err(); err != nil {
			return err
		}
		name := de.name
		if depth == 0 && isOrphanTempName(name) {
			continue
		}
		if de.isSymlink {
			continue
		}
		rel := name
		if relPrefix != "" {
			rel = relPrefix + "/" + name
		}
		abs := filepath.Join(dir, name)
		if _, ok := registered[rel]; ok {
			continue
		}
		if _, ok := ancestors[rel]; ok {
			if de.isDir {
				if err := s.collectUnregisteredModuleOrphans(ctx, abs, rel, depth+1, registered, ancestors, dirChildren, now, out); err != nil {
					return err
				}
			}
			continue
		}
		if depth == 0 && de.isDir && isHexShardDir(name) {
			if err := s.collectUnregisteredModuleOrphans(ctx, abs, rel, depth+1, registered, ancestors, dirChildren, now, out); err != nil {
				return err
			}
			continue
		}
		if s.orphanTempGrace > 0 {
			newest, exists, merr := pathMaxModTime(abs)
			if merr != nil {
				return merr
			}
			if !exists || now.Sub(newest) < s.orphanTempGrace {
				continue
			}
		}
		*out = append(*out, orphanModuleCandidate{rel: rel, abs: abs})
	}
	return nil
}

func (s *Store) queryDataVersion(ctx context.Context) (int64, bool) {
	var ver int64
	if err := s.writeDB.QueryRowContext(ctx, `PRAGMA data_version;`).Scan(&ver); err != nil {
		return 0, false
	}
	return ver, true
}

func (s *Store) dataVersionMatches(ctx context.Context, expected int64) bool {
	ver, ok := s.queryDataVersion(ctx)
	return ok && ver == expected
}

func (s *Store) measureLiveDiskSplit() (dbBytes, modBytes int64, err error) {
	dbBytes, modBytes, _, err = s.measureLiveDiskSplitTracked(false)
	return dbBytes, modBytes, err
}

func (s *Store) measureLiveDiskSplitTracked(track bool) (dbBytes, modBytes int64, tracker *modInodeTracker, err error) {
	if !track {
		seen := make(map[inodeKey]struct{}, 8)
		dbBytes, err = computeAllocBytesInto(seen, s.dbPath, s.dbPath+"-wal", s.dbPath+"-shm")
		if err != nil {
			return 0, 0, nil, err
		}
		modBytes, err = computeAllocBytesInto(seen, s.modulesDir)
		if err != nil {
			return 0, 0, nil, err
		}
		return dbBytes, modBytes, nil, nil
	}

	tracker = &modInodeTracker{
		dbInodes:  make(map[inodeKey]struct{}, 4),
		modInodes: make(map[inodeKey]modInodeEntry, 64),
		valid:     true,
	}
	for _, p := range []string{s.dbPath, s.dbPath + "-wal", s.dbPath + "-shm"} {
		fi, lerr := os.Lstat(p)
		if lerr != nil {
			if errors.Is(lerr, os.ErrNotExist) {
				continue
			}
			return 0, 0, nil, lerr
		}
		if fi.IsDir() || fi.Mode()&os.ModeSymlink != 0 || !fi.Mode().IsRegular() {
			continue
		}
		meta := fsutil.StatInode(fi)
		if !meta.Valid {
			tracker.valid = false
			dbBytes += meta.AllocBytes
			continue
		}
		key := inodeKey{dev: meta.Dev, ino: meta.Ino}
		if _, dup := tracker.dbInodes[key]; !dup {
			tracker.dbInodes[key] = struct{}{}
			dbBytes += meta.AllocBytes
		}
	}

	cleanModsDir := filepath.Clean(s.modulesDir)
	prefix := cleanModsDir + string(filepath.Separator)
	err = filepath.WalkDir(cleanModsDir, func(path string, d fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			if errors.Is(walkErr, os.ErrNotExist) {
				return nil
			}
			return walkErr
		}
		if path == cleanModsDir {
			if d.IsDir() && tracker.dirChildren == nil {
				tracker.dirChildren = make(map[string][]modDirChild, 257)
				tracker.dirChildren[""] = nil
			}
			return nil
		}
		if strings.HasPrefix(path, prefix) {
			rel := path[len(prefix):]
			slash := strings.IndexByte(rel, filepath.Separator)
			if slash < 0 {
				isDir := d.IsDir()
				isSym := d.Type()&os.ModeSymlink != 0
				tracker.dirChildren[""] = append(tracker.dirChildren[""], modDirChild{
					name:      rel,
					isDir:     isDir,
					isSymlink: isSym,
				})
				if isDir && !isSym {
					if _, exists := tracker.dirChildren[rel]; !exists {
						tracker.dirChildren[rel] = nil
					}
				}
			} else if strings.IndexByte(rel[slash+1:], filepath.Separator) < 0 {
				parent := rel[:slash]
				tracker.dirChildren[parent] = append(tracker.dirChildren[parent], modDirChild{
					name:      rel[slash+1:],
					isDir:     d.IsDir(),
					isSymlink: d.Type()&os.ModeSymlink != 0,
				})
			}
		}
		if d.IsDir() || d.Type()&os.ModeSymlink != 0 || !d.Type().IsRegular() {
			return nil
		}
		fi, infoErr := d.Info()
		if infoErr != nil {
			if errors.Is(infoErr, os.ErrNotExist) {
				return nil
			}
			return infoErr
		}
		meta := fsutil.StatInode(fi)
		if !meta.Valid {
			tracker.valid = false
			modBytes += meta.AllocBytes
			return nil
		}
		key := inodeKey{dev: meta.Dev, ino: meta.Ino}
		if entry, exists := tracker.modInodes[key]; exists {
			entry.links++
			tracker.modInodes[key] = entry
			return nil
		}
		tracker.modInodes[key] = modInodeEntry{alloc: meta.AllocBytes, links: 1}
		if _, inDB := tracker.dbInodes[key]; !inDB {
			modBytes += meta.AllocBytes
		}
		return nil
	})
	if err != nil {
		return 0, 0, nil, err
	}
	tracker.modBytes = modBytes
	return dbBytes, modBytes, tracker, nil
}

func (s *Store) dbDiskBytes() (int64, error) {
	return ComputeAllocBytes(s.dbPath, s.dbPath+"-wal", s.dbPath+"-shm")
}

type stagedModule struct {
	target      string
	trashPath   string
	freedBytes  int64
	inodes      []inodeKey
	inodesValid bool
}

type evictedBatch struct {
	evictedCount    int
	evictedModules  int
	evictedProofs   int
	evictedStamps   int
	evictedUnder24h int
	estimatedFreed  int64
	modulesFreed    int64
	staged          []stagedModule
}

func (s *Store) evictCandidatesBatchTx(ctx context.Context, nowUnix int64, limit, stampLimit int, targetFreeBytes, pageSize, freelistStopBytes int64, skipModules bool) (evictedBatch, error) {
	tx, err := s.writeDB.BeginTx(ctx, nil)
	if err != nil {
		return evictedBatch{}, err
	}
	defer func() { _ = tx.Rollback() }()

	var (
		oldestStampUnix int64
		hasStamp        bool
	)
	refreshOldestStamp := func() error {
		hasStamp = false
		if stampLimit <= 0 {
			return nil
		}
		if err := tx.QueryRowContext(ctx, oldestFileStampUnixQuery).Scan(&oldestStampUnix); err == nil {
			hasStamp = true
			return nil
		} else if errors.Is(err, sql.ErrNoRows) {
			return nil
		} else {
			return err
		}
	}
	if err := refreshOldestStamp(); err != nil {
		return evictedBatch{}, err
	}

	candQuery := oldestCandidatesQuery
	if skipModules {
		candQuery = oldestProofCandidatesQuery
	}
	rows, err := tx.QueryContext(ctx, candQuery, limit)
	if err != nil {
		return evictedBatch{}, err
	}
	cands := make([]lruCandidate, 0, limit)
	for rows.Next() {
		var cand lruCandidate
		if err := rows.Scan(
			&cand.kind, &cand.key, &cand.relDir, &cand.byteSize, &cand.lastUsedUnix, &cand.createdUnix,
		); err != nil {
			_ = rows.Close()
			return evictedBatch{}, err
		}
		cands = append(cands, cand)
	}
	if err := rows.Err(); err != nil {
		_ = rows.Close()
		return evictedBatch{}, err
	}
	if err := rows.Close(); err != nil {
		return evictedBatch{}, err
	}
	if len(cands) == 0 {
		if !hasStamp {
			return evictedBatch{}, nil
		}
		var flBefore int64
		if pageSize > 0 {
			flBefore = txFreelistBytes(ctx, tx, pageSize)
		}
		res, derr := tx.ExecContext(ctx, pruneFileStampsQuery, int64(math.MaxInt64), stampLimit)
		if derr != nil {
			return evictedBatch{}, derr
		}
		n, rerr := res.RowsAffected()
		if rerr != nil {
			return evictedBatch{}, rerr
		}
		var estFreed int64
		if pageSize > 0 {
			if freed := txFreelistBytes(ctx, tx, pageSize) - flBefore; freed > 0 {
				estFreed = freed
			}
		}
		if err := tx.Commit(); err != nil {
			return evictedBatch{}, err
		}
		return evictedBatch{evictedStamps: int(n), estimatedFreed: estFreed}, nil
	}

	var (
		batch     evictedBatch
		batchSeen map[inodeKey]struct{}
		flBytes   int64
	)
	if pageSize > 0 && freelistStopBytes > 0 {
		flBytes = txFreelistBytes(ctx, tx, pageSize)
	}
	restoreStaged := func() {
		for i := len(batch.staged) - 1; i >= 0; i-- {
			_ = os.Rename(batch.staged[i].trashPath, batch.staged[i].target)
		}
	}

	for _, cand := range cands {
		if cerr := ctx.Err(); cerr != nil {
			restoreStaged()
			return evictedBatch{}, cerr
		}

		var evictStamps, isUnder24h bool
		if cerr := rattlepolicy.QueryOK(ctx, fmt.Sprintf("EC %d %d %s %d", nowUnix, cand.lastUsedUnix, rattlepolicy.BoolArg(hasStamp), oldestStampUnix), &evictStamps, &isUnder24h); cerr != nil {
			restoreStaged()
			return evictedBatch{}, cerr
		}
		if evictStamps {
			stampRemaining := stampLimit - batch.evictedStamps
			if stampRemaining <= 0 {
				break
			}
			var flBefore int64
			if pageSize > 0 {
				flBefore = txFreelistBytes(ctx, tx, pageSize)
			}
			res, derr := tx.ExecContext(ctx, pruneFileStampsQuery, cand.lastUsedUnix, stampRemaining)
			if derr != nil {
				restoreStaged()
				return evictedBatch{}, derr
			}
			n, rerr := res.RowsAffected()
			if rerr != nil {
				restoreStaged()
				return evictedBatch{}, rerr
			}
			batch.evictedStamps += int(n)
			if pageSize > 0 {
				flBytes = txFreelistBytes(ctx, tx, pageSize)
				if freed := flBytes - flBefore; freed > 0 {
					batch.estimatedFreed += freed
				}
			}
			if int(n) >= stampRemaining {
				break
			}
			if rerr := refreshOldestStamp(); rerr != nil {
				restoreStaged()
				return evictedBatch{}, rerr
			}
			var dummy int64
			var stop bool
			if serr := rattlepolicy.QueryOK(ctx, fmt.Sprintf("ES 0 %d %d %d %d %d %d", batch.estimatedFreed-1, targetFreeBytes, pageSize, freelistStopBytes, flBytes, batch.modulesFreed), &dummy, &stop); serr != nil {
				restoreStaged()
				return evictedBatch{}, serr
			} else if stop {
				break
			}
		}

		var rawFreed int64
		switch cand.kind {
		case "module":
			target, perr := s.resolveModulePath(cand.relDir)
			if perr != nil {
				restoreStaged()
				return evictedBatch{}, perr
			}
			hasOther, cerr := hasOverlappingModuleRef(ctx, tx, cand.relDir, cand.key)
			if cerr != nil {
				restoreStaged()
				return evictedBatch{}, cerr
			}
			if !hasOther {
				if batchSeen == nil {
					batchSeen = make(map[inodeKey]struct{}, 8)
				}
				// Deduplicate inodes within the batch while still counting
				// external hardlinks so estimatedFreed stays a tight upper
				// bound and triggers exact liveDiskBytes verification without
				// over-evicting.
				allocBytes, inodes, inodesValid, merr := computeAllocAndInodesInto(batchSeen, target)
				if merr != nil {
					restoreStaged()
					return evictedBatch{}, merr
				}
				tp, ok, serr := s.stageModuleForDeletion(target)
				if serr != nil {
					restoreStaged()
					return evictedBatch{}, serr
				}
				if ok {
					rawFreed = allocBytes
					batch.modulesFreed += allocBytes
					batch.staged = append(batch.staged, stagedModule{
						target:      target,
						trashPath:   tp,
						freedBytes:  allocBytes,
						inodes:      inodes,
						inodesValid: inodesValid,
					})
				}
			}
			if _, derr := tx.ExecContext(ctx, `DELETE FROM modules WHERE key = ?`, cand.key); derr != nil {
				restoreStaged()
				return evictedBatch{}, derr
			}
			batch.evictedModules++
		case "proof":
			if _, derr := tx.ExecContext(ctx, `DELETE FROM proofs WHERE key = ?`, cand.key); derr != nil {
				restoreStaged()
				return evictedBatch{}, derr
			}
			rawFreed = cand.byteSize
			batch.evictedProofs++
		default:
			restoreStaged()
			return evictedBatch{}, fmt.Errorf("store: unexpected candidate kind %q", cand.kind)
		}

		batch.evictedCount++
		if isUnder24h {
			batch.evictedUnder24h++
		}
		if pageSize > 0 && freelistStopBytes > 0 && batch.evictedCount%freelistCheckInterval == 0 {
			flBytes = txFreelistBytes(ctx, tx, pageSize)
		}
		var stepEst int64
		var stop bool
		if serr := rattlepolicy.QueryOK(ctx, fmt.Sprintf("ES %d %d %d %d %d %d %d", rawFreed, batch.estimatedFreed, targetFreeBytes, pageSize, freelistStopBytes, flBytes, batch.modulesFreed), &stepEst, &stop); serr != nil {
			restoreStaged()
			return evictedBatch{}, serr
		}
		batch.estimatedFreed += stepEst
		if stop {
			break
		}
	}

	if batch.evictedCount == 0 && batch.evictedStamps == 0 {
		return evictedBatch{}, nil
	}
	if batch.evictedCount > 0 {
		if _, cerr := tx.ExecContext(ctx, `
			UPDATE eviction_counters
			SET evicted_total = evicted_total + ?,
			    evicted_under_24h = evicted_under_24h + ?
			WHERE id = 1
		`, batch.evictedCount, batch.evictedUnder24h); cerr != nil {
			restoreStaged()
			return evictedBatch{}, cerr
		}
	}
	if err := tx.Commit(); err != nil {
		restoreStaged()
		return evictedBatch{}, err
	}
	return batch, nil
}

func txFreelistBytes(ctx context.Context, tx *sql.Tx, pageSize int64) int64 {
	var freelist int64
	if err := tx.QueryRowContext(ctx, `PRAGMA freelist_count;`).Scan(&freelist); err != nil || freelist <= 0 {
		return 0
	}
	return freelist * pageSize
}

const oldestCandidatesQuery = `
SELECT kind, key, rel_dir, byte_size, last_used_unix, created_unix FROM (
	SELECT * FROM (
		SELECT 'module' AS kind, key, rel_dir, alloc_bytes AS byte_size, last_used_unix, created_unix
		FROM modules
		ORDER BY last_used_unix ASC, created_unix ASC, key ASC
		LIMIT ?1
	)
	UNION ALL
	SELECT * FROM (
		SELECT 'proof' AS kind, key, '' AS rel_dir, size_bytes AS byte_size, last_used_unix, created_unix
		FROM proofs
		ORDER BY last_used_unix ASC, created_unix ASC, key ASC
		LIMIT ?1
	)
)
ORDER BY last_used_unix ASC, created_unix ASC, key ASC, kind ASC
LIMIT ?1
`

const oldestProofCandidatesQuery = `
SELECT 'proof' AS kind, key, '' AS rel_dir, size_bytes AS byte_size, last_used_unix, created_unix
FROM proofs
ORDER BY last_used_unix ASC, created_unix ASC, key ASC
LIMIT ?1
`

func (s *Store) reclaimFreelistAndWAL(ctx context.Context) (int, bool, error) {
	batch := s.incVacuumBatchPages
	if batch <= 0 {
		batch = defaultIncrementalVacuumPages
	}

	var totalReclaimed int
	stmt := fmt.Sprintf("PRAGMA incremental_vacuum(%d);", batch)

	var freelist int
	if err := s.writeDB.QueryRowContext(ctx, `PRAGMA freelist_count;`).Scan(&freelist); err != nil {
		return 0, false, err
	}
	for freelist > 0 {
		if err := ctx.Err(); err != nil {
			return totalReclaimed, false, err
		}
		if _, err := s.writeDB.ExecContext(ctx, stmt); err != nil {
			return totalReclaimed, false, err
		}
		var after int
		if err := s.writeDB.QueryRowContext(ctx, `PRAGMA freelist_count;`).Scan(&after); err != nil {
			return totalReclaimed, false, err
		}
		if after >= freelist {
			break
		}
		totalReclaimed += freelist - after
		freelist = after
	}

	walBusy, err := s.walCheckpointTruncate(ctx)
	return totalReclaimed, walBusy, err
}

func (s *Store) freelistBytes(ctx context.Context, pageSize int64) int64 {
	var freelist int64
	if err := s.writeDB.QueryRowContext(ctx, `PRAGMA freelist_count;`).Scan(&freelist); err != nil || freelist <= 0 {
		return 0
	}
	return freelist * pageSize
}

func (s *Store) walCheckpointTruncate(ctx context.Context) (bool, error) {
	var busy, logFrames, checkpointed int
	if err := s.writeDB.QueryRowContext(ctx, `PRAGMA wal_checkpoint(TRUNCATE);`).Scan(&busy, &logFrames, &checkpointed); err != nil {
		return false, err
	}
	return busy != 0, nil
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
			if _, _, err := s.reclaimFreelistAndWAL(ctx); err != nil {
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
		if _, err := s.walCheckpointTruncate(ctx); err != nil {
			return report, err
		}
		_ = tightenFileMode0600(s.dbPath)
		_ = tightenFileMode0600(s.dbPath + "-wal")
		_ = tightenFileMode0600(s.dbPath + "-shm")
		report.Compacted = true
	} else if report.ModulesRemoved > 0 || report.DeadWorktrees > 0 {
		if _, _, err := s.reclaimFreelistAndWAL(ctx); err != nil {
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
	var (
		report      CleanReport
		removePaths []string
		liveRoots   map[string]struct{}
	)
	err := s.withReadDB(ctx, func(db *sql.DB) error {
		beforeAll, err := s.cleanFootprintBytes()
		if err != nil {
			return err
		}
		report = CleanReport{
			DiskBytesBefore: beforeAll,
			DiskBytesAfter:  beforeAll,
		}
		removePaths = removePaths[:0]
		liveRoots = nil

		if opts.RemoveDeadWorktrees {
			plan, err := s.planDeadWorktreeSweep(ctx, db, s.now())
			if err != nil {
				return err
			}
			report.DeadWorktrees = len(plan.deadKeys)
			removePaths = append(removePaths, plan.removePaths...)
		}

		if opts.RemoveModules {
			modCount, roots, err := s.validateAllModuleTargets(ctx, db)
			if err != nil {
				return err
			}
			report.ModulesRemoved = modCount
			liveRoots = roots
		}

		if opts.RemoveProofs {
			var count int
			var proofBytes int64
			if err := db.QueryRowContext(ctx,
				`SELECT COUNT(*), COALESCE(SUM(size_bytes), 0) FROM proofs`,
			).Scan(&count, &proofBytes); err != nil {
				return err
			}
			report.ProofsRemoved = count
			report.ReclaimedBytes += proofBytes
		}

		if opts.Compact {
			var freelist, pageSize int64
			if err := db.QueryRowContext(ctx, `PRAGMA freelist_count;`).Scan(&freelist); err != nil {
				return err
			}
			if err := db.QueryRowContext(ctx, `PRAGMA page_size;`).Scan(&pageSize); err != nil {
				return err
			}
			if freelist > 0 && pageSize > 0 {
				report.ReclaimedBytes += freelist * pageSize
			}
		}
		return nil
	})
	if err != nil {
		return CleanReport{}, err
	}

	if opts.RemoveModules {
		children, err := s.moduleChildrenToRemove(liveRoots)
		if err != nil {
			return CleanReport{}, err
		}
		removePaths = append(removePaths, children...)
	}
	if len(removePaths) > 0 {
		files, diskReclaimed, err := measureRemovableTrees(removePaths)
		if err != nil {
			return CleanReport{}, err
		}
		report.FilesRemoved = files
		report.ReclaimedBytes += diskReclaimed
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
