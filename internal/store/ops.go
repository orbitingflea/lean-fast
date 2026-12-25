package store

import (
	"context"
	"database/sql"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"time"
)

// ModuleEntry records the metadata of a cached module artifact bundle stored
// under <cacheDir>/modules/<RelDir>/.
type ModuleEntry struct {
	Key          string
	RelDir       string
	AllocBytes   int64
	LastUsedUnix int64
	CreatedUnix  int64
}

// GetProof returns the serialized theorem proof blob for key. On a cache hit,
// last_used_unix is refreshed only when at least touchInterval has elapsed
// since the previous recorded timestamp.
func (s *Store) GetProof(ctx context.Context, key string) ([]byte, bool, error) {
	if err := ctx.Err(); err != nil {
		return nil, false, err
	}
	if err := validateKey(key); err != nil {
		return nil, false, err
	}
	if err := s.rlock(); err != nil {
		return nil, false, err
	}
	defer s.opMu.RUnlock()

	var payload []byte
	var lastUsed int64
	err := s.readDB.QueryRowContext(ctx,
		`SELECT payload, last_used_unix FROM proofs WHERE key = ?`, key,
	).Scan(&payload, &lastUsed)
	if errors.Is(err, sql.ErrNoRows) {
		return nil, false, nil
	}
	if err != nil {
		return nil, false, err
	}

	nowUnix := s.now().Unix()
	if s.writeDB != nil && shouldTouch(nowUnix, lastUsed, s.touchInterval) {
		if _, uerr := s.writeDB.ExecContext(ctx,
			`UPDATE proofs SET last_used_unix = ? WHERE key = ? AND last_used_unix < ?`,
			nowUnix, key, nowUnix,
		); uerr != nil && ctx.Err() != nil {
			// Respect caller cancellation, but keep non-canceled cache hits best-effort
			// so advisory timestamp contention never drops a readable proof blob.
			return nil, false, ctx.Err()
		}
	}

	if payload == nil {
		return []byte{}, true, nil
	}
	return slices.Clone(payload), true, nil
}

// PutProof inserts or updates a proof payload by content-addressed key.
// Updating an existing entry replaces payload/size_bytes and refreshes
// last_used_unix while preserving created_unix.
func (s *Store) PutProof(ctx context.Context, key string, payload []byte) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	if err := validateKey(key); err != nil {
		return err
	}
	if err := s.rlockWrite(); err != nil {
		return err
	}
	defer s.opMu.RUnlock()

	blob := payload
	if blob == nil {
		// SQLite distinguishes nil slice (NULL) from empty BLOB; keep NOT NULL satisfied.
		blob = []byte{}
	}
	nowUnix := s.now().Unix()
	_, err := s.writeDB.ExecContext(ctx, `
		INSERT INTO proofs (key, payload, size_bytes, last_used_unix, created_unix)
		VALUES (?, ?, ?, ?, ?)
		ON CONFLICT(key) DO UPDATE SET
			payload = excluded.payload,
			size_bytes = excluded.size_bytes,
			last_used_unix = excluded.last_used_unix
	`, key, blob, int64(len(blob)), nowUnix, nowUnix)
	return err
}

// DeleteProof removes the proof entry for key if present.
func (s *Store) DeleteProof(ctx context.Context, key string) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	if err := validateKey(key); err != nil {
		return err
	}
	if err := s.rlockWrite(); err != nil {
		return err
	}
	defer s.opMu.RUnlock()

	_, err := s.writeDB.ExecContext(ctx, `DELETE FROM proofs WHERE key = ?`, key)
	return err
}

// RegisterModule upserts metadata for a compiled module artifact bundle at
// <cacheDir>/modules/<relDir>. relDir must be a clean relative path under
// <cacheDir>/modules (path traversal and symlink components are rejected).
// If key already existed with a different relDir that no other row references,
// the displaced directory is staged and removed so it cannot leak in modules/.
func (s *Store) RegisterModule(ctx context.Context, key, relDir string, allocBytes int64) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	if err := validateKey(key); err != nil {
		return err
	}
	if allocBytes < 0 {
		return fmt.Errorf("%w: allocBytes %d must be non-negative", ErrInvalidPath, allocBytes)
	}
	relSlash, err := validateRelDir(relDir)
	if err != nil {
		return err
	}

	if err := s.rlockWrite(); err != nil {
		return err
	}
	if _, err := s.resolveModulePath(relSlash); err != nil {
		s.opMu.RUnlock()
		return err
	}
	needsReplace, err := s.upsertModuleFast(ctx, key, relSlash, allocBytes)
	s.opMu.RUnlock()
	if err != nil || !needsReplace {
		return err
	}

	// Re-binding key to a different rel_dir requires exclusive lock so we can
	// safely stage and remove the displaced directory if unreferenced elsewhere.
	if err := s.lockWrite(); err != nil {
		return err
	}
	defer s.opMu.Unlock()

	if _, err := s.resolveModulePath(relSlash); err != nil {
		return err
	}
	tx, err := s.writeDB.BeginTx(ctx, nil)
	if err != nil {
		return err
	}
	defer func() { _ = tx.Rollback() }()

	var prevRel string
	var hasPrev bool
	if qerr := tx.QueryRowContext(ctx, `SELECT rel_dir FROM modules WHERE key = ?`, key).Scan(&prevRel); qerr == nil {
		hasPrev = true
	} else if !errors.Is(qerr, sql.ErrNoRows) {
		return qerr
	}

	var trashPath string
	var prevTarget string
	var staged bool
	if hasPrev && prevRel != relSlash && !relDirsOverlap(prevRel, relSlash) {
		hasOther, cerr := hasOverlappingModuleRef(ctx, tx, prevRel, key)
		if cerr != nil {
			return cerr
		}
		if !hasOther {
			pt, perr := s.resolveModulePath(prevRel)
			if perr != nil {
				return perr
			}
			prevTarget = pt
			tp, ok, serr := s.stageModuleForDeletion(prevTarget)
			if serr != nil {
				return serr
			}
			trashPath = tp
			staged = ok
		}
	}

	nowUnix := s.now().Unix()
	if _, err := tx.ExecContext(ctx, `
		INSERT INTO modules (key, rel_dir, alloc_bytes, last_used_unix, created_unix)
		VALUES (?, ?, ?, ?, ?)
		ON CONFLICT(key) DO UPDATE SET
			rel_dir = excluded.rel_dir,
			alloc_bytes = excluded.alloc_bytes,
			last_used_unix = excluded.last_used_unix
	`, key, relSlash, allocBytes, nowUnix, nowUnix); err != nil {
		if staged {
			_ = os.Rename(trashPath, prevTarget)
		}
		return err
	}
	if err := tx.Commit(); err != nil {
		if staged {
			_ = os.Rename(trashPath, prevTarget)
		}
		return err
	}
	if staged {
		if rerr := os.RemoveAll(trashPath); rerr != nil {
			return rerr
		}
		pruneEmptyParents(filepath.Dir(prevTarget), s.modulesDir)
	}
	return nil
}

func (s *Store) upsertModuleFast(ctx context.Context, key, relSlash string, allocBytes int64) (needsReplace bool, err error) {
	tx, err := s.writeDB.BeginTx(ctx, nil)
	if err != nil {
		return false, err
	}
	defer func() { _ = tx.Rollback() }()

	var prevRel string
	if qerr := tx.QueryRowContext(ctx, `SELECT rel_dir FROM modules WHERE key = ?`, key).Scan(&prevRel); qerr == nil {
		if prevRel != relSlash {
			return true, nil
		}
	} else if !errors.Is(qerr, sql.ErrNoRows) {
		return false, qerr
	}

	nowUnix := s.now().Unix()
	if _, err := tx.ExecContext(ctx, `
		INSERT INTO modules (key, rel_dir, alloc_bytes, last_used_unix, created_unix)
		VALUES (?, ?, ?, ?, ?)
		ON CONFLICT(key) DO UPDATE SET
			rel_dir = excluded.rel_dir,
			alloc_bytes = excluded.alloc_bytes,
			last_used_unix = excluded.last_used_unix
	`, key, relSlash, allocBytes, nowUnix, nowUnix); err != nil {
		return false, err
	}
	return false, tx.Commit()
}

func relDirsOverlap(a, b string) bool {
	return a == b || strings.HasPrefix(a, b+"/") || strings.HasPrefix(b, a+"/")
}

const (
	// overlapQueryDepth1 checks exact rel_dir match and descendant prefix range
	// against covering index idx_modules_rel_dir (rel_dir, key).
	// In UTF-8/ASCII binary collation, '/' (0x2F) is immediately followed by '0' (0x30),
	// so rel_dir >= p||'/' AND rel_dir < p||'0' matches exactly strings with prefix p||'/'.
	overlapQueryDepth1 = `
		SELECT 1 FROM modules WHERE rel_dir = ?2 AND key != ?1
		UNION ALL
		SELECT 1 FROM modules WHERE rel_dir >= ?3 AND rel_dir < ?4 AND key != ?1
		LIMIT 1
	`
	// overlapQueryDepth2 covers the standard 2-segment sharded layout ("ab/mod")
	// in a single covering-index lookup for exact, parent ancestor, and descendants.
	overlapQueryDepth2 = `
		SELECT 1 FROM modules WHERE rel_dir IN (?2, ?3) AND key != ?1
		UNION ALL
		SELECT 1 FROM modules WHERE rel_dir >= ?4 AND rel_dir < ?5 AND key != ?1
		LIMIT 1
	`
	overlapDescendantQuery = `
		SELECT 1 FROM modules WHERE rel_dir >= ?2 AND rel_dir < ?3 AND key != ?1
		LIMIT 1
	`
	overlapAncestorChunkSize = 128
)

type overlapStmts struct {
	depth1 *sql.Stmt
	depth2 *sql.Stmt
}

func (os *overlapStmts) close() {
	if os.depth1 != nil {
		_ = os.depth1.Close()
		os.depth1 = nil
	}
	if os.depth2 != nil {
		_ = os.depth2.Close()
		os.depth2 = nil
	}
}

// hasOverlappingModuleRef reports whether another modules row besides
// excludeKey references relDir directly, as a nested descendant under relDir,
// or as an ancestor containing relDir. Uses covering index idx_modules_rel_dir
// with exact/ancestor equality and binary-collation prefix bounds ('/'..'0')
// to avoid both full table scans and LIKE wildcard ambiguity.
func hasOverlappingModuleRef(ctx context.Context, tx *sql.Tx, relDir, excludeKey string) (bool, error) {
	return hasOverlappingModuleRefWithStmts(ctx, tx, nil, relDir, excludeKey)
}

func hasOverlappingModuleRefWithStmts(ctx context.Context, tx *sql.Tx, stmts *overlapStmts, relDir, excludeKey string) (bool, error) {
	descLo := relDir + "/"
	descHi := relDir + "0"

	firstSlash := strings.IndexByte(relDir, '/')
	var found int
	if firstSlash < 0 {
		var err error
		if stmts != nil {
			if stmts.depth1 == nil {
				stmts.depth1, err = tx.PrepareContext(ctx, overlapQueryDepth1)
				if err != nil {
					return false, err
				}
			}
			err = stmts.depth1.QueryRowContext(ctx, excludeKey, relDir, descLo, descHi).Scan(&found)
		} else {
			err = tx.QueryRowContext(ctx, overlapQueryDepth1, excludeKey, relDir, descLo, descHi).Scan(&found)
		}
		if errors.Is(err, sql.ErrNoRows) {
			return false, nil
		}
		return err == nil, err
	}

	if strings.IndexByte(relDir[firstSlash+1:], '/') < 0 && firstSlash > 0 {
		var err error
		if stmts != nil {
			if stmts.depth2 == nil {
				stmts.depth2, err = tx.PrepareContext(ctx, overlapQueryDepth2)
				if err != nil {
					return false, err
				}
			}
			err = stmts.depth2.QueryRowContext(ctx, excludeKey, relDir, relDir[:firstSlash], descLo, descHi).Scan(&found)
		} else {
			err = tx.QueryRowContext(ctx, overlapQueryDepth2, excludeKey, relDir, relDir[:firstSlash], descLo, descHi).Scan(&found)
		}
		if errors.Is(err, sql.ErrNoRows) {
			return false, nil
		}
		return err == nil, err
	}

	// Deeper path (3+ segments): check exact + all proper ancestors in bounded IN chunks,
	// then check descendants via covering-index range scan.
	ancestors := make([]string, 0, 4)
	ancestors = append(ancestors, relDir)
	for i := 0; i < len(relDir); i++ {
		if relDir[i] == '/' && i > 0 {
			ancestors = append(ancestors, relDir[:i])
		}
	}
	for start := 0; start < len(ancestors); start += overlapAncestorChunkSize {
		end := start + overlapAncestorChunkSize
		if end > len(ancestors) {
			end = len(ancestors)
		}
		chunk := ancestors[start:end]
		args := make([]any, 0, len(chunk)+1)
		var sb strings.Builder
		sb.WriteString(`SELECT 1 FROM modules WHERE rel_dir IN (`)
		for i, p := range chunk {
			if i > 0 {
				sb.WriteByte(',')
			}
			sb.WriteByte('?')
			args = append(args, p)
		}
		sb.WriteString(`) AND key != ? LIMIT 1`)
		args = append(args, excludeKey)

		err := tx.QueryRowContext(ctx, sb.String(), args...).Scan(&found)
		if err == nil {
			return true, nil
		}
		if !errors.Is(err, sql.ErrNoRows) {
			return false, err
		}
	}

	err := tx.QueryRowContext(ctx, overlapDescendantQuery, excludeKey, descLo, descHi).Scan(&found)
	if errors.Is(err, sql.ErrNoRows) {
		return false, nil
	}
	return err == nil, err
}

// stageModuleForDeletion atomically moves target to a tmp.del.* path directly
// inside modulesDir before deleting the database row, so a crash mid-RemoveAll
// leaves a reclaimable orphan temp entry instead of an invisible budget leak.
func (s *Store) stageModuleForDeletion(target string) (trashPath string, staged bool, err error) {
	if _, lerr := os.Lstat(target); lerr != nil {
		if errors.Is(lerr, os.ErrNotExist) {
			return "", false, nil
		}
		return "", false, lerr
	}
	for {
		seq := s.trashSeq.Add(1)
		candidate := filepath.Join(s.modulesDir, fmt.Sprintf("tmp.del.%d.%d", os.Getpid(), seq))
		_, serr := os.Lstat(candidate)
		if errors.Is(serr, os.ErrNotExist) {
			trashPath = candidate
			break
		}
		if serr != nil {
			return "", false, serr
		}
	}
	if err := os.Rename(target, trashPath); err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return "", false, nil
		}
		return "", false, err
	}
	return trashPath, true, nil
}

// TouchModule marks module key as recently used. It refreshes last_used_unix
// only when at least touchInterval has elapsed since the previous timestamp.
func (s *Store) TouchModule(ctx context.Context, key string) (bool, error) {
	if err := ctx.Err(); err != nil {
		return false, err
	}
	if err := validateKey(key); err != nil {
		return false, err
	}
	if err := s.rlockWrite(); err != nil {
		return false, err
	}
	defer s.opMu.RUnlock()

	var lastUsed int64
	err := s.readDB.QueryRowContext(ctx,
		`SELECT last_used_unix FROM modules WHERE key = ?`, key,
	).Scan(&lastUsed)
	if errors.Is(err, sql.ErrNoRows) {
		return false, nil
	}
	if err != nil {
		return false, err
	}

	nowUnix := s.now().Unix()
	if shouldTouch(nowUnix, lastUsed, s.touchInterval) {
		if _, uerr := s.writeDB.ExecContext(ctx,
			`UPDATE modules SET last_used_unix = ? WHERE key = ? AND last_used_unix < ?`,
			nowUnix, key, nowUnix,
		); uerr != nil && ctx.Err() != nil {
			// Respect caller cancellation, keeping advisory touch failures best-effort.
			return false, ctx.Err()
		}
	}
	return true, nil
}

// HasModule reports whether key exists in the modules table without updating
// last_used_unix.
func (s *Store) HasModule(ctx context.Context, key string) (bool, error) {
	if err := ctx.Err(); err != nil {
		return false, err
	}
	if err := validateKey(key); err != nil {
		return false, err
	}
	if err := s.rlock(); err != nil {
		return false, err
	}
	defer s.opMu.RUnlock()

	var present int
	err := s.readDB.QueryRowContext(ctx, `SELECT 1 FROM modules WHERE key = ? LIMIT 1`, key).Scan(&present)
	if errors.Is(err, sql.ErrNoRows) {
		return false, nil
	}
	if err != nil {
		return false, err
	}
	return true, nil
}

// GetModule returns the metadata row for key without updating last_used_unix.
func (s *Store) GetModule(ctx context.Context, key string) (ModuleEntry, bool, error) {
	if err := ctx.Err(); err != nil {
		return ModuleEntry{}, false, err
	}
	if err := validateKey(key); err != nil {
		return ModuleEntry{}, false, err
	}
	if err := s.rlock(); err != nil {
		return ModuleEntry{}, false, err
	}
	defer s.opMu.RUnlock()

	var entry ModuleEntry
	err := s.readDB.QueryRowContext(ctx,
		`SELECT key, rel_dir, alloc_bytes, last_used_unix, created_unix FROM modules WHERE key = ?`,
		key,
	).Scan(&entry.Key, &entry.RelDir, &entry.AllocBytes, &entry.LastUsedUnix, &entry.CreatedUnix)
	if errors.Is(err, sql.ErrNoRows) {
		return ModuleEntry{}, false, nil
	}
	if err != nil {
		return ModuleEntry{}, false, err
	}
	return entry, true, nil
}

// DeleteModule removes module metadata and its validated artifact directory
// under <cacheDir>/modules/. The row lookup, overlapping-reference check,
// rename staging, and DELETE execute inside a single IMMEDIATE transaction.
func (s *Store) DeleteModule(ctx context.Context, key string) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	if err := validateKey(key); err != nil {
		return err
	}
	if err := s.lockWrite(); err != nil {
		return err
	}
	defer s.opMu.Unlock()

	tx, err := s.writeDB.BeginTx(ctx, nil)
	if err != nil {
		return err
	}
	defer func() { _ = tx.Rollback() }()

	var relDir string
	err = tx.QueryRowContext(ctx, `SELECT rel_dir FROM modules WHERE key = ?`, key).Scan(&relDir)
	if errors.Is(err, sql.ErrNoRows) {
		return nil
	}
	if err != nil {
		return err
	}
	target, err := s.resolveModulePath(relDir)
	if err != nil {
		return err
	}
	hasOther, err := hasOverlappingModuleRef(ctx, tx, relDir, key)
	if err != nil {
		return err
	}
	var trashPath string
	var staged bool
	if !hasOther {
		trashPath, staged, err = s.stageModuleForDeletion(target)
		if err != nil {
			return err
		}
	}
	if _, err := tx.ExecContext(ctx, `DELETE FROM modules WHERE key = ?`, key); err != nil {
		if staged {
			_ = os.Rename(trashPath, target)
		}
		return err
	}
	if err := tx.Commit(); err != nil {
		if staged {
			_ = os.Rename(trashPath, target)
		}
		return err
	}
	if staged {
		if err := os.RemoveAll(trashPath); err != nil {
			return err
		}
		pruneEmptyParents(filepath.Dir(target), s.modulesDir)
	}
	return nil
}

// RecordWorktree registers or updates a worktree directory tracked under
// <cacheDir>/worktrees/<key>. absPath must be an absolute filesystem path.
func (s *Store) RecordWorktree(ctx context.Context, key, absPath string) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	if err := validateWorktreeKey(key); err != nil {
		return err
	}
	if strings.TrimSpace(absPath) == "" || strings.ContainsRune(absPath, 0) || !filepath.IsAbs(absPath) {
		return fmt.Errorf("%w: worktree path %q must be absolute", ErrInvalidPath, absPath)
	}
	cleanPath := filepath.Clean(absPath)

	if err := s.rlockWrite(); err != nil {
		return err
	}
	defer s.opMu.RUnlock()

	nowUnix := s.now().Unix()
	_, err := s.writeDB.ExecContext(ctx, `
		INSERT INTO worktrees (key, worktree_path, last_used_unix)
		VALUES (?, ?, ?)
		ON CONFLICT(key) DO UPDATE SET
			worktree_path = excluded.worktree_path,
			last_used_unix = excluded.last_used_unix
	`, key, cleanPath, nowUnix)
	return err
}

type deadWorktreePlan struct {
	deadKeys    []string
	removePaths []string
}

// SweepDeadWorktrees removes tracked worktree entries and cache directories
// whose worktree_path no longer exists on disk, plus stale orphaned temp
// entries (tmp.* / run.*) under cacheDir, modulesDir, and worktreesDir whose
// newest mtime is at least orphanTempGrace old. When dryRun is true, zero disk
// or database mutations occur.
func (s *Store) SweepDeadWorktrees(ctx context.Context, dryRun bool) (filesRemoved int, reclaimedBytes int64, err error) {
	if err := ctx.Err(); err != nil {
		return 0, 0, err
	}
	if dryRun {
		if err := s.rlock(); err != nil {
			return 0, 0, err
		}
		defer s.opMu.RUnlock()
		files, reclaimed, _, serr := s.sweepDeadWorktreesLocked(ctx, s.now(), true)
		return files, reclaimed, serr
	}

	if err := s.lockWrite(); err != nil {
		return 0, 0, err
	}
	defer s.opMu.Unlock()
	files, reclaimed, _, serr := s.sweepDeadWorktreesLocked(ctx, s.now(), false)
	return files, reclaimed, serr
}

func (s *Store) sweepDeadWorktreesLocked(ctx context.Context, now time.Time, dryRun bool) (filesRemoved int, reclaimedBytes int64, deadRows int, err error) {
	plan, err := s.planDeadWorktreeSweep(ctx, now)
	if err != nil {
		return 0, 0, 0, err
	}
	filesRemoved, reclaimedBytes, err = measureRemovableTrees(plan.removePaths)
	if err != nil {
		return 0, 0, 0, err
	}
	if dryRun {
		return filesRemoved, reclaimedBytes, len(plan.deadKeys), nil
	}

	for _, p := range plan.removePaths {
		if err := ctx.Err(); err != nil {
			return 0, 0, 0, err
		}
		if rerr := os.RemoveAll(p); rerr != nil {
			return 0, 0, 0, rerr
		}
	}

	if len(plan.deadKeys) > 0 {
		tx, err := s.writeDB.BeginTx(ctx, nil)
		if err != nil {
			return 0, 0, 0, err
		}
		defer func() { _ = tx.Rollback() }()
		stmt, err := tx.PrepareContext(ctx, `DELETE FROM worktrees WHERE key = ?`)
		if err != nil {
			return 0, 0, 0, err
		}
		for _, k := range plan.deadKeys {
			if _, err := stmt.ExecContext(ctx, k); err != nil {
				_ = stmt.Close()
				return 0, 0, 0, err
			}
		}
		if err := stmt.Close(); err != nil {
			return 0, 0, 0, err
		}
		if err := tx.Commit(); err != nil {
			return 0, 0, 0, err
		}
	}
	return filesRemoved, reclaimedBytes, len(plan.deadKeys), nil
}

func (s *Store) planDeadWorktreeSweep(ctx context.Context, now time.Time) (deadWorktreePlan, error) {
	var plan deadWorktreePlan
	liveWorktreeKeys := make(map[string]struct{})
	seenPaths := make(map[string]struct{})

	rows, err := s.readDB.QueryContext(ctx, `SELECT key, worktree_path FROM worktrees ORDER BY key ASC`)
	if err != nil {
		return plan, err
	}
	type wtRow struct {
		key  string
		path string
	}
	var entries []wtRow
	for rows.Next() {
		var r wtRow
		if err := rows.Scan(&r.key, &r.path); err != nil {
			_ = rows.Close()
			return plan, err
		}
		entries = append(entries, r)
	}
	if err := rows.Err(); err != nil {
		_ = rows.Close()
		return plan, err
	}
	_ = rows.Close()

	for _, r := range entries {
		if err := ctx.Err(); err != nil {
			return plan, err
		}
		_, serr := os.Stat(r.path)
		if serr == nil {
			liveWorktreeKeys[r.key] = struct{}{}
			continue
		}
		if !errors.Is(serr, os.ErrNotExist) {
			// Treat permission or transient I/O errors as live to fail safe.
			liveWorktreeKeys[r.key] = struct{}{}
			continue
		}
		if err := validateWorktreeKey(r.key); err != nil {
			return plan, err
		}
		target, err := resolveSubpath(s.worktreesDir, r.key)
		if err != nil {
			return plan, err
		}
		if err := ensureNoSymlinkUnder(s.worktreesDir, target); err != nil {
			return plan, err
		}
		plan.deadKeys = append(plan.deadKeys, r.key)
		if _, err := os.Lstat(target); err == nil {
			plan.removePaths = append(plan.removePaths, target)
			seenPaths[target] = struct{}{}
		} else if !errors.Is(err, os.ErrNotExist) {
			return plan, err
		}
	}

	// Track live top-level segment names inside modulesDir so a registered module
	// starting with "tmp." or "run." is never swept as an orphan temp entry.
	liveModuleRoots := make(map[string]struct{})
	modRows, err := s.readDB.QueryContext(ctx, `SELECT rel_dir FROM modules`)
	if err != nil {
		return plan, err
	}
	for modRows.Next() {
		var rel string
		if err := modRows.Scan(&rel); err != nil {
			_ = modRows.Close()
			return plan, err
		}
		liveModuleRoots[firstSegment(rel)] = struct{}{}
	}
	if err := modRows.Err(); err != nil {
		_ = modRows.Close()
		return plan, err
	}
	_ = modRows.Close()

	if err := collectOrphanTemps(s.cacheDir, nil, seenPaths, now, s.orphanTempGrace, &plan.removePaths); err != nil {
		return plan, err
	}
	if err := collectOrphanTemps(s.worktreesDir, liveWorktreeKeys, seenPaths, now, s.orphanTempGrace, &plan.removePaths); err != nil {
		return plan, err
	}
	if err := collectOrphanTemps(s.modulesDir, liveModuleRoots, seenPaths, now, s.orphanTempGrace, &plan.removePaths); err != nil {
		return plan, err
	}
	return plan, nil
}

const orphanLivePIDMaxAge = 24 * time.Hour

func collectOrphanTemps(dir string, keep map[string]struct{}, seen map[string]struct{}, now time.Time, grace time.Duration, out *[]string) error {
	dirEntries, err := os.ReadDir(dir)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return nil
		}
		return err
	}
	for _, de := range dirEntries {
		name := de.Name()
		if !isOrphanTempName(name) {
			continue
		}
		if _, skip := keep[name]; skip {
			continue
		}
		p := filepath.Join(dir, name)
		if _, dup := seen[p]; dup {
			continue
		}
		if grace > 0 {
			newest, exists, merr := pathMaxModTime(p)
			if merr != nil {
				return merr
			}
			age := now.Sub(newest)
			if !exists || age < grace {
				continue
			}
			if age < max(orphanLivePIDMaxAge, grace) {
				if pid, ok := parseTempOwnerPID(name); ok && isSameUserProcessAlive(pid) {
					continue
				}
			}
		}
		seen[p] = struct{}{}
		*out = append(*out, p)
	}
	return nil
}
