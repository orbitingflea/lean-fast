package store

import (
	"context"
	"crypto/sha256"
	"database/sql"
	"errors"
	"fmt"
	"io"
	"net/url"
	"os"
	"path/filepath"
	"strings"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
)

const maxReadOnlySnapshotAttempts = 8

type fileSig struct {
	exists  bool
	size    int64
	mtimeNS int64
	dev     uint64
	ino     uint64
	hasIno  bool
}

// OpenReadOnly opens an existing <cacheDir>/cache.sqlite read-only without
// creating files or modifying permissions in cacheDir. When no live WAL/SHM
// pair can be opened directly, it captures a verified private snapshot copy
// under os.TempDir() that is removed on Close. Returns os.ErrNotExist when
// cacheDir or cache.sqlite is absent.
func OpenReadOnly(ctx context.Context, cacheDir string, opts ...Option) (*Store, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	if strings.TrimSpace(cacheDir) == "" || strings.ContainsRune(cacheDir, 0) {
		return nil, fmt.Errorf("%w: cacheDir must be non-empty", ErrInvalidPath)
	}
	absCache, err := filepath.Abs(cacheDir)
	if err != nil {
		return nil, fmt.Errorf("store: resolve cache dir: %w", err)
	}
	absCache = filepath.Clean(absCache)

	rootInfo, lerr := os.Stat(absCache)
	if lerr != nil {
		if errors.Is(lerr, os.ErrNotExist) {
			return nil, lerr
		}
		return nil, fmt.Errorf("store: stat cache dir: %w", lerr)
	}
	if !rootInfo.IsDir() {
		return nil, fmt.Errorf("%w: %q is not a directory", ErrInvalidPath, absCache)
	}

	dbPath := filepath.Join(absCache, DBFileName)
	readDB, roTempDir, version, err := openReadOnlySQLite(ctx, dbPath)
	if err != nil {
		return nil, err
	}
	if version < 1 || version > SchemaVersion {
		_ = readDB.Close()
		if roTempDir != "" {
			_ = os.RemoveAll(roTempDir)
		}
		return nil, fmt.Errorf("%w: found v%d, supported v%d", ErrUnsupportedSchema, version, SchemaVersion)
	}

	cfg := resolveOpenConfig(opts)
	return &Store{
		cacheDir:            absCache,
		dbPath:              dbPath,
		modulesDir:          filepath.Join(absCache, ModulesDirName),
		worktreesDir:        filepath.Join(absCache, WorktreesDirName),
		roTempDir:           roTempDir,
		nowFn:               cfg.nowFn,
		touchInterval:       cfg.touchInterval,
		orphanTempGrace:     cfg.orphanTempGrace,
		exactWalkInterval:   cfg.exactWalkInterval,
		incVacuumBatchPages: cfg.incVacuumBatchPages,
		readDB:              readDB,
	}, nil
}

// StatsOffline returns a read-only StoreStats snapshot for an existing
// <cacheDir>/cache.sqlite without mutating cacheDir. Returns os.ErrNotExist
// when cache.sqlite is absent.
func StatsOffline(ctx context.Context, cacheDir string) (StoreStats, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	s, err := OpenReadOnly(ctx, cacheDir)
	if err != nil {
		return StoreStats{}, err
	}
	defer func() { _ = s.Close() }()
	return s.Stats(ctx)
}

// StatusStatsOffline returns StatusStats for an existing <cacheDir>/cache.sqlite
// without scanning file_stamps rows or mutating cacheDir. Returns os.ErrNotExist
// when cache.sqlite is absent.
func StatusStatsOffline(ctx context.Context, cacheDir string) (StatusStats, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	s, err := OpenReadOnly(ctx, cacheDir)
	if err != nil {
		return StatusStats{}, err
	}
	defer func() { _ = s.Close() }()
	return s.statusStats(ctx)
}

// DryRunCleanOffline previews Clean with DryRun forced on against an existing
// <cacheDir>/cache.sqlite without mutating cacheDir. Returns os.ErrNotExist
// when cache.sqlite is absent.
func DryRunCleanOffline(ctx context.Context, cacheDir string, opts CleanOptions) (CleanReport, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	s, err := OpenReadOnly(ctx, cacheDir)
	if err != nil {
		return CleanReport{}, err
	}
	defer func() { _ = s.Close() }()
	opts.DryRun = true
	return s.Clean(ctx, opts)
}

func openReadOnlySQLite(ctx context.Context, dbPath string) (*sql.DB, string, int, error) {
	walPath := dbPath + "-wal"
	shmPath := dbPath + "-shm"
	directROFailed := false

	for attempt := 0; attempt < maxReadOnlySnapshotAttempts; attempt++ {
		if err := ctx.Err(); err != nil {
			return nil, "", 0, err
		}

		beforeDB, err := statReadOnlyFile(dbPath, "database")
		if err != nil {
			return nil, "", 0, err
		}
		if !beforeDB.exists {
			return nil, "", 0, os.ErrNotExist
		}
		beforeWAL, err := statReadOnlyFile(walPath, "sidecar")
		if err != nil {
			return nil, "", 0, err
		}
		beforeSHM, err := statReadOnlyFile(shmPath, "sidecar")
		if err != nil {
			return nil, "", 0, err
		}

		if beforeWAL.exists && beforeSHM.exists && !directROFailed {
			db, ver, oerr := openSQLiteRO(ctx, dbPath, false)
			if oerr == nil {
				return db, "", ver, nil
			}
			directROFailed = true
		}

		db, tmpDir, ver, retry, serr := openReadOnlySnapshot(ctx, dbPath, walPath, shmPath, beforeDB, beforeWAL, beforeSHM)
		if serr != nil {
			return nil, "", 0, serr
		}
		if !retry {
			return db, tmpDir, ver, nil
		}
	}

	db, ver, err := openSQLiteRO(ctx, dbPath, false)
	if err != nil {
		return nil, "", 0, fmt.Errorf("store: open read-only db: %w", err)
	}
	return db, "", ver, nil
}

func openReadOnlySnapshot(
	ctx context.Context,
	dbPath, walPath, shmPath string,
	beforeDB, beforeWAL, beforeSHM fileSig,
) (*sql.DB, string, int, bool, error) {
	tmpDir, err := os.MkdirTemp("", "lean-fast-ro-*")
	if err != nil {
		return nil, "", 0, false, fmt.Errorf("store: create read-only snapshot dir: %w", err)
	}
	cleanup := true
	defer func() {
		if cleanup {
			_ = os.RemoveAll(tmpDir)
		}
	}()

	tmpDB := filepath.Join(tmpDir, DBFileName)
	dbHash, dbLen, err := copyAndHashFile(dbPath, tmpDB)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return nil, "", 0, true, nil
		}
		return nil, "", 0, false, fmt.Errorf("store: snapshot db: %w", err)
	}

	copiedWAL := false
	var walHash [sha256.Size]byte
	var walLen int64
	if beforeWAL.exists && beforeWAL.size > 0 {
		walHash, walLen, err = copyAndHashFile(walPath, tmpDB+"-wal")
		if err != nil {
			if errors.Is(err, os.ErrNotExist) {
				return nil, "", 0, true, nil
			}
			return nil, "", 0, false, fmt.Errorf("store: snapshot wal: %w", err)
		}
		copiedWAL = walLen > 0
	}

	afterDB, err := statReadOnlyFile(dbPath, "database")
	if err != nil {
		return nil, "", 0, false, err
	}
	afterWAL, err := statReadOnlyFile(walPath, "sidecar")
	if err != nil {
		return nil, "", 0, false, err
	}
	afterSHM, err := statReadOnlyFile(shmPath, "sidecar")
	if err != nil {
		return nil, "", 0, false, err
	}
	if afterDB != beforeDB || afterDB.size != dbLen ||
		afterWAL != beforeWAL || (copiedWAL && afterWAL.size != walLen) ||
		afterSHM != beforeSHM {
		return nil, "", 0, true, nil
	}

	verifyDBHash, verifyDBLen, err := hashRegularFile(dbPath)
	if err != nil || verifyDBLen != dbLen || verifyDBHash != dbHash {
		return nil, "", 0, true, nil
	}
	if copiedWAL {
		verifyWALHash, verifyWALLen, herr := hashRegularFile(walPath)
		if herr != nil || verifyWALLen != walLen || verifyWALHash != walHash {
			return nil, "", 0, true, nil
		}
	}
	finalSHM, err := statReadOnlyFile(shmPath, "sidecar")
	if err != nil {
		return nil, "", 0, false, err
	}
	if finalSHM != beforeSHM {
		return nil, "", 0, true, nil
	}

	db, ver, oerr := openSQLiteRO(ctx, tmpDB, !copiedWAL)
	if oerr != nil {
		return nil, "", 0, false, fmt.Errorf("store: open read-only db: %w", oerr)
	}
	cleanup = false
	return db, tmpDir, ver, false, nil
}

func openSQLiteRO(ctx context.Context, path string, immutable bool) (*sql.DB, int, error) {
	slash := filepath.ToSlash(path)
	if !strings.HasPrefix(slash, "/") {
		slash = "/" + slash
	}
	q := url.Values{}
	q.Set("mode", "ro")
	q.Set("_query_only", "ON")
	q.Set("_busy_timeout", fmt.Sprintf("%d", defaultBusyTimeoutMs))
	if immutable {
		q.Set("immutable", "1")
	}
	u := url.URL{Scheme: "file", Path: slash, RawQuery: q.Encode()}
	db, err := sql.Open("sqlite", u.String())
	if err != nil {
		return nil, 0, err
	}
	db.SetMaxOpenConns(1)
	db.SetMaxIdleConns(1)
	var version int
	if qErr := db.QueryRowContext(ctx, `SELECT version FROM schema_meta WHERE id = 1`).Scan(&version); qErr != nil {
		_ = db.Close()
		return nil, 0, qErr
	}
	return db, version, nil
}

func statReadOnlyFile(path, label string) (fileSig, error) {
	info, err := os.Lstat(path)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return fileSig{}, nil
		}
		return fileSig{}, fmt.Errorf("store: stat %s: %w", label, err)
	}
	if info.Mode()&os.ModeSymlink != 0 {
		return fileSig{}, fmt.Errorf("%w: %s path %q is a symlink", ErrPathEscape, label, path)
	}
	if info.IsDir() {
		return fileSig{}, fmt.Errorf("%w: %s path %q is a directory", ErrInvalidPath, label, path)
	}
	meta := fsutil.StatInode(info)
	return fileSig{
		exists:  true,
		size:    info.Size(),
		mtimeNS: info.ModTime().UnixNano(),
		dev:     meta.Dev,
		ino:     meta.Ino,
		hasIno:  meta.Valid,
	}, nil
}

func copyAndHashFile(srcPath, dstPath string) ([sha256.Size]byte, int64, error) {
	var zero [sha256.Size]byte
	src, err := os.Open(srcPath)
	if err != nil {
		return zero, 0, err
	}
	defer func() { _ = src.Close() }()

	dst, err := os.OpenFile(dstPath, os.O_WRONLY|os.O_CREATE|os.O_TRUNC, 0o600)
	if err != nil {
		return zero, 0, err
	}
	h := sha256.New()
	n, copyErr := io.Copy(io.MultiWriter(dst, h), src)
	closeErr := dst.Close()
	if copyErr != nil {
		return zero, 0, copyErr
	}
	if closeErr != nil {
		return zero, 0, closeErr
	}
	var sum [sha256.Size]byte
	h.Sum(sum[:0])
	return sum, n, nil
}

func hashRegularFile(path string) ([sha256.Size]byte, int64, error) {
	var zero [sha256.Size]byte
	f, err := os.Open(path)
	if err != nil {
		return zero, 0, err
	}
	defer func() { _ = f.Close() }()

	h := sha256.New()
	n, err := io.Copy(h, f)
	if err != nil {
		return zero, 0, err
	}
	var sum [sha256.Size]byte
	h.Sum(sum[:0])
	return sum, n, nil
}
