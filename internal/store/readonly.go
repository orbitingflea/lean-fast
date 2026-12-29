package store

import (
	"context"
	"database/sql"
	"errors"
	"fmt"
	"net/url"
	"os"
	"path/filepath"
	"strings"

	"modernc.org/sqlite/vfs"
)

// OpenReadOnly opens an existing <cacheDir>/cache.sqlite read-only without
// creating directories, changing permissions, or leaving sidecar residue.
// Returns os.ErrNotExist when cacheDir or cache.sqlite is absent.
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
	readDB, roVFS, version, err := openReadOnlySQLite(ctx, absCache, dbPath, rootInfo)
	if err != nil {
		return nil, err
	}
	if version < 1 || version > SchemaVersion {
		_ = readDB.Close()
		if roVFS != nil {
			_ = roVFS.Close()
		}
		return nil, fmt.Errorf("%w: found v%d, supported v%d", ErrUnsupportedSchema, version, SchemaVersion)
	}

	cfg := resolveOpenConfig(opts)
	return &Store{
		cacheDir:            absCache,
		dbPath:              dbPath,
		modulesDir:          filepath.Join(absCache, ModulesDirName),
		worktreesDir:        filepath.Join(absCache, WorktreesDirName),
		roVFS:               roVFS,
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

func openReadOnlySQLite(ctx context.Context, cacheDir, dbPath string, rootInfo os.FileInfo) (*sql.DB, *vfs.FS, int, error) {
	dbInfo, err := statReadOnlyFile(dbPath, "database")
	if err != nil {
		return nil, nil, 0, err
	}
	if dbInfo == nil {
		return nil, nil, 0, os.ErrNotExist
	}
	walInfo, err := statReadOnlyFile(dbPath+"-wal", "sidecar")
	if err != nil {
		return nil, nil, 0, err
	}
	shmInfo, err := statReadOnlyFile(dbPath+"-shm", "sidecar")
	if err != nil {
		return nil, nil, 0, err
	}

	hasWAL := walInfo != nil
	hasPendingWAL := hasWAL && walInfo.Size() > 0
	hasSHM := shmInfo != nil
	writable := rootInfo.Mode().Perm()&0o200 != 0 && dbInfo.Mode().Perm()&0o200 != 0

	if hasWAL && hasSHM {
		if db, ver, oerr := openSQLiteQueryOnly(ctx, dbPath, "ro", false); oerr == nil {
			return db, nil, ver, nil
		}
	}

	if hasPendingWAL {
		db, fsVFS, ver, verr := openSQLiteReadOnlyVFS(ctx, cacheDir)
		if verr == nil {
			return db, fsVFS, ver, nil
		}
		return nil, nil, 0, fmt.Errorf("store: open read-only db: %w", verr)
	}

	if writable {
		if db, ver, oerr := openSQLiteQueryOnly(ctx, dbPath, "rw", false); oerr == nil {
			return db, nil, ver, nil
		}
	}

	if db, ver, oerr := openSQLiteQueryOnly(ctx, dbPath, "ro", true); oerr == nil {
		return db, nil, ver, nil
	} else {
		return nil, nil, 0, fmt.Errorf("store: open read-only db: %w", oerr)
	}
}

func openSQLiteQueryOnly(ctx context.Context, path, mode string, immutable bool) (*sql.DB, int, error) {
	slash := filepath.ToSlash(path)
	if !strings.HasPrefix(slash, "/") {
		slash = "/" + slash
	}
	q := url.Values{}
	q.Set("mode", mode)
	q.Set("_query_only", "ON")
	q.Set("_busy_timeout", fmt.Sprintf("%d", defaultBusyTimeoutMs))
	if immutable {
		q.Set("immutable", "1")
	}
	u := url.URL{Scheme: "file", Path: slash, RawQuery: q.Encode()}
	return openAndVerifyReadOnlyDB(ctx, u.String())
}

func openSQLiteReadOnlyVFS(ctx context.Context, cacheDir string) (*sql.DB, *vfs.FS, int, error) {
	vfsName, fsVFS, err := vfs.New(os.DirFS(cacheDir))
	if err != nil {
		return nil, nil, 0, err
	}
	q := url.Values{}
	q.Set("vfs", vfsName)
	q.Set("mode", "ro")
	q.Set("_query_only", "ON")
	q.Add("_pragma", "locking_mode(EXCLUSIVE)")
	u := url.URL{Scheme: "file", Opaque: DBFileName, RawQuery: q.Encode()}
	db, ver, err := openAndVerifyReadOnlyDB(ctx, u.String())
	if err != nil {
		_ = fsVFS.Close()
		return nil, nil, 0, err
	}
	return db, fsVFS, ver, nil
}

func openAndVerifyReadOnlyDB(ctx context.Context, dsn string) (*sql.DB, int, error) {
	db, err := sql.Open("sqlite", dsn)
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

func statReadOnlyFile(path, label string) (os.FileInfo, error) {
	info, err := os.Lstat(path)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return nil, nil
		}
		return nil, fmt.Errorf("store: stat %s: %w", label, err)
	}
	if info.Mode()&os.ModeSymlink != 0 {
		return nil, fmt.Errorf("%w: %s path %q is a symlink", ErrPathEscape, label, path)
	}
	if info.IsDir() {
		return nil, fmt.Errorf("%w: %s path %q is a directory", ErrInvalidPath, label, path)
	}
	return info, nil
}
