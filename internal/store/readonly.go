package store

import (
	"context"
	"database/sql"
	"errors"
	"fmt"
	"io"
	"net/url"
	"os"
	"path/filepath"
	"strings"

	"modernc.org/sqlite/vfs"
)

func newReadOnlyStore(ctx context.Context, cacheDir string, opts ...Option) (*Store, error) {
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

	cfg := resolveOpenConfig(opts)
	return &Store{
		cacheDir:            absCache,
		dbPath:              filepath.Join(absCache, DBFileName),
		modulesDir:          filepath.Join(absCache, ModulesDirName),
		worktreesDir:        filepath.Join(absCache, WorktreesDirName),
		nowFn:               cfg.nowFn,
		touchInterval:       cfg.touchInterval,
		orphanTempGrace:     cfg.orphanTempGrace,
		exactWalkInterval:   cfg.exactWalkInterval,
		incVacuumBatchPages: cfg.incVacuumBatchPages,
	}, nil
}

// OpenReadOnly opens an existing <cacheDir>/cache.sqlite read-only without
// creating directories, changing permissions, or creating sidecar files.
// Returns os.ErrNotExist when cacheDir or cache.sqlite is absent.
func OpenReadOnly(ctx context.Context, cacheDir string, opts ...Option) (*Store, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	s, err := newReadOnlyStore(ctx, cacheDir, opts...)
	if err != nil {
		return nil, err
	}
	if err := runReadOnly(ctx, s.cacheDir, s.dbPath, func(*sql.DB, bool) error { return nil }); err != nil {
		return nil, err
	}
	return s, nil
}

// StatsOffline returns a read-only StoreStats snapshot for an existing
// <cacheDir>/cache.sqlite without mutating cacheDir. Returns os.ErrNotExist
// when cache.sqlite is absent.
func StatsOffline(ctx context.Context, cacheDir string) (StoreStats, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	s, err := newReadOnlyStore(ctx, cacheDir)
	if err != nil {
		return StoreStats{}, err
	}
	return s.Stats(ctx)
}

// StatusStatsOffline returns StatusStats for an existing <cacheDir>/cache.sqlite
// without scanning file_stamps rows or mutating cacheDir. Returns os.ErrNotExist
// when cache.sqlite is absent.
func StatusStatsOffline(ctx context.Context, cacheDir string) (StatusStats, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	s, err := newReadOnlyStore(ctx, cacheDir)
	if err != nil {
		return StatusStats{}, err
	}
	return s.statusStats(ctx)
}

// DryRunCleanOffline previews Clean with DryRun forced on against an existing
// <cacheDir>/cache.sqlite without mutating cacheDir. Returns os.ErrNotExist
// when cache.sqlite is absent.
func DryRunCleanOffline(ctx context.Context, cacheDir string, opts CleanOptions) (CleanReport, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	s, err := newReadOnlyStore(ctx, cacheDir)
	if err != nil {
		return CleanReport{}, err
	}
	opts.DryRun = true
	return s.Clean(ctx, opts)
}

// withReadDB executes fn against a read-only SQLite handle. For read-write
// stores it uses the pooled reader directly. For OpenReadOnly stores it holds
// a shared advisory lock on cacheDir so concurrent readers run in parallel
// while Open/Close transitions cannot race with zero-write immutable/VFS reads.
func (s *Store) withReadDB(ctx context.Context, fn func(*sql.DB) error) error {
	return s.withReadDBInfo(ctx, func(db *sql.DB, _ bool) error {
		return fn(db)
	})
}

func (s *Store) withReadDBInfo(ctx context.Context, fn func(*sql.DB, bool) error) error {
	if s.writeDB != nil {
		return fn(s.readDB, false)
	}
	return runReadOnly(ctx, s.cacheDir, s.dbPath, fn)
}

func runReadOnly(ctx context.Context, cacheDir, dbPath string, fn func(*sql.DB, bool) error) error {
	dirLock, err := lockCacheDir(ctx, cacheDir, false)
	if err != nil {
		return fmt.Errorf("store: lock cache dir: %w", err)
	}
	defer func() { _ = dirLock.Close() }()

	dbInfo, err := statReadOnlyFile(dbPath, "database")
	if err != nil {
		return err
	}
	if dbInfo == nil {
		return os.ErrNotExist
	}
	walInfo, err := statReadOnlyFile(dbPath+"-wal", "sidecar")
	if err != nil {
		return err
	}
	shmInfo, err := statReadOnlyFile(dbPath+"-shm", "sidecar")
	if err != nil {
		return err
	}

	hasWAL := walInfo != nil
	hasSHM := shmInfo != nil
	dirKey := makeLocalWriterKey(cacheDir, dirLock)

	// Live WAL: join existing -wal/-shm via SQLite's standard unix VFS.
	if hasWAL && hasSHM {
		db, ver, oerr := openSQLiteQueryOnly(ctx, dbPath, "ro", false)
		if oerr == nil {
			defer func() { _ = db.Close() }()
			if ver < 1 || ver > SchemaVersion {
				return fmt.Errorf("%w: found v%d, supported v%d", ErrUnsupportedSchema, ver, SchemaVersion)
			}
			return fn(db, false)
		}
		if hasLocalWriter(dirKey) {
			return fmt.Errorf("store: open read-only db: %w", oerr)
		}
	}

	// Never open raw file descriptors (VFS or header read) while a same-process
	// writer holds SQLite POSIX fcntl locks on dbPath.
	if hasLocalWriter(dirKey) {
		return fmt.Errorf("store: open read-only db: active local writer without live WAL sidecars")
	}

	// WAL-only or inaccessible-SHM cache: read DB and committed WAL frames via
	// os.DirFS + locking_mode(EXCLUSIVE) without creating or touching -shm.
	if hasWAL && (walInfo.Size() > 0 || hasSHM) {
		db, fsVFS, ver, verr := openSQLiteReadOnlyVFS(ctx, cacheDir)
		if verr != nil {
			return fmt.Errorf("store: open read-only db: %w", verr)
		}
		defer func() {
			_ = db.Close()
			_ = fsVFS.Close()
		}()
		if ver < 1 || ver > SchemaVersion {
			return fmt.Errorf("%w: found v%d, supported v%d", ErrUnsupportedSchema, ver, SchemaVersion)
		}
		return fn(db, false)
	}

	// Idle cache: open immutable=1 with zero filesystem writes while LOCK_SH
	// prevents any Store.Open() from transitioning the DB to a live writer.
	immutableWAL := isWALHeader(dbPath)
	db, ver, oerr := openSQLiteQueryOnly(ctx, dbPath, "ro", true)
	if oerr != nil {
		return fmt.Errorf("store: open read-only db: %w", oerr)
	}
	defer func() { _ = db.Close() }()
	if ver < 1 || ver > SchemaVersion {
		return fmt.Errorf("%w: found v%d, supported v%d", ErrUnsupportedSchema, ver, SchemaVersion)
	}
	return fn(db, immutableWAL)
}

// isWALHeader reports whether SQLite page-1 format write/read version bytes
// (offsets 18..19) mark the database as WAL mode (2, 2).
func isWALHeader(dbPath string) bool {
	var buf [2]byte
	f, err := os.Open(dbPath)
	if err != nil {
		return false
	}
	n, rerr := f.ReadAt(buf[:], 18)
	_ = f.Close()
	return (rerr == nil || errors.Is(rerr, io.EOF)) && n == 2 && buf[0] == 2 && buf[1] == 2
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
	if !info.Mode().IsRegular() {
		return nil, fmt.Errorf("%w: %s path %q is not a regular file", ErrInvalidPath, label, path)
	}
	return info, nil
}
