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
	"sync"
	"sync/atomic"
	"time"

	_ "modernc.org/sqlite"
)

const (
	// DBFileName is the SQLite database filename under cacheDir.
	DBFileName = "cache.sqlite"
	// ModulesDirName holds content-addressed compiled module directories under cacheDir.
	ModulesDirName = "modules"
	// WorktreesDirName holds per-worktree scratch directories under cacheDir.
	WorktreesDirName = "worktrees"

	// SchemaVersion is the current SQLite schema version stored in schema_meta.
	SchemaVersion = 1

	// defaultTouchInterval throttles last_used_unix updates on cache hits.
	defaultTouchInterval = time.Hour

	// defaultOrphanTempGrace is the minimum age an orphaned tmp.*/run.* entry
	// must reach before SweepDeadWorktrees or EnforceBudget treats it as stale.
	defaultOrphanTempGrace = time.Hour

	// defaultBusyTimeoutMs is the SQLite PRAGMA busy_timeout in milliseconds.
	defaultBusyTimeoutMs = 5000

	// defaultIncrementalVacuumPages bounds each PRAGMA incremental_vacuum(N) batch.
	defaultIncrementalVacuumPages = 256

	// DefaultMaxFileStamps is the default row limit enforced by PruneFileStamps
	// when a caller passes maxRows <= 0.
	DefaultMaxFileStamps = 262_144

	autoVacuumIncremental = 2
	under24hSeconds       = int64(24 * time.Hour / time.Second)
	defaultReadPoolSize   = 4
)

var (
	// ErrClosed is returned when a method is called on a nil or closed Store.
	ErrClosed = errors.New("store: closed")
	// ErrReadOnly is returned when a mutating method is called on a Store opened with OpenReadOnly.
	ErrReadOnly = errors.New("store: read-only")
	// ErrInvalidKey is returned for empty keys or keys containing NUL bytes.
	ErrInvalidKey = errors.New("store: invalid key")
	// ErrInvalidPath is returned for invalid paths or non-directory targets.
	ErrInvalidPath = errors.New("store: invalid path")
	// ErrPathEscape is returned when a relative path or symlink escapes the cache root.
	ErrPathEscape = errors.New("store: path escapes cache directory")
	// ErrUnsupportedSchema is returned when an existing DB uses an incompatible schema version.
	ErrUnsupportedSchema = errors.New("store: unsupported schema version")
)

const schemaV1DDL = `
CREATE TABLE IF NOT EXISTS schema_meta (
	id INTEGER PRIMARY KEY CHECK (id = 1),
	version INTEGER NOT NULL,
	updated_unix INTEGER NOT NULL
);

CREATE TABLE IF NOT EXISTS proofs (
	key TEXT PRIMARY KEY,
	payload BLOB NOT NULL,
	size_bytes INTEGER NOT NULL CHECK (size_bytes >= 0),
	last_used_unix INTEGER NOT NULL,
	created_unix INTEGER NOT NULL
);

CREATE INDEX IF NOT EXISTS idx_proofs_lru
	ON proofs (last_used_unix, created_unix, key);

CREATE TABLE IF NOT EXISTS modules (
	key TEXT PRIMARY KEY,
	rel_dir TEXT NOT NULL,
	alloc_bytes INTEGER NOT NULL CHECK (alloc_bytes >= 0),
	last_used_unix INTEGER NOT NULL,
	created_unix INTEGER NOT NULL
);

CREATE INDEX IF NOT EXISTS idx_modules_lru
	ON modules (last_used_unix, created_unix, key);

CREATE TABLE IF NOT EXISTS worktrees (
	key TEXT PRIMARY KEY,
	worktree_path TEXT NOT NULL,
	last_used_unix INTEGER NOT NULL
);

CREATE TABLE IF NOT EXISTS eviction_counters (
	id INTEGER PRIMARY KEY CHECK (id = 1),
	evicted_total INTEGER NOT NULL DEFAULT 0 CHECK (evicted_total >= 0),
	evicted_under_24h INTEGER NOT NULL DEFAULT 0 CHECK (evicted_under_24h >= 0)
);

CREATE TABLE IF NOT EXISTS file_stamps (
	path TEXT PRIMARY KEY,
	size_bytes INTEGER NOT NULL CHECK (size_bytes >= 0),
	mtime_ns INTEGER NOT NULL,
	ino INTEGER NOT NULL,
	sha256 BLOB NOT NULL,
	imports_json TEXT NOT NULL,
	updated_unix INTEGER NOT NULL
);

CREATE INDEX IF NOT EXISTS idx_file_stamps_updated
	ON file_stamps (updated_unix, path);
`

// Option customizes Store creation in Open.
type Option func(*openConfig)

type openConfig struct {
	nowFn               func() time.Time
	touchInterval       time.Duration
	orphanTempGrace     time.Duration
	incVacuumBatchPages int
}

// WithNow injects a clock function for deterministic timestamps in tests.
func WithNow(fn func() time.Time) Option {
	return func(c *openConfig) {
		if fn != nil {
			c.nowFn = fn
		}
	}
}

// WithTouchInterval sets the minimum elapsed time between last_used_unix touch
// writes on proof/module cache hits. Negative durations are treated as zero.
func WithTouchInterval(d time.Duration) Option {
	return func(c *openConfig) {
		if d < 0 {
			d = 0
		}
		c.touchInterval = d
	}
}

// WithOrphanTempGrace sets the minimum age (based on newest file mtime) an
// orphaned tmp.*/run.* entry must reach before SweepDeadWorktrees or
// EnforceBudget removes it. Negative durations are clamped to zero.
func WithOrphanTempGrace(d time.Duration) Option {
	return func(c *openConfig) {
		if d < 0 {
			d = 0
		}
		c.orphanTempGrace = d
	}
}

// WithIncrementalVacuumBatch configures the page batch size N passed to each
// PRAGMA incremental_vacuum(N) call during budget enforcement and cleanup.
func WithIncrementalVacuumBatch(pages int) Option {
	return func(c *openConfig) {
		if pages > 0 {
			c.incVacuumBatchPages = pages
		}
	}
}

// StoreStats holds a read-only point-in-time snapshot of cache size and counters.
// CacheDiskBytes measures the LRU-budgeted footprint (cache.sqlite, -wal, -shm,
// and <cacheDir>/modules/, deduplicated by inode). Live worktree scratch space
// under <cacheDir>/worktrees/ sits outside the LRU eviction budget and is
// reported separately in WorktreesBytes.
type StoreStats struct {
	CacheDiskBytes   int64
	DBBytes          int64
	ModulesBytes     int64
	WorktreesBytes   int64
	CachedModules    int
	CachedProofs     int
	CachedFileStamps int
	TrackedWorktrees int
	EvictedTotal     int
	EvictedUnder24h  int
	SchemaVersion    int
	AutoVacuum       int
	JournalMode      string
}

// Store provides concurrency-safe SQLite-backed storage for cached theorem
// proofs, compiled module metadata, tracked worktrees, and LRU disk-budget GC.
type Store struct {
	cacheDir            string
	dbPath              string
	modulesDir          string
	worktreesDir        string
	nowFn               func() time.Time
	touchInterval       time.Duration
	orphanTempGrace     time.Duration
	incVacuumBatchPages int

	// opMu lets ordinary reads/writes run concurrently against WAL while
	// excluding them during maintenance (EnforceBudget, Clean, Close) so
	// incremental_vacuum, VACUUM, and wal_checkpoint(TRUNCATE) never contend
	// with open intra-process WAL read snapshots or disk removals.
	opMu     sync.RWMutex
	closed   bool
	trashSeq atomic.Uint64
	writeDB  *sql.DB
	readDB   *sql.DB
}

func resolveOpenConfig(opts []Option) openConfig {
	cfg := openConfig{
		nowFn:               time.Now,
		touchInterval:       defaultTouchInterval,
		orphanTempGrace:     defaultOrphanTempGrace,
		incVacuumBatchPages: defaultIncrementalVacuumPages,
	}
	for _, opt := range opts {
		if opt != nil {
			opt(&cfg)
		}
	}
	return cfg
}

// Open opens or atomically initializes the cache store at <cacheDir>/cache.sqlite.
// A newly created cacheDir and the store-owned modules/ and worktrees/
// subdirectories are set to mode 0o700 (pre-existing cacheDir permissions are
// preserved); cache.sqlite and its WAL/SHM sidecars are set to mode 0o600.
func Open(cacheDir string, opts ...Option) (*Store, error) {
	if strings.TrimSpace(cacheDir) == "" || strings.ContainsRune(cacheDir, 0) {
		return nil, fmt.Errorf("%w: cacheDir must be non-empty", ErrInvalidPath)
	}
	absCache, err := filepath.Abs(cacheDir)
	if err != nil {
		return nil, fmt.Errorf("store: resolve cache dir: %w", err)
	}
	absCache = filepath.Clean(absCache)

	cfg := resolveOpenConfig(opts)

	if err := ensureCacheRoot(absCache); err != nil {
		return nil, fmt.Errorf("store: prepare cache dir: %w", err)
	}
	modulesDir := filepath.Join(absCache, ModulesDirName)
	worktreesDir := filepath.Join(absCache, WorktreesDirName)
	if err := ensureDir0700(modulesDir); err != nil {
		return nil, fmt.Errorf("store: prepare modules dir: %w", err)
	}
	if err := ensureDir0700(worktreesDir); err != nil {
		return nil, fmt.Errorf("store: prepare worktrees dir: %w", err)
	}

	dbPath := filepath.Join(absCache, DBFileName)
	if info, lerr := os.Lstat(dbPath); lerr != nil {
		if !errors.Is(lerr, os.ErrNotExist) {
			return nil, fmt.Errorf("store: stat db: %w", lerr)
		}
		if err := atomicInitDB(absCache, dbPath, cfg.nowFn().Unix()); err != nil {
			return nil, fmt.Errorf("store: init db: %w", err)
		}
	} else {
		if info.Mode()&os.ModeSymlink != 0 {
			return nil, fmt.Errorf("%w: database path %q is a symlink", ErrPathEscape, dbPath)
		}
		if info.IsDir() {
			return nil, fmt.Errorf("%w: database path %q is a directory", ErrInvalidPath, dbPath)
		}
	}

	if err := tightenFileMode0600(dbPath); err != nil {
		return nil, fmt.Errorf("store: chmod db: %w", err)
	}

	// Reject symlinked or directory sidecars before opening SQLite.
	for _, sidecar := range []string{dbPath + "-wal", dbPath + "-shm"} {
		if err := tightenFileMode0600(sidecar); err != nil {
			return nil, fmt.Errorf("store: chmod sidecar: %w", err)
		}
	}

	writeDB, err := sql.Open("sqlite", buildDSN(dbPath, false, false))
	if err != nil {
		return nil, fmt.Errorf("store: open writer: %w", err)
	}
	// Single serialized writer connection prevents intra-process SQLITE_BUSY storms.
	writeDB.SetMaxOpenConns(1)
	writeDB.SetMaxIdleConns(1)
	writeDB.SetConnMaxLifetime(0)

	ctx := context.Background()
	if err := configureAndVerifyDB(ctx, writeDB, cfg.nowFn().Unix()); err != nil {
		_ = writeDB.Close()
		return nil, err
	}

	// Tighten sidecar perms in case WAL init just created -wal/-shm.
	for _, p := range []string{dbPath, dbPath + "-wal", dbPath + "-shm"} {
		if err := tightenFileMode0600(p); err != nil {
			_ = writeDB.Close()
			return nil, fmt.Errorf("store: chmod db file: %w", err)
		}
	}

	readDB, err := sql.Open("sqlite", buildDSN(dbPath, true, false))
	if err != nil {
		_ = writeDB.Close()
		return nil, fmt.Errorf("store: open reader: %w", err)
	}
	readDB.SetMaxOpenConns(defaultReadPoolSize)
	readDB.SetMaxIdleConns(defaultReadPoolSize)
	readDB.SetConnMaxLifetime(0)

	if err := readDB.PingContext(ctx); err != nil {
		_ = readDB.Close()
		_ = writeDB.Close()
		return nil, fmt.Errorf("store: ping reader: %w", err)
	}

	return &Store{
		cacheDir:            absCache,
		dbPath:              dbPath,
		modulesDir:          modulesDir,
		worktreesDir:        worktreesDir,
		nowFn:               cfg.nowFn,
		touchInterval:       cfg.touchInterval,
		orphanTempGrace:     cfg.orphanTempGrace,
		incVacuumBatchPages: cfg.incVacuumBatchPages,
		writeDB:             writeDB,
		readDB:              readDB,
	}, nil
}

// atomicInitDB initializes a fresh schema v1 SQLite file under a tmp.* temp name
// (so a crash mid-init is reaped by SweepDeadWorktrees after orphanTempGrace)
// and publishes it to dbPath via os.Link so concurrent openers never see a
// partially initialized database lacking auto_vacuum=INCREMENTAL. On filesystems
// without hardlinks, the fallback rename is serialized behind an advisory lock.
func atomicInitDB(cacheDir, dbPath string, nowUnix int64) error {
	f, err := os.CreateTemp(cacheDir, "tmp.cache.sqlite.init-*")
	if err != nil {
		return err
	}
	tmpPath := f.Name()
	if cerr := f.Close(); cerr != nil {
		_ = os.Remove(tmpPath)
		return cerr
	}
	defer func() {
		_ = os.Remove(tmpPath)
		_ = os.Remove(tmpPath + "-journal")
		_ = os.Remove(tmpPath + "-wal")
		_ = os.Remove(tmpPath + "-shm")
	}()

	if err := os.Chmod(tmpPath, 0o600); err != nil {
		return err
	}

	db, err := sql.Open("sqlite", buildDSN(tmpPath, false, true))
	if err != nil {
		return err
	}
	db.SetMaxOpenConns(1)
	db.SetMaxIdleConns(1)

	ctx := context.Background()
	initErr := func() error {
		// auto_vacuum=INCREMENTAL must be applied BEFORE any page-allocating statement
		// (table creation or journal_mode switch).
		if _, err := db.ExecContext(ctx, "PRAGMA auto_vacuum = INCREMENTAL;"); err != nil {
			return err
		}
		if _, err := db.ExecContext(ctx, "PRAGMA foreign_keys = ON;"); err != nil {
			return err
		}
		if err := applySchemaV1(ctx, db, nowUnix); err != nil {
			return err
		}
		var av int
		if err := db.QueryRowContext(ctx, "PRAGMA auto_vacuum;").Scan(&av); err != nil {
			return err
		}
		if av != autoVacuumIncremental {
			return fmt.Errorf("expected auto_vacuum=%d (INCREMENTAL), got %d", autoVacuumIncremental, av)
		}
		// Persist WAL inside page 1 header BEFORE linking into place so concurrent
		// openers never collide trying to acquire an EXCLUSIVE lock for DELETE->WAL.
		// Closing this sole connection checkpoints and removes temporary -wal/-shm.
		var mode string
		if err := db.QueryRowContext(ctx, "PRAGMA journal_mode = WAL;").Scan(&mode); err != nil {
			return err
		}
		if !strings.EqualFold(mode, "wal") {
			return fmt.Errorf("expected journal_mode=wal, got %q", mode)
		}
		var busy, logFrames, checkpointed int
		if err := db.QueryRowContext(ctx, "PRAGMA wal_checkpoint(TRUNCATE);").Scan(&busy, &logFrames, &checkpointed); err != nil {
			return err
		}
		return nil
	}()
	closeErr := db.Close()
	if initErr != nil {
		return initErr
	}
	if closeErr != nil {
		return closeErr
	}

	if err := os.Chmod(tmpPath, 0o600); err != nil {
		return err
	}
	if err := syncPath(tmpPath); err != nil {
		return err
	}

	if err := os.Link(tmpPath, dbPath); err != nil {
		if errors.Is(err, os.ErrExist) {
			return nil
		}
		// Fallback for filesystems that reject hardlinks (e.g. exFAT/FAT):
		// serialize Lstat+Rename under an advisory flock so concurrent openers
		// never overwrite a freshly published database.
		lockPath := filepath.Join(cacheDir, "tmp.cache.sqlite.init.lock")
		if fErr := withAdvisoryLock(lockPath, func() error {
			if _, serr := os.Lstat(dbPath); serr == nil {
				return nil
			}
			if rerr := os.Rename(tmpPath, dbPath); rerr != nil {
				if _, serr := os.Lstat(dbPath); serr == nil {
					return nil
				}
				return rerr
			}
			return nil
		}); fErr != nil {
			if _, serr := os.Lstat(dbPath); serr == nil {
				return nil
			}
			return err
		}
	}
	syncDir(cacheDir)
	return nil
}

func configureAndVerifyDB(ctx context.Context, db *sql.DB, nowUnix int64) error {
	if _, err := db.ExecContext(ctx, fmt.Sprintf("PRAGMA busy_timeout = %d;", defaultBusyTimeoutMs)); err != nil {
		return fmt.Errorf("store: set busy_timeout: %w", err)
	}
	if _, err := db.ExecContext(ctx, "PRAGMA foreign_keys = ON;"); err != nil {
		return fmt.Errorf("store: set foreign_keys: %w", err)
	}
	if _, err := db.ExecContext(ctx, "PRAGMA synchronous = NORMAL;"); err != nil {
		return fmt.Errorf("store: set synchronous: %w", err)
	}

	var pageCount int
	if err := db.QueryRowContext(ctx, "PRAGMA page_count;").Scan(&pageCount); err != nil {
		return fmt.Errorf("store: read page_count: %w", err)
	}
	if pageCount == 0 {
		// Handle an empty pre-existing 0-byte file by configuring auto_vacuum before table creation.
		if _, err := db.ExecContext(ctx, "PRAGMA auto_vacuum = INCREMENTAL;"); err != nil {
			return fmt.Errorf("store: set auto_vacuum: %w", err)
		}
		if err := applySchemaV1(ctx, db, nowUnix); err != nil {
			return fmt.Errorf("store: apply schema v1: %w", err)
		}
	}

	var av int
	if err := db.QueryRowContext(ctx, "PRAGMA auto_vacuum;").Scan(&av); err != nil {
		return fmt.Errorf("store: check auto_vacuum: %w", err)
	}
	if av != autoVacuumIncremental {
		return fmt.Errorf("store: expected PRAGMA auto_vacuum=%d (INCREMENTAL), got %d", autoVacuumIncremental, av)
	}

	var mode string
	if err := db.QueryRowContext(ctx, "PRAGMA journal_mode;").Scan(&mode); err != nil {
		return fmt.Errorf("store: read journal_mode: %w", err)
	}
	if !strings.EqualFold(mode, "wal") {
		if err := db.QueryRowContext(ctx, "PRAGMA journal_mode = WAL;").Scan(&mode); err != nil {
			return fmt.Errorf("store: set journal_mode=WAL: %w", err)
		}
		if !strings.EqualFold(mode, "wal") {
			return fmt.Errorf("store: expected journal_mode=wal, got %q", mode)
		}
	}

	if err := ensureSchemaV1(ctx, db, nowUnix); err != nil {
		return err
	}
	return nil
}

func applySchemaV1(ctx context.Context, db *sql.DB, nowUnix int64) error {
	tx, err := db.BeginTx(ctx, nil)
	if err != nil {
		return err
	}
	defer func() { _ = tx.Rollback() }()

	if _, err := tx.ExecContext(ctx, schemaV1DDL); err != nil {
		return err
	}
	if _, err := tx.ExecContext(ctx,
		`INSERT OR IGNORE INTO schema_meta (id, version, updated_unix) VALUES (1, ?, ?)`,
		SchemaVersion, nowUnix,
	); err != nil {
		return err
	}
	if _, err := tx.ExecContext(ctx,
		`INSERT OR IGNORE INTO eviction_counters (id, evicted_total, evicted_under_24h) VALUES (1, 0, 0)`,
	); err != nil {
		return err
	}
	return tx.Commit()
}

func ensureSchemaV1(ctx context.Context, db *sql.DB, nowUnix int64) error {
	var version int
	err := db.QueryRowContext(ctx, `SELECT version FROM schema_meta WHERE id = 1`).Scan(&version)
	if err == nil {
		if version > SchemaVersion || version < 1 {
			return fmt.Errorf("%w: found v%d, supported v%d", ErrUnsupportedSchema, version, SchemaVersion)
		}
		// Still ensure idempotent presence of all tables/indexes/counter row only if any check is missing.
		var cnt int
		if err := db.QueryRowContext(ctx, `SELECT COUNT(*) FROM sqlite_master WHERE type = 'table' AND name IN ('schema_meta', 'proofs', 'modules', 'worktrees', 'eviction_counters', 'file_stamps')`).Scan(&cnt); err == nil && cnt == 6 {
			var counterRows int
			if err := db.QueryRowContext(ctx, `SELECT COUNT(*) FROM eviction_counters WHERE id = 1`).Scan(&counterRows); err == nil && counterRows == 1 {
				return nil
			}
		}
	}
	if err := applySchemaV1(ctx, db, nowUnix); err != nil {
		return fmt.Errorf("store: migrate schema v1: %w", err)
	}
	if err := db.QueryRowContext(ctx, `SELECT version FROM schema_meta WHERE id = 1`).Scan(&version); err != nil {
		return fmt.Errorf("store: verify schema_meta: %w", err)
	}
	if version != SchemaVersion {
		return fmt.Errorf("%w: found v%d, supported v%d", ErrUnsupportedSchema, version, SchemaVersion)
	}
	return nil
}

func buildDSN(dbPath string, readOnly, forInit bool) string {
	slash := filepath.ToSlash(dbPath)
	if !strings.HasPrefix(slash, "/") {
		slash = "/" + slash
	}
	q := url.Values{}
	q.Set("_busy_timeout", fmt.Sprintf("%d", defaultBusyTimeoutMs))
	q.Set("_foreign_keys", "ON")
	q.Set("_synchronous", "NORMAL")
	if forInit {
		q.Set("_auto_vacuum", "INCREMENTAL")
		q.Set("_journal_mode", "DELETE")
		q.Set("_txlock", "immediate")
	} else if readOnly {
		q.Set("_query_only", "ON")
	} else {
		// Using IMMEDIATE write transactions guarantees SQLite honours busy_timeout
		// instead of returning SQLITE_BUSY_SNAPSHOT immediately on lock upgrades.
		q.Set("_txlock", "immediate")
	}
	u := url.URL{
		Scheme:   "file",
		Path:     slash,
		RawQuery: q.Encode(),
	}
	return u.String()
}

// OpenReadOnly opens an existing <cacheDir>/cache.sqlite using a strictly
// read-only SQLite connection (mode=ro, _query_only=ON). It creates zero files
// or directories, skips chmod/migrations, and uses immutable=1 when no live WAL
// or SHM sidecar is present so read-only cache roots (0o555/0o444) work without
// leaving -wal/-shm sidecars. Returns os.ErrNotExist when cacheDir or
// cache.sqlite is absent.
//
// Read methods (Stats, GetProof, HasModule, GetModule, LoadFileStamps,
// SweepDeadWorktrees(dryRun=true), and Clean(DryRun=true)) work normally without
// updating last_used_unix; mutating methods return ErrReadOnly.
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
	dbInfo, err := os.Lstat(dbPath)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return nil, err
		}
		return nil, fmt.Errorf("store: stat db: %w", err)
	}
	if dbInfo.Mode()&os.ModeSymlink != 0 {
		return nil, fmt.Errorf("%w: database path %q is a symlink", ErrPathEscape, dbPath)
	}
	if dbInfo.IsDir() {
		return nil, fmt.Errorf("%w: database path %q is a directory", ErrInvalidPath, dbPath)
	}
	for _, sidecar := range []string{dbPath + "-wal", dbPath + "-shm"} {
		si, serr := os.Lstat(sidecar)
		if serr != nil {
			if errors.Is(serr, os.ErrNotExist) {
				continue
			}
			return nil, fmt.Errorf("store: stat sidecar: %w", serr)
		}
		if si.Mode()&os.ModeSymlink != 0 {
			return nil, fmt.Errorf("%w: sidecar path %q is a symlink", ErrPathEscape, sidecar)
		}
		if si.IsDir() {
			return nil, fmt.Errorf("%w: sidecar path %q is a directory", ErrInvalidPath, sidecar)
		}
	}

	readDB, version, err := openReadOnlySQLite(ctx, dbPath)
	if err != nil {
		return nil, err
	}
	if version < 1 || version > SchemaVersion {
		_ = readDB.Close()
		return nil, fmt.Errorf("%w: found v%d, supported v%d", ErrUnsupportedSchema, version, SchemaVersion)
	}

	cfg := resolveOpenConfig(opts)
	return &Store{
		cacheDir:            absCache,
		dbPath:              dbPath,
		modulesDir:          filepath.Join(absCache, ModulesDirName),
		worktreesDir:        filepath.Join(absCache, WorktreesDirName),
		nowFn:               cfg.nowFn,
		touchInterval:       cfg.touchInterval,
		orphanTempGrace:     cfg.orphanTempGrace,
		incVacuumBatchPages: cfg.incVacuumBatchPages,
		readDB:              readDB,
	}, nil
}

// StatsOffline returns a read-only StoreStats snapshot for an existing
// <cacheDir>/cache.sqlite without creating directories, changing permissions,
// opening a writer connection, or modifying database files on disk.
// Returns os.ErrNotExist when cache.sqlite is absent.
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

// StatusStatsOffline returns a fast read-only StoreStats snapshot for status
// reporting using SQLite metadata instead of walking <cacheDir>/modules/ and
// <cacheDir>/worktrees/. Only the SQLite database and its -wal/-shm sidecars
// are stat'd on disk; module footprint is summed from modules.alloc_bytes
// deduplicated by rel_dir. Returns os.ErrNotExist when cache.sqlite is absent.
func StatusStatsOffline(ctx context.Context, cacheDir string) (StoreStats, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	s, err := OpenReadOnly(ctx, cacheDir)
	if err != nil {
		return StoreStats{}, err
	}
	defer func() { _ = s.Close() }()
	return s.readStatusStatsLocked(ctx)
}

// DryRunCleanOffline previews Clean with DryRun forced on against an existing
// <cacheDir>/cache.sqlite using a strictly read-only SQLite connection (no
// directory creation, no chmod, no writer pool, no migration).
// Returns os.ErrNotExist when cache.sqlite is absent.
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

func openReadOnlySQLite(ctx context.Context, dbPath string) (*sql.DB, int, error) {
	openWith := func(immutable bool) (*sql.DB, int, error) {
		slash := filepath.ToSlash(dbPath)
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

	// When cache.sqlite has no non-empty -wal sidecar and no live -shm index,
	// open immutable=1 directly so reading never creates -wal/-shm sidecars or
	// fails on read-only (0o555/0o444) cache directories. When a live/uncheckpointed
	// WAL is present, open normal mode=ro so pending WAL frames are included.
	hasPendingWAL := false
	if wi, werr := os.Lstat(dbPath + "-wal"); werr == nil && wi.Size() > 0 {
		hasPendingWAL = true
	}
	hasSHM := false
	if _, serr := os.Lstat(dbPath + "-shm"); serr == nil {
		hasSHM = true
	}
	if !hasPendingWAL && !hasSHM {
		if idb, ver, iErr := openWith(true); iErr == nil {
			return idb, ver, nil
		}
	}
	db, ver, err := openWith(false)
	if err == nil {
		return db, ver, nil
	}
	if !hasPendingWAL {
		if idb, iver, iErr := openWith(true); iErr == nil {
			return idb, iver, nil
		}
	}
	return nil, 0, fmt.Errorf("store: open read-only db: %w", err)
}

// Close closes the underlying SQLite reader and writer connections.
// Calling Close multiple times is safe and idempotent.
func (s *Store) Close() error {
	if s == nil {
		return nil
	}
	s.opMu.Lock()
	defer s.opMu.Unlock()
	if s.closed {
		return nil
	}
	s.closed = true

	var readErr, writeErr error
	if s.readDB != nil {
		readErr = s.readDB.Close()
	}
	if s.writeDB != nil {
		writeErr = s.writeDB.Close()
	}
	if writeErr != nil {
		return writeErr
	}
	return readErr
}

// CacheDir returns the absolute path to the store's cache directory.
func (s *Store) CacheDir() string { return s.cacheDir }

// DBPath returns the path to <cacheDir>/cache.sqlite.
func (s *Store) DBPath() string { return s.dbPath }

// ModulesDir returns the path to <cacheDir>/modules.
func (s *Store) ModulesDir() string { return s.modulesDir }

// WorktreesDir returns the path to <cacheDir>/worktrees.
func (s *Store) WorktreesDir() string { return s.worktreesDir }

// ModuleDir resolves relDir inside <cacheDir>/modules, rejecting traversal and symlinks.
func (s *Store) ModuleDir(relDir string) (string, error) {
	if err := s.rlock(); err != nil {
		return "", err
	}
	defer s.opMu.RUnlock()
	return s.resolveModulePath(relDir)
}

// WorktreeDir resolves key inside <cacheDir>/worktrees, rejecting traversal and symlinks.
func (s *Store) WorktreeDir(key string) (string, error) {
	if err := s.rlock(); err != nil {
		return "", err
	}
	defer s.opMu.RUnlock()
	if err := validateWorktreeKey(key); err != nil {
		return "", err
	}
	target, err := resolveSubpath(s.worktreesDir, key)
	if err != nil {
		return "", err
	}
	if err := ensureNoSymlinkUnder(s.worktreesDir, target); err != nil {
		return "", err
	}
	return target, nil
}

func (s *Store) resolveModulePath(relDir string) (string, error) {
	relSlash, err := validateRelDir(relDir)
	if err != nil {
		return "", err
	}
	target, err := resolveSubpath(s.modulesDir, relSlash)
	if err != nil {
		return "", err
	}
	if err := ensureNoSymlinkUnder(s.modulesDir, target); err != nil {
		return "", err
	}
	return target, nil
}

func (s *Store) now() time.Time {
	return s.nowFn()
}

func (s *Store) rlock() error {
	if s == nil {
		return ErrClosed
	}
	s.opMu.RLock()
	if s.closed {
		s.opMu.RUnlock()
		return ErrClosed
	}
	return nil
}

func (s *Store) lock() error {
	if s == nil {
		return ErrClosed
	}
	s.opMu.Lock()
	if s.closed {
		s.opMu.Unlock()
		return ErrClosed
	}
	return nil
}

func (s *Store) rlockWrite() error {
	if err := s.rlock(); err != nil {
		return err
	}
	if s.writeDB == nil {
		s.opMu.RUnlock()
		return ErrReadOnly
	}
	return nil
}

func (s *Store) lockWrite() error {
	if err := s.lock(); err != nil {
		return err
	}
	if s.writeDB == nil {
		s.opMu.Unlock()
		return ErrReadOnly
	}
	return nil
}

// liveDiskBytes measures live allocated disk across cache.sqlite, -wal, -shm,
// and <cacheDir>/modules/ with (dev, ino) hardlink deduplication.
func (s *Store) liveDiskBytes() (int64, error) {
	return ComputeAllocBytes(
		s.dbPath,
		s.dbPath+"-wal",
		s.dbPath+"-shm",
		s.modulesDir,
	)
}

// Stats returns a read-only snapshot of disk usage, cached entry counts, and
// persistent eviction counters.
func (s *Store) Stats(ctx context.Context) (StoreStats, error) {
	if err := ctx.Err(); err != nil {
		return StoreStats{}, err
	}
	if err := s.rlock(); err != nil {
		return StoreStats{}, err
	}
	defer s.opMu.RUnlock()

	return s.readStatsLocked(ctx)
}

func (s *Store) readStatusStatsLocked(ctx context.Context) (StoreStats, error) {
	if err := ctx.Err(); err != nil {
		return StoreStats{}, err
	}
	if err := s.rlock(); err != nil {
		return StoreStats{}, err
	}
	defer s.opMu.RUnlock()

	var out StoreStats
	dbBytes, err := ComputeAllocBytes(s.dbPath, s.dbPath+"-wal", s.dbPath+"-shm")
	if err != nil {
		return StoreStats{}, err
	}
	out.DBBytes = dbBytes

	tx, err := s.readDB.BeginTx(ctx, &sql.TxOptions{ReadOnly: true})
	if err != nil {
		return StoreStats{}, err
	}
	defer func() { _ = tx.Rollback() }()

	if err := tx.QueryRowContext(ctx, `SELECT COUNT(*) FROM modules`).Scan(&out.CachedModules); err != nil {
		return StoreStats{}, err
	}
	if err := tx.QueryRowContext(ctx, `
		SELECT COALESCE(SUM(alloc_bytes), 0)
		FROM (SELECT MAX(alloc_bytes) AS alloc_bytes FROM modules GROUP BY rel_dir)
	`).Scan(&out.ModulesBytes); err != nil {
		return StoreStats{}, err
	}
	out.CacheDiskBytes = out.DBBytes + out.ModulesBytes

	if err := tx.QueryRowContext(ctx, `SELECT COUNT(*) FROM proofs`).Scan(&out.CachedProofs); err != nil {
		return StoreStats{}, err
	}
	if err := tx.QueryRowContext(ctx, `SELECT COUNT(*) FROM file_stamps`).Scan(&out.CachedFileStamps); err != nil {
		return StoreStats{}, err
	}
	if err := tx.QueryRowContext(ctx, `SELECT COUNT(*) FROM worktrees`).Scan(&out.TrackedWorktrees); err != nil {
		return StoreStats{}, err
	}
	if err := tx.QueryRowContext(ctx,
		`SELECT evicted_total, evicted_under_24h FROM eviction_counters WHERE id = 1`,
	).Scan(&out.EvictedTotal, &out.EvictedUnder24h); err != nil && !errors.Is(err, sql.ErrNoRows) {
		return StoreStats{}, err
	}
	if err := tx.QueryRowContext(ctx, `SELECT version FROM schema_meta WHERE id = 1`).Scan(&out.SchemaVersion); err != nil && !errors.Is(err, sql.ErrNoRows) {
		return StoreStats{}, err
	}
	if err := tx.QueryRowContext(ctx, `PRAGMA auto_vacuum;`).Scan(&out.AutoVacuum); err != nil {
		return StoreStats{}, err
	}
	if err := tx.QueryRowContext(ctx, `PRAGMA journal_mode;`).Scan(&out.JournalMode); err != nil {
		return StoreStats{}, err
	}
	return out, nil
}

func (s *Store) readStatsLocked(ctx context.Context) (StoreStats, error) {
	var out StoreStats

	seen := make(map[inodeKey]struct{}, 8)
	dbBytes, err := computeAllocBytesInto(seen, s.dbPath, s.dbPath+"-wal", s.dbPath+"-shm")
	if err != nil {
		return StoreStats{}, err
	}
	modBytes, err := computeAllocBytesInto(seen, s.modulesDir)
	if err != nil {
		return StoreStats{}, err
	}
	wtBytes, err := ComputeAllocBytes(s.worktreesDir)
	if err != nil {
		return StoreStats{}, err
	}
	out.DBBytes = dbBytes
	out.ModulesBytes = modBytes
	out.WorktreesBytes = wtBytes
	out.CacheDiskBytes = dbBytes + modBytes

	tx, err := s.readDB.BeginTx(ctx, &sql.TxOptions{ReadOnly: true})
	if err != nil {
		return StoreStats{}, err
	}
	defer func() { _ = tx.Rollback() }()

	if err := tx.QueryRowContext(ctx, `SELECT COUNT(*) FROM modules`).Scan(&out.CachedModules); err != nil {
		return StoreStats{}, err
	}
	if err := tx.QueryRowContext(ctx, `SELECT COUNT(*) FROM proofs`).Scan(&out.CachedProofs); err != nil {
		return StoreStats{}, err
	}
	if err := tx.QueryRowContext(ctx, `SELECT COUNT(*) FROM file_stamps`).Scan(&out.CachedFileStamps); err != nil {
		return StoreStats{}, err
	}
	if err := tx.QueryRowContext(ctx, `SELECT COUNT(*) FROM worktrees`).Scan(&out.TrackedWorktrees); err != nil {
		return StoreStats{}, err
	}
	if err := tx.QueryRowContext(ctx,
		`SELECT evicted_total, evicted_under_24h FROM eviction_counters WHERE id = 1`,
	).Scan(&out.EvictedTotal, &out.EvictedUnder24h); err != nil && !errors.Is(err, sql.ErrNoRows) {
		return StoreStats{}, err
	}
	if err := tx.QueryRowContext(ctx, `SELECT version FROM schema_meta WHERE id = 1`).Scan(&out.SchemaVersion); err != nil && !errors.Is(err, sql.ErrNoRows) {
		return StoreStats{}, err
	}
	if err := tx.QueryRowContext(ctx, `PRAGMA auto_vacuum;`).Scan(&out.AutoVacuum); err != nil {
		return StoreStats{}, err
	}
	if err := tx.QueryRowContext(ctx, `PRAGMA journal_mode;`).Scan(&out.JournalMode); err != nil {
		return StoreStats{}, err
	}
	return out, nil
}

func shouldTouch(nowUnix, lastUsedUnix int64, interval time.Duration) bool {
	if nowUnix <= lastUsedUnix {
		return false
	}
	if interval <= 0 {
		return true
	}
	// Round sub-second remainders up so integer-second comparison never weakens
	// the configured touch throttle.
	threshold := int64(interval / time.Second)
	if interval%time.Second != 0 {
		threshold++
	}
	return nowUnix-lastUsedUnix >= threshold
}
