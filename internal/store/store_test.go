package store

import (
	"bytes"
	"context"
	"crypto/sha256"
	"database/sql"
	"encoding/binary"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"
)

type fakeClock struct {
	mu  sync.Mutex
	now time.Time
}

func newFakeClock(unix int64) *fakeClock {
	return &fakeClock{now: time.Unix(unix, 0).UTC()}
}

func (c *fakeClock) Now() time.Time {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.now
}

func (c *fakeClock) Set(unix int64) {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.now = time.Unix(unix, 0).UTC()
}

func (c *fakeClock) Advance(d time.Duration) {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.now = c.now.Add(d)
}

// makeBlob produces deterministic incompressible-like bytes of length n so
// test sizes remain stable on filesystems with transparent compression.
func makeBlob(seed uint64, n int) []byte {
	out := make([]byte, n)
	var buf [16]byte
	binary.LittleEndian.PutUint64(buf[0:8], seed)
	for off := 0; off < n; off += sha256.Size {
		binary.LittleEndian.PutUint64(buf[8:16], uint64(off))
		sum := sha256.Sum256(buf[:])
		copy(out[off:], sum[:])
	}
	return out
}

func writeModuleBundle(t *testing.T, s *Store, relDir string, seed uint64, size int) int64 {
	t.Helper()
	dir, err := s.ModuleDir(relDir)
	if err != nil {
		t.Fatalf("ModuleDir(%q): %v", relDir, err)
	}
	if err := os.MkdirAll(dir, 0o700); err != nil {
		t.Fatalf("mkdir %q: %v", dir, err)
	}
	filePath := filepath.Join(dir, "module.olean")
	if err := os.WriteFile(filePath, makeBlob(seed, size), 0o600); err != nil {
		t.Fatalf("write %q: %v", filePath, err)
	}
	alloc, err := ComputeAllocBytes(dir)
	if err != nil {
		t.Fatalf("ComputeAllocBytes(%q): %v", dir, err)
	}
	return alloc
}

func proofTimestamps(t *testing.T, s *Store, key string) (lastUsed, created int64) {
	t.Helper()
	if err := s.readDB.QueryRow(`SELECT last_used_unix, created_unix FROM proofs WHERE key = ?`, key).Scan(&lastUsed, &created); err != nil {
		t.Fatalf("query proof %q timestamps: %v", key, err)
	}
	return lastUsed, created
}

func moduleTimestamps(t *testing.T, s *Store, key string) (lastUsed, created int64) {
	t.Helper()
	if err := s.readDB.QueryRow(`SELECT last_used_unix, created_unix FROM modules WHERE key = ?`, key).Scan(&lastUsed, &created); err != nil {
		t.Fatalf("query module %q timestamps: %v", key, err)
	}
	return lastUsed, created
}

func pragmaInt(t *testing.T, db *sql.DB, name string) int {
	t.Helper()
	var v int
	if err := db.QueryRow("PRAGMA " + name + ";").Scan(&v); err != nil {
		t.Fatalf("PRAGMA %s: %v", name, err)
	}
	return v
}

func pragmaStr(t *testing.T, db *sql.DB, name string) string {
	t.Helper()
	var v string
	if err := db.QueryRow("PRAGMA " + name + ";").Scan(&v); err != nil {
		t.Fatalf("PRAGMA %s: %v", name, err)
	}
	return v
}

func TestOpenPragmasPermsAndRestartPersistence(t *testing.T) {
	ctx := context.Background()
	cacheDir := filepath.Join(t.TempDir(), "cache")
	clk := newFakeClock(1_700_000_000)

	s, err := Open(cacheDir, WithNow(clk.Now))
	if err != nil {
		t.Fatalf("Open: %v", err)
	}

	if runtime.GOOS != "windows" {
		for _, dir := range []string{s.CacheDir(), s.ModulesDir(), s.WorktreesDir()} {
			st, err := os.Stat(dir)
			if err != nil {
				t.Fatalf("stat %q: %v", dir, err)
			}
			if got := st.Mode().Perm(); got != 0o700 {
				t.Errorf("dir %q perm = %o, want 0700", dir, got)
			}
		}
		st, err := os.Stat(s.DBPath())
		if err != nil {
			t.Fatalf("stat db: %v", err)
		}
		if got := st.Mode().Perm(); got != 0o600 {
			t.Errorf("db perm = %o, want 0600", got)
		}
	}

	if av := pragmaInt(t, s.writeDB, "auto_vacuum"); av != 2 {
		t.Fatalf("auto_vacuum = %d, want 2 (INCREMENTAL)", av)
	}
	if jm := strings.ToLower(pragmaStr(t, s.writeDB, "journal_mode")); jm != "wal" {
		t.Fatalf("journal_mode = %q, want wal", jm)
	}
	if syncMode := pragmaInt(t, s.writeDB, "synchronous"); syncMode != 1 {
		t.Fatalf("synchronous = %d, want 1 (NORMAL)", syncMode)
	}
	if fk := pragmaInt(t, s.writeDB, "foreign_keys"); fk != 1 {
		t.Fatalf("foreign_keys = %d, want 1 (ON)", fk)
	}
	if bt := pragmaInt(t, s.writeDB, "busy_timeout"); bt != defaultBusyTimeoutMs {
		t.Fatalf("busy_timeout = %d, want %d", bt, defaultBusyTimeoutMs)
	}

	// Ensure no leftover atomic-init temp files remain.
	entries, err := os.ReadDir(cacheDir)
	if err != nil {
		t.Fatalf("ReadDir: %v", err)
	}
	for _, e := range entries {
		if strings.HasPrefix(e.Name(), "tmp.cache.sqlite.init-") {
			t.Fatalf("leftover init temp file %q", e.Name())
		}
	}

	if err := s.PutProof(ctx, "thm:foo", []byte("proof-bytes")); err != nil {
		t.Fatalf("PutProof: %v", err)
	}
	alloc := writeModuleBundle(t, s, "modA", 1, 8192)
	if err := s.RegisterModule(ctx, "modA", "modA", alloc); err != nil {
		t.Fatalf("RegisterModule: %v", err)
	}
	liveWT := filepath.Join(t.TempDir(), "wt1")
	if err := os.MkdirAll(liveWT, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := s.RecordWorktree(ctx, "wt1", liveWT); err != nil {
		t.Fatalf("RecordWorktree: %v", err)
	}

	if err := s.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}
	// Close is idempotent.
	if err := s.Close(); err != nil {
		t.Fatalf("second Close: %v", err)
	}
	if _, _, err := s.GetProof(ctx, "thm:foo"); !errors.Is(err, ErrClosed) {
		t.Fatalf("GetProof after Close err = %v, want ErrClosed", err)
	}
	if _, err := s.ModuleDir("modA"); !errors.Is(err, ErrClosed) {
		t.Fatalf("ModuleDir after Close err = %v, want ErrClosed", err)
	}
	if _, err := s.WorktreeDir("wt1"); !errors.Is(err, ErrClosed) {
		t.Fatalf("WorktreeDir after Close err = %v, want ErrClosed", err)
	}
	var nilStore *Store
	if err := nilStore.PutProof(ctx, "k", nil); !errors.Is(err, ErrClosed) {
		t.Fatalf("nilStore PutProof err = %v, want ErrClosed", err)
	}
	if _, err := nilStore.ModuleDir("modA"); !errors.Is(err, ErrClosed) {
		t.Fatalf("nilStore ModuleDir err = %v, want ErrClosed", err)
	}
	if _, err := nilStore.WorktreeDir("wt1"); !errors.Is(err, ErrClosed) {
		t.Fatalf("nilStore WorktreeDir err = %v, want ErrClosed", err)
	}

	// Reopen and confirm full persistence and preserved pragmas.
	s2, err := Open(cacheDir, WithNow(clk.Now))
	if err != nil {
		t.Fatalf("re-Open: %v", err)
	}
	defer func() { _ = s2.Close() }()

	stats, err := s2.Stats(ctx)
	if err != nil {
		t.Fatalf("Stats: %v", err)
	}
	if stats.SchemaVersion != SchemaVersion || stats.AutoVacuum != 2 || !strings.EqualFold(stats.JournalMode, "wal") {
		t.Fatalf("unexpected reopened stats: %+v", stats)
	}
	if stats.CachedProofs != 1 || stats.CachedModules != 1 || stats.TrackedWorktrees != 1 {
		t.Fatalf("expected counts 1/1/1 after reopen, got %+v", stats)
	}
	got, hit, err := s2.GetProof(ctx, "thm:foo")
	if err != nil || !hit || string(got) != "proof-bytes" {
		t.Fatalf("GetProof after reopen = (%q, %v, %v)", got, hit, err)
	}
}

func TestOpenEdgeCasesAndValidation(t *testing.T) {
	ctx := context.Background()

	// Empty cacheDir rejected.
	if _, err := Open("   "); !errors.Is(err, ErrInvalidPath) {
		t.Fatalf("Open blank err = %v, want ErrInvalidPath", err)
	}

	// Regular file as cacheDir rejected.
	fileRoot := filepath.Join(t.TempDir(), "notadir")
	if err := os.WriteFile(fileRoot, []byte("x"), 0o600); err != nil {
		t.Fatal(err)
	}
	if _, err := Open(fileRoot); !errors.Is(err, ErrInvalidPath) {
		t.Fatalf("Open file-as-dir err = %v, want ErrInvalidPath", err)
	}

	// Path containing spaces, #, ?, and % works cleanly via file: URI escaping.
	specialDir := filepath.Join(t.TempDir(), "dir with space #1 ?query %25")
	sSpecial, err := Open(specialDir)
	if err != nil {
		t.Fatalf("Open special path: %v", err)
	}
	if err := sSpecial.PutProof(ctx, "k1", []byte("ok")); err != nil {
		t.Fatalf("PutProof special path: %v", err)
	}
	if err := sSpecial.Close(); err != nil {
		t.Fatal(err)
	}

	// Pre-existing 0-byte cache.sqlite gets configured with auto_vacuum=INCREMENTAL.
	zeroDir := filepath.Join(t.TempDir(), "zerodb")
	if err := os.MkdirAll(zeroDir, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(zeroDir, DBFileName), nil, 0o600); err != nil {
		t.Fatal(err)
	}
	sZero, err := Open(zeroDir)
	if err != nil {
		t.Fatalf("Open 0-byte db: %v", err)
	}
	if av := pragmaInt(t, sZero.writeDB, "auto_vacuum"); av != 2 {
		t.Fatalf("0-byte db auto_vacuum = %d, want 2", av)
	}
	_ = sZero.Close()

	// Existing SQLite file created with auto_vacuum=NONE (0) must fail loudly.
	badAVDir := filepath.Join(t.TempDir(), "badav")
	if err := os.MkdirAll(badAVDir, 0o700); err != nil {
		t.Fatal(err)
	}
	rawDB, err := sql.Open("sqlite", filepath.Join(badAVDir, DBFileName))
	if err != nil {
		t.Fatal(err)
	}
	if _, err := rawDB.Exec(`PRAGMA auto_vacuum = NONE; CREATE TABLE t (x INTEGER);`); err != nil {
		t.Fatal(err)
	}
	_ = rawDB.Close()
	if _, err := Open(badAVDir); err == nil {
		t.Fatal("expected error when opening DB with auto_vacuum=NONE")
	}

	// Future schema_meta version rejected.
	futDir := filepath.Join(t.TempDir(), "future")
	sFut, err := Open(futDir)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := sFut.writeDB.Exec(`UPDATE schema_meta SET version = 99 WHERE id = 1`); err != nil {
		t.Fatal(err)
	}
	_ = sFut.Close()
	if _, err := Open(futDir); !errors.Is(err, ErrUnsupportedSchema) {
		t.Fatalf("Open future schema err = %v, want ErrUnsupportedSchema", err)
	}

	// Symlink cache.sqlite rejected.
	if runtime.GOOS != "windows" {
		symDir := filepath.Join(t.TempDir(), "symdb")
		if err := os.MkdirAll(symDir, 0o700); err != nil {
			t.Fatal(err)
		}
		outside := filepath.Join(t.TempDir(), "outside.sqlite")
		if err := os.WriteFile(outside, nil, 0o600); err != nil {
			t.Fatal(err)
		}
		if err := os.Symlink(outside, filepath.Join(symDir, DBFileName)); err != nil {
			t.Fatal(err)
		}
		if _, err := Open(symDir); !errors.Is(err, ErrPathEscape) {
			t.Fatalf("Open symlink db err = %v, want ErrPathEscape", err)
		}

		// Symlinked -wal sidecar rejected before opening DB.
		walDir := filepath.Join(t.TempDir(), "symwal")
		sw, err := Open(walDir)
		if err != nil {
			t.Fatal(err)
		}
		_ = sw.Close()
		if err := os.Symlink(outside, filepath.Join(walDir, DBFileName+"-wal")); err != nil {
			t.Fatal(err)
		}
		if _, err := Open(walDir); !errors.Is(err, ErrPathEscape) {
			t.Fatalf("Open symlink wal err = %v, want ErrPathEscape", err)
		}
	}
}

func TestConcurrentAtomicOpen(t *testing.T) {
	ctx := context.Background()
	cacheDir := filepath.Join(t.TempDir(), "raced-init")

	const n = 8
	var wg sync.WaitGroup
	errs := make(chan error, n)
	for i := 0; i < n; i++ {
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			s, err := Open(cacheDir)
			if err != nil {
				errs <- fmt.Errorf("opener %d: %w", id, err)
				return
			}
			defer func() { _ = s.Close() }()
			if err := s.PutProof(ctx, fmt.Sprintf("k-%d", id), []byte("v")); err != nil {
				errs <- fmt.Errorf("put %d: %w", id, err)
				return
			}
			stats, err := s.Stats(ctx)
			if err != nil {
				errs <- fmt.Errorf("stats %d: %w", id, err)
				return
			}
			if stats.AutoVacuum != 2 || !strings.EqualFold(stats.JournalMode, "wal") {
				errs <- fmt.Errorf("opener %d bad pragmas: %+v", id, stats)
			}
		}(i)
	}
	wg.Wait()
	close(errs)
	for err := range errs {
		t.Fatal(err)
	}

	s, err := Open(cacheDir)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()
	stats, err := s.Stats(ctx)
	if err != nil {
		t.Fatal(err)
	}
	if stats.CachedProofs != n {
		t.Fatalf("CachedProofs = %d, want %d", stats.CachedProofs, n)
	}
	dirEntries, err := os.ReadDir(cacheDir)
	if err != nil {
		t.Fatal(err)
	}
	for _, de := range dirEntries {
		if strings.HasPrefix(de.Name(), "tmp.cache.sqlite.init-") {
			t.Fatalf("leftover init temp file after race: %q", de.Name())
		}
	}
}

func TestProofCRUDAndThrottledTouch(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(1_000_000)
	dir := t.TempDir()

	s, err := Open(dir, WithNow(clk.Now)) // default touchInterval = 1h
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	if _, hit, err := s.GetProof(ctx, "missing"); err != nil || hit {
		t.Fatalf("missing GetProof = (hit=%v, err=%v), want (false, nil)", hit, err)
	}
	if err := s.PutProof(ctx, "", []byte("x")); !errors.Is(err, ErrInvalidKey) {
		t.Fatalf("empty key PutProof err = %v, want ErrInvalidKey", err)
	}
	if err := s.PutProof(ctx, "a\x00b", []byte("x")); !errors.Is(err, ErrInvalidKey) {
		t.Fatalf("NUL key PutProof err = %v, want ErrInvalidKey", err)
	}

	// Empty and nil payloads round-trip cleanly with NOT NULL constraint satisfied.
	if err := s.PutProof(ctx, "empty", nil); err != nil {
		t.Fatalf("PutProof nil: %v", err)
	}
	gotEmpty, hit, err := s.GetProof(ctx, "empty")
	if err != nil || !hit || gotEmpty == nil || len(gotEmpty) != 0 {
		t.Fatalf("empty GetProof = (%v, %v, %v)", gotEmpty, hit, err)
	}

	want := []byte{0x00, 0x01, 0xfe, 0xff, 'L', 'F', 'P', 'C'}
	if err := s.PutProof(ctx, "k1", want); err != nil {
		t.Fatalf("PutProof: %v", err)
	}
	got, hit, err := s.GetProof(ctx, "k1")
	if err != nil || !hit || !bytes.Equal(got, want) {
		t.Fatalf("GetProof = (%x, %v, %v)", got, hit, err)
	}
	// Mutate caller slice and confirm cached payload is isolated.
	got[0] = 0x99
	got2, _, err := s.GetProof(ctx, "k1")
	if err != nil || !bytes.Equal(got2, want) {
		t.Fatalf("payload mutated via caller slice: %x", got2)
	}

	// Advance 3599s (< 1h): GetProof MUST NOT write to SQLite.
	observer, err := sql.Open("sqlite", buildDSN(s.DBPath(), true, false))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = observer.Close() }()
	verBefore := pragmaInt(t, observer, "data_version")

	clk.Set(1_000_000 + 3599)
	if _, hit, err := s.GetProof(ctx, "k1"); err != nil || !hit {
		t.Fatalf("GetProof at +3599s: hit=%v err=%v", hit, err)
	}
	lastUsed, created := proofTimestamps(t, s, "k1")
	if lastUsed != 1_000_000 || created != 1_000_000 {
		t.Fatalf("expected throttled skip at +3599s, got last=%d created=%d", lastUsed, created)
	}
	if verAfter := pragmaInt(t, observer, "data_version"); verAfter != verBefore {
		t.Fatalf("expected zero writes during throttled hit: data_version %d -> %d", verBefore, verAfter)
	}

	// Advance to exact threshold (+3600s): GetProof MUST update last_used_unix.
	clk.Set(1_000_000 + 3600)
	if _, hit, err := s.GetProof(ctx, "k1"); err != nil || !hit {
		t.Fatalf("GetProof at +3600s: hit=%v err=%v", hit, err)
	}
	lastUsed, created = proofTimestamps(t, s, "k1")
	if lastUsed != 1_003_600 || created != 1_000_000 {
		t.Fatalf("expected touch at +3600s, got last=%d created=%d", lastUsed, created)
	}

	// Backward clock skew must never regress last_used_unix.
	clk.Set(1_000_000 + 100)
	if _, hit, err := s.GetProof(ctx, "k1"); err != nil || !hit {
		t.Fatalf("GetProof skew: hit=%v err=%v", hit, err)
	}
	lastUsed, _ = proofTimestamps(t, s, "k1")
	if lastUsed != 1_003_600 {
		t.Fatalf("backward clock regressed last_used_unix to %d", lastUsed)
	}

	// Upsert idempotency: replaces payload & last_used_unix, preserves created_unix.
	clk.Set(1_010_000)
	updated := []byte("new-payload-data")
	if err := s.PutProof(ctx, "k1", updated); err != nil {
		t.Fatalf("upsert PutProof: %v", err)
	}
	got3, hit, err := s.GetProof(ctx, "k1")
	if err != nil || !hit || !bytes.Equal(got3, updated) {
		t.Fatalf("post-upsert GetProof = (%q, %v, %v)", got3, hit, err)
	}
	lastUsed, created = proofTimestamps(t, s, "k1")
	if lastUsed != 1_010_000 || created != 1_000_000 {
		t.Fatalf("post-upsert timestamps = (%d, %d), want (1010000, 1000000)", lastUsed, created)
	}

	// DeleteProof existing & missing are both clean.
	if err := s.DeleteProof(ctx, "k1"); err != nil {
		t.Fatalf("DeleteProof: %v", err)
	}
	if err := s.DeleteProof(ctx, "k1"); err != nil {
		t.Fatalf("second DeleteProof: %v", err)
	}
	if _, hit, err := s.GetProof(ctx, "k1"); err != nil || hit {
		t.Fatalf("after delete GetProof = (hit=%v, err=%v)", hit, err)
	}
}

func TestCustomTouchIntervalAndModules(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(2_000_000)

	s, err := Open(t.TempDir(), WithNow(clk.Now), WithTouchInterval(10*time.Second))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	alloc := writeModuleBundle(t, s, "aa/mod1", 7, 4096)
	if err := s.RegisterModule(ctx, "mod:1", "aa/mod1", alloc); err != nil {
		t.Fatalf("RegisterModule: %v", err)
	}
	if ok, err := s.HasModule(ctx, "mod:1"); err != nil || !ok {
		t.Fatalf("HasModule = (%v, %v), want true", ok, err)
	}
	if ok, err := s.HasModule(ctx, "mod:missing"); err != nil || ok {
		t.Fatalf("HasModule missing = (%v, %v), want false", ok, err)
	}

	// Touch below threshold skips update.
	clk.Advance(9 * time.Second)
	hit, err := s.TouchModule(ctx, "mod:1")
	if err != nil || !hit {
		t.Fatalf("TouchModule = (%v, %v)", hit, err)
	}
	last, created := moduleTimestamps(t, s, "mod:1")
	if last != 2_000_000 || created != 2_000_000 {
		t.Fatalf("expected skip at +9s, got (%d, %d)", last, created)
	}

	// HasModule never touches even past threshold.
	clk.Advance(2 * time.Second) // +11s total
	if ok, err := s.HasModule(ctx, "mod:1"); err != nil || !ok {
		t.Fatalf("HasModule: %v %v", ok, err)
	}
	last, _ = moduleTimestamps(t, s, "mod:1")
	if last != 2_000_000 {
		t.Fatalf("HasModule mutated last_used_unix to %d", last)
	}

	// Touch at +11s updates.
	if hit, err := s.TouchModule(ctx, "mod:1"); err != nil || !hit {
		t.Fatalf("TouchModule at +11s: %v %v", hit, err)
	}
	last, created = moduleTimestamps(t, s, "mod:1")
	if last != 2_000_011 || created != 2_000_000 {
		t.Fatalf("expected touch at +11s, got (%d, %d)", last, created)
	}

	// Touch missing module returns (false, nil).
	if hit, err := s.TouchModule(ctx, "mod:missing"); err != nil || hit {
		t.Fatalf("TouchModule missing = (%v, %v)", hit, err)
	}

	// GetModule returns accurate entry.
	entry, ok, err := s.GetModule(ctx, "mod:1")
	if err != nil || !ok || entry.RelDir != "aa/mod1" || entry.AllocBytes != alloc {
		t.Fatalf("GetModule = (%+v, %v, %v)", entry, ok, err)
	}

	// DeleteModule removes target dir AND empty parent shard dir "aa", preserving modulesDir.
	if err := s.DeleteModule(ctx, "mod:1"); err != nil {
		t.Fatalf("DeleteModule: %v", err)
	}
	if _, err := os.Stat(filepath.Join(s.ModulesDir(), "aa")); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("expected empty shard parent dir pruned, err = %v", err)
	}
	if _, err := os.Stat(s.ModulesDir()); err != nil {
		t.Fatalf("modulesDir itself must survive: %v", err)
	}

	// Negative allocBytes rejected.
	if err := s.RegisterModule(ctx, "neg", "neg", -1); err == nil {
		t.Fatal("expected error for negative allocBytes")
	}
}

func TestPathTraversalAndSymlinkRejection(t *testing.T) {
	ctx := context.Background()
	root := t.TempDir()
	cacheDir := filepath.Join(root, "cache")
	outsideDir := filepath.Join(root, "escape-target")
	outsideFile := filepath.Join(outsideDir, "precious.txt")
	if err := os.MkdirAll(outsideDir, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(outsideFile, []byte("keep-me"), 0o600); err != nil {
		t.Fatal(err)
	}

	s, err := Open(cacheDir)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	badRelDirs := []string{
		"",
		".",
		"..",
		"../escape-target",
		"../../etc",
		"a/../b",
		"a/../../escape-target",
		"/etc/passwd",
		"a\\b",
		"a//b",
		"a/",
		"/a",
		"a\x00b",
	}
	for _, rel := range badRelDirs {
		if err := s.RegisterModule(ctx, "bad", rel, 0); err == nil {
			t.Errorf("RegisterModule(%q) unexpectedly succeeded", rel)
		}
		if _, err := s.ModuleDir(rel); err == nil {
			t.Errorf("ModuleDir(%q) unexpectedly succeeded", rel)
		}
	}

	// Bad worktree keys and relative paths rejected.
	for _, k := range []string{"", ".", "..", "a/b", "a\\b", "../wt"} {
		if err := s.RecordWorktree(ctx, k, outsideDir); err == nil {
			t.Errorf("RecordWorktree key %q unexpectedly succeeded", k)
		}
		if _, err := s.WorktreeDir(k); err == nil {
			t.Errorf("WorktreeDir key %q unexpectedly succeeded", k)
		}
	}
	if wtPath, err := s.WorktreeDir("wt-valid"); err != nil || wtPath != filepath.Join(s.WorktreesDir(), "wt-valid") {
		t.Fatalf("WorktreeDir(wt-valid) = (%q, %v)", wtPath, err)
	}
	if err := s.RecordWorktree(ctx, "wt1", "relative/path"); !errors.Is(err, ErrInvalidPath) {
		t.Fatalf("relative worktree path err = %v, want ErrInvalidPath", err)
	}

	// Tampered DB row with rel_dir = "../../escape-target" must fail safely on
	// EnforceBudget, Clean, Clean(DryRun), and DeleteModule WITHOUT deleting outsideFile.
	if _, err := s.writeDB.Exec(`
		INSERT INTO modules (key, rel_dir, alloc_bytes, last_used_unix, created_unix)
		VALUES ('tampered', '../../escape-target', 4096, 1, 1)
	`); err != nil {
		t.Fatal(err)
	}
	if _, err := s.EnforceBudget(ctx, 1, time.Unix(100, 0)); !errors.Is(err, ErrPathEscape) {
		t.Fatalf("EnforceBudget on tampered rel_dir err = %v, want ErrPathEscape", err)
	}
	if _, err := s.Clean(ctx, CleanOptions{RemoveModules: true, DryRun: true}); !errors.Is(err, ErrPathEscape) {
		t.Fatalf("Clean(DryRun) on tampered rel_dir err = %v, want ErrPathEscape", err)
	}
	if _, err := s.Clean(ctx, CleanOptions{RemoveModules: true}); !errors.Is(err, ErrPathEscape) {
		t.Fatalf("Clean on tampered rel_dir err = %v, want ErrPathEscape", err)
	}
	if err := s.DeleteModule(ctx, "tampered"); !errors.Is(err, ErrPathEscape) {
		t.Fatalf("DeleteModule on tampered rel_dir err = %v, want ErrPathEscape", err)
	}
	if data, err := os.ReadFile(outsideFile); err != nil || string(data) != "keep-me" {
		t.Fatalf("outside file damaged: err=%v data=%q", err, data)
	}
	if _, err := s.writeDB.Exec(`DELETE FROM modules WHERE key = 'tampered'`); err != nil {
		t.Fatal(err)
	}

	// Tampered dead worktree row key "../escape-target" rejected safely.
	if _, err := s.writeDB.Exec(`
		INSERT INTO worktrees (key, worktree_path, last_used_unix)
		VALUES ('../../escape-target', ?, 1)
	`, filepath.Join(root, "does-not-exist")); err != nil {
		t.Fatal(err)
	}
	if _, _, err := s.SweepDeadWorktrees(ctx, false); !errors.Is(err, ErrPathEscape) {
		t.Fatalf("SweepDeadWorktrees tampered key err = %v, want ErrPathEscape", err)
	}
	if _, err := os.ReadFile(outsideFile); err != nil {
		t.Fatalf("outside file deleted by tampered worktree key: %v", err)
	}
	if _, err := s.writeDB.Exec(`DELETE FROM worktrees`); err != nil {
		t.Fatal(err)
	}

	// Symlink component inside modulesDir pointing outside is rejected.
	if runtime.GOOS != "windows" {
		linkPath := filepath.Join(s.ModulesDir(), "symlink-mod")
		if err := os.Symlink(outsideDir, linkPath); err != nil {
			t.Fatal(err)
		}
		if err := s.RegisterModule(ctx, "sym", "symlink-mod/sub", 4096); !errors.Is(err, ErrPathEscape) {
			t.Fatalf("RegisterModule through symlink err = %v, want ErrPathEscape", err)
		}
		if _, err := s.Clean(ctx, CleanOptions{RemoveModules: true}); !errors.Is(err, ErrPathEscape) {
			t.Fatalf("Clean through symlink err = %v, want ErrPathEscape", err)
		}
		if _, err := os.ReadFile(outsideFile); err != nil {
			t.Fatalf("outside file deleted via symlink: %v", err)
		}
		_ = os.Remove(linkPath)
	}
}

func TestComputeAllocBytesHardlinkDedup(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("POSIX hardlink inode check requires Unix")
	}
	root := t.TempDir()
	dir := filepath.Join(root, "mods")
	if err := os.MkdirAll(dir, 0o700); err != nil {
		t.Fatal(err)
	}

	fileA := filepath.Join(dir, "a.olean")
	fileB := filepath.Join(dir, "b.olean")
	fileC := filepath.Join(dir, "c.olean")
	if err := os.WriteFile(fileA, makeBlob(1, 32*1024), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.Link(fileA, fileB); err != nil {
		t.Fatalf("os.Link: %v", err)
	}
	if err := os.WriteFile(fileC, makeBlob(2, 16*1024), 0o600); err != nil {
		t.Fatal(err)
	}

	sizeA, err := ComputeAllocBytes(fileA)
	if err != nil {
		t.Fatal(err)
	}
	if sizeA < 32*1024 {
		t.Fatalf("sizeA = %d, expected >= 32768", sizeA)
	}
	sizeC, err := ComputeAllocBytes(fileC)
	if err != nil {
		t.Fatal(err)
	}

	// Hardlink passed alongside original counts once.
	pair, err := ComputeAllocBytes(fileA, fileB)
	if err != nil {
		t.Fatal(err)
	}
	if pair != sizeA {
		t.Fatalf("ComputeAllocBytes(a, hardlink b) = %d, want %d (counted once!)", pair, sizeA)
	}

	// Directory containing a, hardlink b, and distinct c counts a once + c.
	dirSize, err := ComputeAllocBytes(dir)
	if err != nil {
		t.Fatal(err)
	}
	if dirSize != sizeA+sizeC {
		t.Fatalf("ComputeAllocBytes(dir) = %d, want %d", dirSize, sizeA+sizeC)
	}

	// Passing both fileA and dir together still counts fileA once.
	dupSize, err := ComputeAllocBytes(fileA, dir, filepath.Join(root, "nonexistent"))
	if err != nil {
		t.Fatal(err)
	}
	if dupSize != sizeA+sizeC {
		t.Fatalf("ComputeAllocBytes(fileA, dir, missing) = %d, want %d", dupSize, sizeA+sizeC)
	}

	// Symlink to outside large file must not be followed.
	outside := filepath.Join(root, "big.bin")
	if err := os.WriteFile(outside, makeBlob(3, 64*1024), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(outside, filepath.Join(dir, "link-out")); err != nil {
		t.Fatal(err)
	}
	withLink, err := ComputeAllocBytes(dir)
	if err != nil {
		t.Fatal(err)
	}
	if withLink != sizeA+sizeC {
		t.Fatalf("ComputeAllocBytes followed symlink: got %d, want %d", withLink, sizeA+sizeC)
	}
}

func TestSweepDeadWorktreesAndOrphanTemps(t *testing.T) {
	ctx := context.Background()
	root := t.TempDir()
	// Advance the injected clock far enough past OS creation time so the seeded
	// orphan dirs (and symlink tmp.link) satisfy defaultOrphanTempGrace = 1h.
	baseNow := time.Now().UTC()
	clk := &fakeClock{now: baseNow.Add(2 * time.Hour)}
	s, err := Open(filepath.Join(root, "cache"), WithNow(clk.Now))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	liveRepo := filepath.Join(root, "live-wt")
	deadRepo := filepath.Join(root, "dead-wt")
	if err := os.MkdirAll(liveRepo, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(deadRepo, 0o700); err != nil {
		t.Fatal(err)
	}

	if err := s.RecordWorktree(ctx, "live", liveRepo); err != nil {
		t.Fatal(err)
	}
	if err := s.RecordWorktree(ctx, "dead", deadRepo); err != nil {
		t.Fatal(err)
	}
	// Populate cache overlay dirs for both worktrees.
	liveOverlay := filepath.Join(s.WorktreesDir(), "live")
	deadOverlay := filepath.Join(s.WorktreesDir(), "dead")
	if err := os.MkdirAll(liveOverlay, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(deadOverlay, 0o700); err != nil {
		t.Fatal(err)
	}
	liveFile := filepath.Join(liveOverlay, "shared.olean")
	if err := os.WriteFile(liveFile, makeBlob(10, 16*1024), 0o600); err != nil {
		t.Fatal(err)
	}
	deadUnique := filepath.Join(deadOverlay, "unique.olean")
	if err := os.WriteFile(deadUnique, makeBlob(11, 24*1024), 0o600); err != nil {
		t.Fatal(err)
	}
	// Hardlink shared file into deadOverlay: deleting deadOverlay cannot reclaim its blocks.
	if runtime.GOOS != "windows" {
		if err := os.Link(liveFile, filepath.Join(deadOverlay, "shared-link.olean")); err != nil {
			t.Fatal(err)
		}
	}

	// Seed stale orphaned tmp.* / run.* under cacheDir, modulesDir, worktreesDir.
	orphanTop := filepath.Join(s.CacheDir(), "tmp.stale")
	orphanRun := filepath.Join(s.WorktreesDir(), "run.12345")
	orphanMod := filepath.Join(s.ModulesDir(), "tmp.partial")
	for _, d := range []string{orphanTop, orphanRun, orphanMod} {
		if err := os.MkdirAll(d, 0o700); err != nil {
			t.Fatal(err)
		}
	}
	if err := os.WriteFile(filepath.Join(orphanTop, "a.bin"), makeBlob(12, 8*1024), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(orphanMod, "b.bin"), makeBlob(13, 12*1024), 0o600); err != nil {
		t.Fatal(err)
	}
	// A registered module starting with "tmp." must NOT be swept as an orphan.
	regTmpAlloc := writeModuleBundle(t, s, "tmp.live-mod", 14, 8*1024)
	if err := s.RegisterModule(ctx, "tmp.live-mod", "tmp.live-mod", regTmpAlloc); err != nil {
		t.Fatal(err)
	}

	// A symlink named tmp.link inside cacheDir must unlink only the symlink, leaving target intact.
	outsideTarget := filepath.Join(root, "outside-keep.txt")
	if err := os.WriteFile(outsideTarget, []byte("precious"), 0o600); err != nil {
		t.Fatal(err)
	}
	orphanLink := filepath.Join(s.CacheDir(), "tmp.link")
	if runtime.GOOS != "windows" {
		if err := os.Symlink(outsideTarget, orphanLink); err != nil {
			t.Fatal(err)
		}
	}

	// Remove the real worktree directory for "dead".
	if err := os.RemoveAll(deadRepo); err != nil {
		t.Fatal(err)
	}

	deadUniqueAlloc, err := ComputeAllocBytes(deadUnique)
	if err != nil {
		t.Fatal(err)
	}
	orphanAlloc, err := ComputeAllocBytes(orphanTop, orphanMod)
	if err != nil {
		t.Fatal(err)
	}
	wantReclaimed := deadUniqueAlloc + orphanAlloc

	// DryRun first: zero mutations.
	dryFiles, dryBytes, err := s.SweepDeadWorktrees(ctx, true)
	if err != nil {
		t.Fatalf("SweepDeadWorktrees dryRun: %v", err)
	}
	if dryBytes != wantReclaimed {
		t.Fatalf("dryRun reclaimed = %d, want %d (shared hardlink must not be credited)", dryBytes, wantReclaimed)
	}
	if _, err := os.Stat(deadOverlay); err != nil {
		t.Fatalf("dryRun mutated deadOverlay: %v", err)
	}
	stats, err := s.Stats(ctx)
	if err != nil || stats.TrackedWorktrees != 2 {
		t.Fatalf("dryRun changed worktrees count: %+v err=%v", stats, err)
	}

	// Real sweep.
	files, reclaimed, err := s.SweepDeadWorktrees(ctx, false)
	if err != nil {
		t.Fatalf("SweepDeadWorktrees: %v", err)
	}
	if files != dryFiles || reclaimed != dryBytes {
		t.Fatalf("mismatch dryRun=(%d,%d) vs real=(%d,%d)", dryFiles, dryBytes, files, reclaimed)
	}

	for _, gone := range []string{deadOverlay, orphanTop, orphanRun, orphanMod} {
		if _, err := os.Stat(gone); !errors.Is(err, os.ErrNotExist) {
			t.Errorf("expected %q removed, err=%v", gone, err)
		}
	}
	if _, err := os.Stat(liveFile); err != nil {
		t.Errorf("live worktree file lost: %v", err)
	}
	if _, err := os.Stat(filepath.Join(s.ModulesDir(), "tmp.live-mod", "module.olean")); err != nil {
		t.Errorf("registered tmp.* module lost: %v", err)
	}
	if data, err := os.ReadFile(outsideTarget); err != nil || string(data) != "precious" {
		t.Errorf("orphan symlink target damaged: err=%v data=%q", err, data)
	}
	if runtime.GOOS != "windows" {
		if _, err := os.Lstat(orphanLink); !errors.Is(err, os.ErrNotExist) {
			t.Errorf("orphan symlink not removed: err=%v", err)
		}
	}
	stats, err = s.Stats(ctx)
	if err != nil || stats.TrackedWorktrees != 1 {
		t.Fatalf("post-sweep TrackedWorktrees = %d, want 1", stats.TrackedWorktrees)
	}
}

func TestEnforceBudgetNoOpAndNoIdleTimer(t *testing.T) {
	ctx := context.Background()
	// Ancient timestamp: 10 years ago.
	clk := newFakeClock(1_000_000)
	s, err := Open(t.TempDir(), WithNow(clk.Now))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	if err := s.PutProof(ctx, "ancient-proof", makeBlob(1, 32*1024)); err != nil {
		t.Fatal(err)
	}
	alloc := writeModuleBundle(t, s, "ancient-mod", 2, 32*1024)
	if err := s.RegisterModule(ctx, "ancient-mod", "ancient-mod", alloc); err != nil {
		t.Fatal(err)
	}

	now10YearsLater := time.Unix(1_000_000+10*365*86400, 0).UTC()

	// maxDiskBytes <= 0 is an unlimited no-op.
	for _, capBytes := range []int64{0, -1, -1000} {
		rep, err := s.EnforceBudget(ctx, capBytes, now10YearsLater)
		if err != nil {
			t.Fatalf("EnforceBudget(%d): %v", capBytes, err)
		}
		if rep.EvictedCount != 0 {
			t.Fatalf("EnforceBudget(%d) evicted %d entries, want 0", capBytes, rep.EvictedCount)
		}
	}

	// Under cap: ancient 10-year-old entries MUST remain untouched (no idle timer!).
	rep, err := s.EnforceBudget(ctx, 100<<20, now10YearsLater)
	if err != nil {
		t.Fatalf("EnforceBudget large cap: %v", err)
	}
	if rep.EvictedCount != 0 || rep.EvictedUnder24h != 0 {
		t.Fatalf("unexpected eviction under cap: %+v", rep)
	}
	stats, err := s.Stats(ctx)
	if err != nil {
		t.Fatal(err)
	}
	if stats.CachedProofs != 1 || stats.CachedModules != 1 || stats.EvictedTotal != 0 {
		t.Fatalf("ancient entries lost under cap: %+v", stats)
	}
}

func TestEnforceBudgetCrossTypeLRUAndUnder24hCounters(t *testing.T) {
	ctx := context.Background()
	root := t.TempDir()
	cacheDir := filepath.Join(root, "cache")
	const day = int64(86400)
	const nowUnix = int64(10_000_000)

	clk := newFakeClock(nowUnix)
	s, err := Open(cacheDir, WithNow(clk.Now), WithIncrementalVacuumBatch(8))
	if err != nil {
		t.Fatal(err)
	}

	// Dead worktree directory that should be reaped before evicting cache rows.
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
	if err := os.WriteFile(filepath.Join(deadOverlay, "scratch.bin"), makeBlob(99, 64*1024), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.RemoveAll(deadRepo); err != nil {
		t.Fatal(err)
	}

	// Seed interleaved modules and proofs with known exact ages relative to nowUnix:
	//   1. p-old-25h    (age = 25h   -> NOT under 24h)
	//   2. m-exact-24h  (age = 86400 -> NOT under 24h; boundary!)
	//   3. p-recent-1s  (age = 86399 -> UNDER 24h!)
	//   4. m-tie-a      (age = 100s, created older  -> UNDER 24h)
	//   5. m-tie-b      (age = 100s, created newer  -> kept if under budget)
	//   6. p-future     (clock skew: last_used = now + 500 -> newest unless evicted)
	const blobSz = 128 * 1024

	clk.Set(nowUnix - day - 3600) // 25h old
	if err := s.PutProof(ctx, "p-old-25h", makeBlob(1, blobSz)); err != nil {
		t.Fatal(err)
	}
	clk.Set(nowUnix - day) // exact 24h boundary (age == 86400 -> not < 86400)
	a1 := writeModuleBundle(t, s, "m-exact-24h", 2, blobSz)
	if err := s.RegisterModule(ctx, "m-exact-24h", "m-exact-24h", a1); err != nil {
		t.Fatal(err)
	}
	clk.Set(nowUnix - day + 1) // 86399s old -> UNDER 24h!
	if err := s.PutProof(ctx, "p-recent-1s", makeBlob(3, blobSz)); err != nil {
		t.Fatal(err)
	}
	// Tie on last_used_unix == nowUnix - 100; break ties by created_unix ASC, then key ASC.
	clk.Set(nowUnix - 500) // earlier created_unix
	a2 := writeModuleBundle(t, s, "m-tie-older-created", 4, blobSz)
	if err := s.RegisterModule(ctx, "m-tie-older-created", "m-tie-older-created", a2); err != nil {
		t.Fatal(err)
	}
	clk.Set(nowUnix - 100) // touch via re-register so last_used=now-100, created=now-500
	if err := s.RegisterModule(ctx, "m-tie-older-created", "m-tie-older-created", a2); err != nil {
		t.Fatal(err)
	}
	a3 := writeModuleBundle(t, s, "m-tie-newer-created", 5, blobSz)
	if err := s.RegisterModule(ctx, "m-tie-newer-created", "m-tie-newer-created", a3); err != nil {
		t.Fatal(err)
	}
	clk.Set(nowUnix + 500) // clock-skew future entry (newest)
	if err := s.PutProof(ctx, "p-future", makeBlob(6, blobSz)); err != nil {
		t.Fatal(err)
	}

	// Checkpoint so DB size starts clean and predictable (~3*128KiB DB + 3*128KiB modules = ~768KiB).
	if _, err := s.walCheckpointTruncate(ctx); err != nil {
		t.Fatal(err)
	}

	// Target cap: squarely between 2 surviving entries (~336 KiB incl. DB/shm
	// overhead) and 3 surviving entries (~464 KiB), forcing oldest 4 entries out:
	//   1. p-old-25h (age 90000 >= 86400 -> NOT under 24h)
	//   2. m-exact-24h (age 86400 >= 86400 -> NOT under 24h)
	//   3. p-recent-1s (age 86399 < 86400 -> UNDER 24h)
	//   4. m-tie-older-created (age 100 < 86400 -> UNDER 24h)
	// Remaining: m-tie-newer-created and p-future.
	budget := int64(400 * 1024)
	rep, err := s.EnforceBudget(ctx, budget, time.Unix(nowUnix, 0).UTC())
	if err != nil {
		t.Fatalf("EnforceBudget: %v", err)
	}

	if rep.DeadWorktreesRemoved != 1 {
		t.Fatalf("DeadWorktreesRemoved = %d, want 1", rep.DeadWorktreesRemoved)
	}
	if _, err := os.Stat(deadOverlay); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("dead overlay still exists: %v", err)
	}
	if rep.DiskBytesAfter > budget {
		t.Fatalf("DiskBytesAfter = %d, want <= %d", rep.DiskBytesAfter, budget)
	}
	if rep.EvictedCount != 4 || rep.EvictedProofs != 2 || rep.EvictedModules != 2 {
		t.Fatalf("unexpected eviction counts: %+v", rep)
	}
	if rep.EvictedUnder24h != 2 {
		t.Fatalf("EvictedUnder24h = %d, want 2 (p-recent-1s and m-tie-older-created only)", rep.EvictedUnder24h)
	}

	// Confirm the exact oldest 4 are gone and exact newest 2 survived!
	for _, goneProof := range []string{"p-old-25h", "p-recent-1s"} {
		if _, hit, err := s.GetProof(ctx, goneProof); err != nil || hit {
			t.Errorf("expected proof %q evicted, hit=%v err=%v", goneProof, hit, err)
		}
	}
	for _, goneMod := range []string{"m-exact-24h", "m-tie-older-created"} {
		if ok, err := s.HasModule(ctx, goneMod); err != nil || ok {
			t.Errorf("expected module %q evicted, ok=%v err=%v", goneMod, ok, err)
		}
		if _, err := os.Stat(filepath.Join(s.ModulesDir(), goneMod)); !errors.Is(err, os.ErrNotExist) {
			t.Errorf("module dir %q still exists on disk: %v", goneMod, err)
		}
	}
	if ok, err := s.HasModule(ctx, "m-tie-newer-created"); err != nil || !ok {
		t.Errorf("expected m-tie-newer-created preserved, ok=%v err=%v", ok, err)
	}
	if _, hit, err := s.GetProof(ctx, "p-future"); err != nil || !hit {
		t.Errorf("expected p-future preserved, hit=%v err=%v", hit, err)
	}

	// Now enforce a 1-byte cap to also evict the remaining 2 (including future clock-skew entry).
	rep2, err := s.EnforceBudget(ctx, 1, time.Unix(nowUnix, 0).UTC())
	if err != nil {
		t.Fatalf("EnforceBudget(1): %v", err)
	}
	if rep2.EvictedCount != 2 || rep2.EvictedUnder24h != 2 {
		t.Fatalf("expected remaining 2 evicted (both <24h incl. future skew), got %+v", rep2)
	}

	// Re-running on empty DB must terminate immediately with 0 evictions.
	rep3, err := s.EnforceBudget(ctx, 1, time.Unix(nowUnix, 0).UTC())
	if err != nil || rep3.EvictedCount != 0 {
		t.Fatalf("empty EnforceBudget(1) = (%+v, %v)", rep3, err)
	}

	// Persistent counters MUST survive Close() + Open().
	if err := s.Close(); err != nil {
		t.Fatal(err)
	}
	s2, err := Open(cacheDir)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s2.Close() }()
	stats, err := s2.Stats(ctx)
	if err != nil {
		t.Fatal(err)
	}
	if stats.EvictedTotal != 6 || stats.EvictedUnder24h != 4 {
		t.Fatalf("persisted counters = (total=%d, under24h=%d), want (6, 4)", stats.EvictedTotal, stats.EvictedUnder24h)
	}
}

func TestEnforceBudgetHardlinkedModules(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("POSIX hardlinks require Unix")
	}
	ctx := context.Background()
	clk := newFakeClock(5_000_000)
	s, err := Open(t.TempDir(), WithNow(clk.Now))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	// Create two modules sharing the exact same hardlinked 128 KiB file.
	d1, _ := s.ModuleDir("m1")
	d2, _ := s.ModuleDir("m2")
	if err := os.MkdirAll(d1, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(d2, 0o700); err != nil {
		t.Fatal(err)
	}
	f1 := filepath.Join(d1, "shared.olean")
	f2 := filepath.Join(d2, "shared.olean")
	if err := os.WriteFile(f1, makeBlob(1, 128*1024), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.Link(f1, f2); err != nil {
		t.Fatal(err)
	}
	if err := s.RegisterModule(ctx, "m1", "m1", 128*1024); err != nil {
		t.Fatal(err)
	}
	clk.Advance(time.Minute)
	if err := s.RegisterModule(ctx, "m2", "m2", 128*1024); err != nil {
		t.Fatal(err)
	}

	// Cap below the single shared file: deleting m1 alone keeps f2's inode alive,
	// so EnforceBudget must keep going and evict m2 too.
	rep, err := s.EnforceBudget(ctx, 64*1024, clk.Now())
	if err != nil {
		t.Fatalf("EnforceBudget: %v", err)
	}
	if rep.EvictedModules != 2 {
		t.Fatalf("EvictedModules = %d, want 2 (hardlink freed 0 bytes on first unlink)", rep.EvictedModules)
	}
	if modBytes, _ := ComputeAllocBytes(s.ModulesDir()); modBytes != 0 {
		t.Fatalf("expected modulesDir empty, got %d bytes", modBytes)
	}
}

func TestEnforceBudgetShrinksSQLiteAndTruncatesWAL(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(3_000_000)
	s, err := Open(t.TempDir(), WithNow(clk.Now), WithIncrementalVacuumBatch(16))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	const count = 12
	const blobSize = 64 * 1024
	blobs := make([][]byte, count)
	for i := 0; i < count; i++ {
		clk.Advance(time.Minute)
		blobs[i] = makeBlob(uint64(i+100), blobSize)
		if err := s.PutProof(ctx, fmt.Sprintf("p%02d", i), blobs[i]); err != nil {
			t.Fatalf("PutProof %d: %v", i, err)
		}
	}
	if _, err := s.walCheckpointTruncate(ctx); err != nil {
		t.Fatal(err)
	}

	dbBefore, err := os.Stat(s.DBPath())
	if err != nil {
		t.Fatal(err)
	}
	if dbBefore.Size() < 700*1024 {
		t.Fatalf("expected DB >= 700 KiB before eviction, got %d", dbBefore.Size())
	}

	const budget = int64(320 * 1024)
	rep, err := s.EnforceBudget(ctx, budget, clk.Now().Add(48*time.Hour))
	if err != nil {
		t.Fatalf("EnforceBudget: %v", err)
	}
	if rep.VacuumPagesReclaimed == 0 {
		t.Fatalf("expected incremental_vacuum to reclaim pages, got %+v", rep)
	}
	if rep.DiskBytesAfter > budget {
		t.Fatalf("DiskBytesAfter = %d, want <= %d", rep.DiskBytesAfter, budget)
	}

	dbAfter, err := os.Stat(s.DBPath())
	if err != nil {
		t.Fatal(err)
	}
	if dbAfter.Size() >= dbBefore.Size()/2 {
		t.Fatalf("cache.sqlite did not shrink: before=%d after=%d", dbBefore.Size(), dbAfter.Size())
	}
	if walInfo, err := os.Stat(s.DBPath() + "-wal"); err == nil && walInfo.Size() != 0 {
		t.Fatalf("expected WAL truncated to 0 bytes, got %d", walInfo.Size())
	}
	if fl := pragmaInt(t, s.writeDB, "freelist_count"); fl != 0 {
		t.Fatalf("expected freelist_count=0 after incremental_vacuum, got %d", fl)
	}
	if av := pragmaInt(t, s.writeDB, "auto_vacuum"); av != 2 {
		t.Fatalf("auto_vacuum changed to %d", av)
	}

	// Confirm the newest surviving proofs are intact byte-for-byte.
	kept := count - rep.EvictedProofs
	if kept < 3 {
		t.Fatalf("over-evicted: kept only %d of %d proofs", kept, count)
	}
	for i := rep.EvictedProofs; i < count; i++ {
		got, hit, err := s.GetProof(ctx, fmt.Sprintf("p%02d", i))
		if err != nil || !hit || !bytes.Equal(got, blobs[i]) {
			t.Fatalf("surviving proof p%02d corrupted or missing: hit=%v err=%v", i, hit, err)
		}
	}
}

func TestCleanCompactAndDryRun(t *testing.T) {
	ctx := context.Background()
	root := t.TempDir()
	clk := newFakeClock(4_000_000)
	s, err := Open(filepath.Join(root, "cache"), WithNow(clk.Now))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	// Seed proofs, sharded modules, and dead worktree.
	for i := 0; i < 10; i++ {
		if err := s.PutProof(ctx, fmt.Sprintf("thm-%d", i), makeBlob(uint64(i), 64*1024)); err != nil {
			t.Fatal(err)
		}
	}
	modAlloc := writeModuleBundle(t, s, "ab/modA", 42, 32*1024)
	if err := s.RegisterModule(ctx, "modA", "ab/modA", modAlloc); err != nil {
		t.Fatal(err)
	}
	deadRepo := filepath.Join(root, "gone-wt")
	if err := os.MkdirAll(deadRepo, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := s.RecordWorktree(ctx, "gone", deadRepo); err != nil {
		t.Fatal(err)
	}
	goneOverlay := filepath.Join(s.WorktreesDir(), "gone")
	if err := os.MkdirAll(goneOverlay, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(goneOverlay, "x.bin"), makeBlob(7, 16*1024), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.RemoveAll(deadRepo); err != nil {
		t.Fatal(err)
	}
	// Trigger DeleteProof on 7 rows to leave freelist pages inside cache.sqlite for Compact testing.
	for i := 0; i < 7; i++ {
		if err := s.DeleteProof(ctx, fmt.Sprintf("thm-%d", i)); err != nil {
			t.Fatal(err)
		}
	}
	if _, err := s.walCheckpointTruncate(ctx); err != nil {
		t.Fatal(err)
	}

	dbInfoBefore, err := os.Stat(s.DBPath())
	if err != nil {
		t.Fatal(err)
	}
	statsBefore, err := s.Stats(ctx)
	if err != nil {
		t.Fatal(err)
	}
	observer, err := sql.Open("sqlite", buildDSN(s.DBPath(), true, false))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = observer.Close() }()
	verBefore := pragmaInt(t, observer, "data_version")

	// DryRun with every option enabled MUST mutate zero bytes/rows/counters/files.
	dryRep, err := s.Clean(ctx, CleanOptions{
		RemoveProofs:        true,
		RemoveModules:       true,
		RemoveDeadWorktrees: true,
		Compact:             true,
		DryRun:              true,
	})
	if err != nil {
		t.Fatalf("Clean DryRun: %v", err)
	}
	if dryRep.Compacted {
		t.Fatal("DryRun must report Compacted=false")
	}
	if dryRep.ProofsRemoved != 3 || dryRep.ModulesRemoved != 1 || dryRep.DeadWorktrees != 1 {
		t.Fatalf("unexpected DryRun counts: %+v", dryRep)
	}
	if dryRep.FilesRemoved != 2 {
		t.Fatalf("DryRun FilesRemoved = %d, want 2 (1 module file + 1 worktree file)", dryRep.FilesRemoved)
	}
	if dryRep.ReclaimedBytes <= 0 || dryRep.DiskBytesAfter != dryRep.DiskBytesBefore {
		t.Fatalf("unexpected DryRun bytes: %+v", dryRep)
	}
	statsAfterDry, err := s.Stats(ctx)
	if err != nil {
		t.Fatal(err)
	}
	if statsAfterDry != statsBefore {
		t.Fatalf("DryRun altered stats: before=%+v after=%+v", statsBefore, statsAfterDry)
	}
	if verAfter := pragmaInt(t, observer, "data_version"); verAfter != verBefore {
		t.Fatalf("DryRun triggered DB write: data_version %d -> %d", verBefore, verAfter)
	}
	if _, err := os.Stat(filepath.Join(s.ModulesDir(), "ab", "modA", "module.olean")); err != nil {
		t.Fatalf("DryRun removed module file: %v", err)
	}
	if _, err := os.Stat(filepath.Join(goneOverlay, "x.bin")); err != nil {
		t.Fatalf("DryRun removed dead worktree file: %v", err)
	}

	// Compact-only (VACUUM) shrinks allocated DB size without removing the 3 remaining proofs.
	compactRep, err := s.Clean(ctx, CleanOptions{Compact: true})
	if err != nil {
		t.Fatalf("Clean Compact: %v", err)
	}
	if !compactRep.Compacted {
		t.Fatal("expected Compacted=true")
	}
	dbInfoAfterCompact, err := os.Stat(s.DBPath())
	if err != nil {
		t.Fatal(err)
	}
	if dbInfoAfterCompact.Size() >= dbInfoBefore.Size()/2 {
		t.Fatalf("VACUUM did not shrink DB: before=%d after=%d", dbInfoBefore.Size(), dbInfoAfterCompact.Size())
	}
	if av := pragmaInt(t, s.writeDB, "auto_vacuum"); av != 2 {
		t.Fatalf("VACUUM lost auto_vacuum=INCREMENTAL: got %d", av)
	}
	if jm := strings.ToLower(pragmaStr(t, s.writeDB, "journal_mode")); jm != "wal" {
		t.Fatalf("VACUUM lost journal_mode=wal: got %q", jm)
	}
	if runtime.GOOS != "windows" && dbInfoAfterCompact.Mode().Perm() != 0o600 {
		t.Fatalf("post-VACUUM perm = %o, want 0600", dbInfoAfterCompact.Mode().Perm())
	}
	// Verify all 3 remaining proofs still exist and pass byte checks.
	for i := 7; i < 10; i++ {
		got, hit, err := s.GetProof(ctx, fmt.Sprintf("thm-%d", i))
		if err != nil || !hit || !bytes.Equal(got, makeBlob(uint64(i), 64*1024)) {
			t.Fatalf("proof thm-%d lost across VACUUM: hit=%v err=%v", i, hit, err)
		}
	}

	// Now wipe modules, proofs, and dead worktrees (without changing eviction_counters!).
	fullRep, err := s.Clean(ctx, CleanOptions{
		RemoveProofs:        true,
		RemoveModules:       true,
		RemoveDeadWorktrees: true,
		Compact:             true,
	})
	if err != nil {
		t.Fatalf("full Clean: %v", err)
	}
	if fullRep.ProofsRemoved != 3 || fullRep.ModulesRemoved != 1 || fullRep.DeadWorktrees != 1 || fullRep.FilesRemoved != 2 {
		t.Fatalf("unexpected full Clean report: %+v", fullRep)
	}
	finalStats, err := s.Stats(ctx)
	if err != nil {
		t.Fatal(err)
	}
	if finalStats.CachedProofs != 0 || finalStats.CachedModules != 0 || finalStats.TrackedWorktrees != 0 {
		t.Fatalf("entries remain after full Clean: %+v", finalStats)
	}
	if finalStats.EvictedTotal != 0 || finalStats.EvictedUnder24h != 0 {
		t.Fatalf("manual Clean must not increment LRU eviction counters: %+v", finalStats)
	}
	if _, err := os.Stat(s.ModulesDir()); err != nil {
		t.Fatalf("modules root dir deleted: %v", err)
	}
}

func TestContextCancellation(t *testing.T) {
	s, err := Open(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	canceled, cancel := context.WithCancel(context.Background())
	cancel()

	checks := []struct {
		name string
		err  error
	}{
		{"PutProof", s.PutProof(canceled, "k", []byte("v"))},
		{"DeleteProof", s.DeleteProof(canceled, "k")},
		{"RegisterModule", s.RegisterModule(canceled, "m", "m", 0)},
		{"DeleteModule", s.DeleteModule(canceled, "m")},
		{"RecordWorktree", s.RecordWorktree(canceled, "w", "/tmp/w")},
	}
	for _, tc := range checks {
		if !errors.Is(tc.err, context.Canceled) {
			t.Errorf("%s err = %v, want context.Canceled", tc.name, tc.err)
		}
	}
	if _, _, err := s.GetProof(canceled, "k"); !errors.Is(err, context.Canceled) {
		t.Errorf("GetProof err = %v", err)
	}
	if _, err := s.TouchModule(canceled, "m"); !errors.Is(err, context.Canceled) {
		t.Errorf("TouchModule err = %v", err)
	}
	if _, err := s.HasModule(canceled, "m"); !errors.Is(err, context.Canceled) {
		t.Errorf("HasModule err = %v", err)
	}
	if _, _, err := s.GetModule(canceled, "m"); !errors.Is(err, context.Canceled) {
		t.Errorf("GetModule err = %v", err)
	}
	if _, _, err := s.SweepDeadWorktrees(canceled, false); !errors.Is(err, context.Canceled) {
		t.Errorf("SweepDeadWorktrees err = %v", err)
	}
	if _, err := s.EnforceBudget(canceled, 1024, time.Now()); !errors.Is(err, context.Canceled) {
		t.Errorf("EnforceBudget err = %v", err)
	}
	if _, err := s.Clean(canceled, CleanOptions{DryRun: true}); !errors.Is(err, context.Canceled) {
		t.Errorf("Clean err = %v", err)
	}
	if _, err := s.Stats(canceled); !errors.Is(err, context.Canceled) {
		t.Errorf("Stats err = %v", err)
	}
}

func TestEnforceBudgetReclaimsFreelistBeforeEvicting(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(7_000_000)
	s, err := Open(t.TempDir(), WithNow(clk.Now), WithIncrementalVacuumBatch(16))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	// Write 6 x 64 KiB proofs, then delete 4 so ~256 KiB sits on the freelist.
	for i := 0; i < 6; i++ {
		if err := s.PutProof(ctx, fmt.Sprintf("p%d", i), makeBlob(uint64(i), 64*1024)); err != nil {
			t.Fatal(err)
		}
	}
	for i := 0; i < 4; i++ {
		if err := s.DeleteProof(ctx, fmt.Sprintf("p%d", i)); err != nil {
			t.Fatal(err)
		}
	}
	if _, err := s.walCheckpointTruncate(ctx); err != nil {
		t.Fatal(err)
	}
	// Budget fits the 2 live proofs + overhead (~220 KiB), smaller than current
	// bloated DB (~440 KiB). Pre-eviction vacuum must save both live proofs.
	before, err := s.liveDiskBytes()
	if err != nil {
		t.Fatal(err)
	}
	budget := int64(260 * 1024)
	if before <= budget {
		t.Fatalf("setup error: bloated size %d already <= budget %d", before, budget)
	}
	rep, err := s.EnforceBudget(ctx, budget, clk.Now())
	if err != nil {
		t.Fatalf("EnforceBudget: %v", err)
	}
	if rep.EvictedCount != 0 {
		t.Fatalf("evicted %d live proofs instead of reclaiming freelist first: %+v", rep.EvictedCount, rep)
	}
	if rep.VacuumPagesReclaimed == 0 || rep.DiskBytesAfter > budget {
		t.Fatalf("expected freelist shrink below %d, got %+v", budget, rep)
	}
}

func TestEnforceBudgetDeterministicTieBreak(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(8_000_000)
	s, err := Open(t.TempDir(), WithNow(clk.Now))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	// Exact same last_used_unix and created_unix across three keys: tie-break by key ASC.
	const sz = 128 * 1024
	for _, k := range []string{"k-c", "k-a", "k-b"} {
		alloc := writeModuleBundle(t, s, k, uint64(k[2]), sz)
		if err := s.RegisterModule(ctx, k, k, alloc); err != nil {
			t.Fatal(err)
		}
	}
	// Put a proof sharing identical timestamp AND key "k-b": module sorts before proof ('module' < 'proof').
	if err := s.PutProof(ctx, "k-b", makeBlob(99, 64*1024)); err != nil {
		t.Fatal(err)
	}
	if _, err := s.walCheckpointTruncate(ctx); err != nil {
		t.Fatal(err)
	}

	gotBefore, err := s.liveDiskBytes()
	if err != nil {
		t.Fatal(err)
	}
	// Evict just one module (k-a, lexicographically first).
	rep1, err := s.EnforceBudget(ctx, gotBefore-1, clk.Now())
	if err != nil {
		t.Fatal(err)
	}
	if rep1.EvictedModules != 1 || rep1.EvictedProofs != 0 {
		t.Fatalf("expected 1 module evicted, got %+v", rep1)
	}
	if ok, _ := s.HasModule(ctx, "k-a"); ok {
		t.Fatal("expected k-a evicted first on identical timestamps")
	}

	// Next eviction picks module k-b before proof k-b and module k-c.
	after1, err := s.liveDiskBytes()
	if err != nil {
		t.Fatal(err)
	}
	rep2, err := s.EnforceBudget(ctx, after1-1, clk.Now())
	if err != nil {
		t.Fatal(err)
	}
	if rep2.EvictedModules != 1 || rep2.EvictedProofs != 0 {
		t.Fatalf("expected module k-b evicted before proof k-b, got %+v", rep2)
	}
	if ok, _ := s.HasModule(ctx, "k-b"); ok {
		t.Fatal("expected module k-b evicted second")
	}
	if _, hit, _ := s.GetProof(ctx, "k-b"); !hit {
		t.Fatal("expected proof k-b still preserved")
	}
	if ok, _ := s.HasModule(ctx, "k-c"); !ok {
		t.Fatal("expected module k-c still preserved")
	}
}

func TestSubSecondTouchInterval(t *testing.T) {
	if shouldTouch(100, 100, 500*time.Millisecond) {
		t.Fatal("same-second hit must not touch")
	}
	if !shouldTouch(101, 100, 500*time.Millisecond) {
		t.Fatal("500ms interval should touch after 1s elapsed")
	}
	if shouldTouch(101, 100, 1500*time.Millisecond) {
		t.Fatal("1500ms interval must round up to 2s and skip at +1s")
	}
	if !shouldTouch(102, 100, 1500*time.Millisecond) {
		t.Fatal("1500ms interval should touch at +2s")
	}
	if shouldTouch(100, 100, 0) {
		t.Fatal("zero interval with unchanged timestamp should skip no-op write")
	}
	if !shouldTouch(101, 100, 0) {
		t.Fatal("zero interval should touch on next second")
	}
}

func TestOldestCandidateUsesLRUIndexes(t *testing.T) {
	s, err := Open(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	rows, err := s.readDB.Query("EXPLAIN QUERY PLAN "+oldestCandidatesQuery, 1)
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
		t.Fatalf("query plan does not use idx_modules_lru:\n%s", joined)
	}
	if !strings.Contains(joined, "USING INDEX idx_proofs_lru") {
		t.Fatalf("query plan does not use idx_proofs_lru:\n%s", joined)
	}
	// Each inner subquery pulls at most 1 row via index without its own temp B-tree.
	if n := strings.Count(joined, "TEMP B-TREE"); n > 1 {
		t.Fatalf("expected at most 1 outer temp B-tree (2 rows), got %d:\n%s", n, joined)
	}
}

func TestEnforceBudgetTinyModulesDoNotOverEvictFromWALGrowth(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(9_000_000)
	s, err := Open(t.TempDir(), WithNow(clk.Now))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	// Seed 20 tiny modules (one 4 KiB block each, smaller than a single WAL
	// DELETE frame of ~8-16 KiB). Without checkpointing WAL on module deletes,
	// WAL growth masks the 4 KiB freed per deletion and drains the whole cache.
	const n = 20
	for i := 0; i < n; i++ {
		clk.Advance(time.Minute)
		name := fmt.Sprintf("tiny-%02d", i)
		alloc := writeModuleBundle(t, s, name, uint64(i+50), 1024)
		if err := s.RegisterModule(ctx, name, name, alloc); err != nil {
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
	oneModAlloc, err := ComputeAllocBytes(filepath.Join(s.ModulesDir(), "tiny-00"))
	if err != nil || oneModAlloc == 0 {
		t.Fatalf("unexpected tiny module alloc %d (err=%v)", oneModAlloc, err)
	}

	// Set budget to drop only ~2 tiny modules.
	budget := before - 2*oneModAlloc
	rep, err := s.EnforceBudget(ctx, budget, clk.Now())
	if err != nil {
		t.Fatalf("EnforceBudget: %v", err)
	}
	if rep.DiskBytesAfter > budget {
		t.Fatalf("DiskBytesAfter = %d > budget %d", rep.DiskBytesAfter, budget)
	}
	if rep.EvictedModules < 2 || rep.EvictedModules > 4 {
		t.Fatalf("expected 2..4 tiny modules evicted (WAL checkpointed), got %d (%+v)", rep.EvictedModules, rep)
	}
	stats, err := s.Stats(ctx)
	if err != nil {
		t.Fatal(err)
	}
	if stats.CachedModules != n-rep.EvictedModules {
		t.Fatalf("CachedModules = %d, want %d", stats.CachedModules, n-rep.EvictedModules)
	}
	// Newest modules must remain untouched.
	if ok, err := s.HasModule(ctx, fmt.Sprintf("tiny-%02d", n-1)); err != nil || !ok {
		t.Fatalf("newest tiny module wrongly evicted: ok=%v err=%v", ok, err)
	}
}

func TestOrphanTempGracePreservesFreshEntries(t *testing.T) {
	ctx := context.Background()
	now := time.Now().UTC().Truncate(time.Second)
	clk := &fakeClock{now: now}
	const grace = time.Hour

	s, err := Open(t.TempDir(), WithNow(clk.Now), WithOrphanTempGrace(grace))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	// 1. Fresh top-level tmp.inflight (10m old < 1h grace) must survive.
	freshDir := filepath.Join(s.CacheDir(), "tmp.inflight")
	if err := os.MkdirAll(freshDir, 0o700); err != nil {
		t.Fatal(err)
	}
	freshFile := filepath.Join(freshDir, "part.bin")
	if err := os.WriteFile(freshFile, makeBlob(1, 4096), 0o600); err != nil {
		t.Fatal(err)
	}
	freshTime := now.Add(-10 * time.Minute)
	_ = os.Chtimes(freshFile, freshTime, freshTime)
	_ = os.Chtimes(freshDir, freshTime, freshTime)

	// 2. Old parent dir (2h old) containing a FRESH inner file (5m old) must survive.
	activeDir := filepath.Join(s.ModulesDir(), "run.active")
	if err := os.MkdirAll(activeDir, 0o700); err != nil {
		t.Fatal(err)
	}
	activeFile := filepath.Join(activeDir, "writing.olean")
	if err := os.WriteFile(activeFile, makeBlob(2, 4096), 0o600); err != nil {
		t.Fatal(err)
	}
	oldTime := now.Add(-2 * time.Hour)
	veryFresh := now.Add(-5 * time.Minute)
	_ = os.Chtimes(activeFile, veryFresh, veryFresh)
	_ = os.Chtimes(activeDir, oldTime, oldTime)

	// 3. Stale orphan tmp.stale (2h old >= 1h grace) MUST be reaped.
	staleDir := filepath.Join(s.WorktreesDir(), "tmp.stale")
	if err := os.MkdirAll(staleDir, 0o700); err != nil {
		t.Fatal(err)
	}
	staleFile := filepath.Join(staleDir, "old.bin")
	if err := os.WriteFile(staleFile, makeBlob(3, 8192), 0o600); err != nil {
		t.Fatal(err)
	}
	_ = os.Chtimes(staleFile, oldTime, oldTime)
	_ = os.Chtimes(staleDir, oldTime, oldTime)

	files, reclaimed, err := s.SweepDeadWorktrees(ctx, false)
	if err != nil {
		t.Fatalf("SweepDeadWorktrees: %v", err)
	}
	if files != 1 || reclaimed < 8192 {
		t.Fatalf("expected only staleFile removed, got files=%d bytes=%d", files, reclaimed)
	}
	if _, err := os.Stat(staleDir); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("stale dir survived sweep: %v", err)
	}
	if _, err := os.Stat(freshFile); err != nil {
		t.Fatalf("fresh tmp.inflight deleted inside grace window: %v", err)
	}
	if _, err := os.Stat(activeFile); err != nil {
		t.Fatalf("active run.active with fresh inner file deleted: %v", err)
	}

	// Verify EnforceBudget also honours orphanTempGrace relative to its now arg.
	if _, err := s.EnforceBudget(ctx, 100<<20, now); err != nil {
		t.Fatalf("EnforceBudget: %v", err)
	}
	if _, err := os.Stat(freshFile); err != nil {
		t.Fatalf("EnforceBudget deleted fresh tmp.inflight: %v", err)
	}
	if _, err := os.Stat(activeFile); err != nil {
		t.Fatalf("EnforceBudget deleted active run.active: %v", err)
	}

	// Advancing now past the grace window reaps both remaining entries cleanly.
	later := now.Add(grace)
	if _, err := s.EnforceBudget(ctx, 100<<20, later); err != nil {
		t.Fatalf("EnforceBudget(later): %v", err)
	}
	if _, err := os.Stat(freshDir); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("aged tmp.inflight should be reaped, err=%v", err)
	}
	if _, err := os.Stat(activeDir); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("aged run.active should be reaped, err=%v", err)
	}
}

func TestRegisterModuleReplacesDisplacedRelDir(t *testing.T) {
	ctx := context.Background()
	s, err := Open(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	a1 := writeModuleBundle(t, s, "aa/old", 1, 16*1024)
	if err := s.RegisterModule(ctx, "mod:k", "aa/old", a1); err != nil {
		t.Fatal(err)
	}
	a2 := writeModuleBundle(t, s, "bb/new", 2, 16*1024)
	if err := s.RegisterModule(ctx, "mod:k", "bb/new", a2); err != nil {
		t.Fatal(err)
	}
	if _, err := os.Stat(filepath.Join(s.ModulesDir(), "aa")); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("expected displaced aa/old directory removed, err=%v", err)
	}
	if _, err := os.Stat(filepath.Join(s.ModulesDir(), "bb", "new", "module.olean")); err != nil {
		t.Fatalf("new module bundle lost: %v", err)
	}

	// If another key still references bb/new, re-binding mod:k MUST preserve bb/new.
	if err := s.RegisterModule(ctx, "mod:other", "bb/new", a2); err != nil {
		t.Fatal(err)
	}
	a3 := writeModuleBundle(t, s, "cc/newest", 3, 16*1024)
	if err := s.RegisterModule(ctx, "mod:k", "cc/newest", a3); err != nil {
		t.Fatal(err)
	}
	if _, err := os.Stat(filepath.Join(s.ModulesDir(), "bb", "new", "module.olean")); err != nil {
		t.Fatalf("shared bb/new wrongly deleted while still referenced by mod:other: %v", err)
	}
}

func TestTouchWriteFailureDoesNotDropCacheHit(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(1_000_000)
	s, err := Open(t.TempDir(), WithNow(clk.Now))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	want := []byte("cached-proof-blob")
	if err := s.PutProof(ctx, "k", want); err != nil {
		t.Fatal(err)
	}
	alloc := writeModuleBundle(t, s, "m", 1, 4096)
	if err := s.RegisterModule(ctx, "m", "m", alloc); err != nil {
		t.Fatal(err)
	}

	// Simulate writer-side read-only/contention error during advisory touch refresh.
	if _, err := s.writeDB.Exec(`PRAGMA query_only = ON;`); err != nil {
		t.Fatal(err)
	}
	defer func() { _, _ = s.writeDB.Exec(`PRAGMA query_only = OFF;`) }()

	clk.Advance(2 * time.Hour)
	got, hit, err := s.GetProof(ctx, "k")
	if err != nil || !hit || !bytes.Equal(got, want) {
		t.Fatalf("GetProof dropped hit on touch write error: got=%q hit=%v err=%v", got, hit, err)
	}
	modHit, err := s.TouchModule(ctx, "m")
	if err != nil || !modHit {
		t.Fatalf("TouchModule dropped hit on touch write error: hit=%v err=%v", modHit, err)
	}
}

func TestPreExistingCacheDirPreservesMode(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("POSIX permission bits check requires Unix")
	}
	dir := filepath.Join(t.TempDir(), "existing")
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.Chmod(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	s, err := Open(dir)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	st, err := os.Stat(dir)
	if err != nil {
		t.Fatal(err)
	}
	if got := st.Mode().Perm(); got != 0o755 {
		t.Fatalf("pre-existing cacheDir perm modified: got %o, want 0755", got)
	}
	for _, sub := range []string{s.ModulesDir(), s.WorktreesDir()} {
		sst, err := os.Stat(sub)
		if err != nil {
			t.Fatal(err)
		}
		if got := sst.Mode().Perm(); got != 0o700 {
			t.Fatalf("store-owned subdir %q perm = %o, want 0700", sub, got)
		}
	}
	// Missing transient sidecar path returns nil cleanly (no ENOENT failure).
	if err := tightenFileMode0600(filepath.Join(dir, "cache.sqlite-wal-missing")); err != nil {
		t.Fatalf("tightenFileMode0600 missing path err = %v", err)
	}
}

func TestConcurrentSingleStoreAndMultiHandleNoBusy(t *testing.T) {
	ctx := context.Background()
	cacheDir := t.TempDir()

	// Part 1: heavy intra-process concurrency on one *Store instance (-race!).
	var tick atomic.Int64
	tick.Store(6_000_000)
	nowFn := func() time.Time {
		return time.Unix(tick.Add(1), 0).UTC()
	}
	s, err := Open(cacheDir, WithNow(nowFn), WithTouchInterval(0))
	if err != nil {
		t.Fatal(err)
	}

	const workers = 12
	const opsPerWorker = 40
	for id := 0; id < 3; id++ {
		for i := 0; i < 5; i++ {
			mk := fmt.Sprintf("m-%d-%d", id, i)
			if err := os.MkdirAll(filepath.Join(s.ModulesDir(), mk), 0o700); err != nil {
				t.Fatal(err)
			}
		}
	}
	errCh := make(chan error, workers*opsPerWorker)
	var wg sync.WaitGroup
	for w := 0; w < workers; w++ {
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			for i := 0; i < opsPerWorker; i++ {
				key := fmt.Sprintf("p-%d-%d", id%4, i%10)
				switch (id + i) % 5 {
				case 0:
					if err := s.PutProof(ctx, key, makeBlob(uint64(id*100+i), 1024)); err != nil {
						errCh <- fmt.Errorf("PutProof: %w", err)
						return
					}
				case 1:
					if _, _, err := s.GetProof(ctx, key); err != nil {
						errCh <- fmt.Errorf("GetProof: %w", err)
						return
					}
				case 2:
					mk := fmt.Sprintf("m-%d-%d", id%3, i%5)
					if err := s.RegisterModule(ctx, mk, mk, 4096); err != nil {
						errCh <- fmt.Errorf("RegisterModule: %w", err)
						return
					}
				case 3:
					mk := fmt.Sprintf("m-%d-%d", id%3, i%5)
					if _, err := s.TouchModule(ctx, mk); err != nil {
						errCh <- fmt.Errorf("TouchModule: %w", err)
						return
					}
				case 4:
					if _, err := s.Stats(ctx); err != nil {
						errCh <- fmt.Errorf("Stats: %w", err)
						return
					}
				}
			}
		}(w)
	}
	// Run parallel EnforceBudget sweeps while workers read/write.
	wg.Add(1)
	go func() {
		defer wg.Done()
		for i := 0; i < 6; i++ {
			if _, err := s.EnforceBudget(ctx, 2<<20, nowFn()); err != nil {
				errCh <- fmt.Errorf("EnforceBudget: %w", err)
				return
			}
		}
	}()
	wg.Wait()
	close(errCh)
	for err := range errCh {
		t.Fatalf("single-store concurrency failure: %v", err)
	}
	if err := s.Close(); err != nil {
		t.Fatal(err)
	}

	// Part 2: 4 independent *Store handles opened against the SAME cacheDir
	// simulating parallel worktree processes (verifies 0 SQLITE_BUSY errors!).
	const procs = 4
	stores := make([]*Store, procs)
	for p := 0; p < procs; p++ {
		st, err := Open(cacheDir, WithNow(nowFn), WithTouchInterval(time.Hour))
		if err != nil {
			t.Fatalf("multi-handle Open %d: %v", p, err)
		}
		stores[p] = st
	}
	defer func() {
		for _, st := range stores {
			_ = st.Close()
		}
	}()

	mhErr := make(chan error, procs*50)
	var wg2 sync.WaitGroup
	for p := 0; p < procs; p++ {
		wg2.Add(1)
		go func(id int, st *Store) {
			defer wg2.Done()
			for i := 0; i < 30; i++ {
				key := fmt.Sprintf("mh-%d-%d", id, i)
				if err := st.PutProof(ctx, key, []byte("ok-data")); err != nil {
					mhErr <- fmt.Errorf("proc %d PutProof %d: %w", id, i, err)
					return
				}
				if got, hit, err := st.GetProof(ctx, key); err != nil || !hit || string(got) != "ok-data" {
					mhErr <- fmt.Errorf("proc %d GetProof %d: hit=%v err=%v", id, i, hit, err)
					return
				}
				if _, err := st.Stats(ctx); err != nil {
					mhErr <- fmt.Errorf("proc %d Stats %d: %w", id, i, err)
					return
				}
			}
		}(p, stores[p])
	}
	wg2.Wait()
	close(mhErr)
	for err := range mhErr {
		t.Fatalf("multi-handle concurrency failure: %v", err)
	}
}

func TestOfflineReadOnlySnapshotAndDryRun(t *testing.T) {
	ctx := context.Background()

	t.Run("absent_db_returns_not_exist_without_creating_dir", func(t *testing.T) {
		absent := filepath.Join(t.TempDir(), "never-created")
		if _, err := StatsOffline(ctx, absent); !errors.Is(err, os.ErrNotExist) {
			t.Fatalf("StatsOffline err = %v, want os.ErrNotExist", err)
		}
		if _, err := DryRunCleanOffline(ctx, absent, CleanOptions{RemoveProofs: true}); !errors.Is(err, os.ErrNotExist) {
			t.Fatalf("DryRunCleanOffline err = %v, want os.ErrNotExist", err)
		}
		if _, err := os.Lstat(absent); !errors.Is(err, os.ErrNotExist) {
			t.Fatalf("offline read created absent dir: %v", err)
		}
	})

	t.Run("no_dir_creation_no_chmod_no_sidecar_residue", func(t *testing.T) {
		dir := filepath.Join(t.TempDir(), "ro-check")
		s, err := Open(dir)
		if err != nil {
			t.Fatal(err)
		}
		for i := 0; i < 3; i++ {
			if err := s.PutProof(ctx, fmt.Sprintf("p%d", i), makeBlob(uint64(i+1), 4096)); err != nil {
				t.Fatal(err)
			}
		}
		if _, err := s.walCheckpointTruncate(ctx); err != nil {
			t.Fatal(err)
		}
		if err := s.Close(); err != nil {
			t.Fatal(err)
		}
		// Ensure sidecar files are absent before verifying offline reads create none.
		_ = os.Remove(filepath.Join(dir, DBFileName+"-wal"))
		_ = os.Remove(filepath.Join(dir, DBFileName+"-shm"))
		// Delete empty modules/ and worktrees/ subdirs and give cache.sqlite mode 0644.
		if err := os.RemoveAll(filepath.Join(dir, ModulesDirName)); err != nil {
			t.Fatal(err)
		}
		if err := os.RemoveAll(filepath.Join(dir, WorktreesDirName)); err != nil {
			t.Fatal(err)
		}
		dbPath := filepath.Join(dir, DBFileName)
		if err := os.Chmod(dbPath, 0o644); err != nil {
			t.Fatal(err)
		}

		st, err := StatsOffline(ctx, dir)
		if err != nil {
			t.Fatalf("StatsOffline: %v", err)
		}
		if st.CachedProofs != 3 || st.CachedModules != 0 || st.CacheDiskBytes <= 0 {
			t.Fatalf("unexpected StatsOffline: %+v", st)
		}
		dry, err := DryRunCleanOffline(ctx, dir, CleanOptions{
			RemoveProofs:        true,
			RemoveModules:       true,
			RemoveDeadWorktrees: true,
			Compact:             true,
		})
		if err != nil {
			t.Fatalf("DryRunCleanOffline: %v", err)
		}
		if dry.ProofsRemoved != 3 || dry.Compacted {
			t.Fatalf("unexpected DryRunCleanOffline: %+v", dry)
		}
		if _, err := os.Lstat(filepath.Join(dir, ModulesDirName)); !errors.Is(err, os.ErrNotExist) {
			t.Fatalf("offline read recreated modules dir: %v", err)
		}
		if _, err := os.Lstat(filepath.Join(dir, WorktreesDirName)); !errors.Is(err, os.ErrNotExist) {
			t.Fatalf("offline read recreated worktrees dir: %v", err)
		}
		info, err := os.Lstat(dbPath)
		if err != nil {
			t.Fatal(err)
		}
		if runtime.GOOS != "windows" && info.Mode().Perm() != 0o644 {
			t.Fatalf("cache.sqlite mode changed: got %o, want 0644", info.Mode().Perm())
		}
		for _, sidecar := range []string{dbPath + "-wal", dbPath + "-shm"} {
			if _, serr := os.Lstat(sidecar); !errors.Is(serr, os.ErrNotExist) {
				t.Fatalf("offline read left sidecar %s: %v", sidecar, serr)
			}
		}
	})

	t.Run("read_only_dir_0555_and_db_0444", func(t *testing.T) {
		if runtime.GOOS == "windows" || os.Geteuid() == 0 {
			t.Skip("requires non-root POSIX permissions")
		}
		root := t.TempDir()
		dir := filepath.Join(root, "locked-cache")
		deadWT := filepath.Join(root, "gone-wt")
		if err := os.MkdirAll(deadWT, 0o700); err != nil {
			t.Fatal(err)
		}
		s, err := Open(dir)
		if err != nil {
			t.Fatal(err)
		}
		if err := s.PutProof(ctx, "k1", makeBlob(11, 8192)); err != nil {
			t.Fatal(err)
		}
		if err := s.PutProof(ctx, "k2", makeBlob(12, 8192)); err != nil {
			t.Fatal(err)
		}
		alloc := writeModuleBundle(t, s, "ab/mod1", 7, 4096)
		if err := s.RegisterModule(ctx, "mod1", "ab/mod1", alloc); err != nil {
			t.Fatal(err)
		}
		if err := s.RecordWorktree(ctx, "wtgone", deadWT); err != nil {
			t.Fatal(err)
		}
		if err := os.MkdirAll(filepath.Join(dir, WorktreesDirName, "wtgone"), 0o700); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, WorktreesDirName, "wtgone", "a.bin"), []byte("dead"), 0o600); err != nil {
			t.Fatal(err)
		}
		if err := os.RemoveAll(deadWT); err != nil {
			t.Fatal(err)
		}
		if err := s.Close(); err != nil {
			t.Fatal(err)
		}

		dbPath := filepath.Join(dir, DBFileName)
		t.Cleanup(func() {
			_ = os.Chmod(dir, 0o700)
			_ = os.Chmod(dbPath, 0o600)
		})
		if err := os.Chmod(dbPath, 0o444); err != nil {
			t.Fatal(err)
		}
		if err := os.Chmod(dir, 0o555); err != nil {
			t.Fatal(err)
		}

		st, err := StatsOffline(ctx, dir)
		if err != nil {
			t.Fatalf("StatsOffline on 0555 dir: %v", err)
		}
		if st.CachedProofs != 2 || st.CachedModules != 1 || st.CacheDiskBytes <= 0 {
			t.Fatalf("unexpected read-only stats: %+v", st)
		}
		dry, err := DryRunCleanOffline(ctx, dir, CleanOptions{
			RemoveProofs:        true,
			RemoveModules:       true,
			RemoveDeadWorktrees: true,
			Compact:             true,
		})
		if err != nil {
			t.Fatalf("DryRunCleanOffline on 0555 dir: %v", err)
		}
		if dry.ProofsRemoved != 2 || dry.ModulesRemoved != 1 || dry.DeadWorktrees != 1 || dry.Compacted {
			t.Fatalf("unexpected read-only dry-run report: %+v", dry)
		}
	})

	t.Run("reads_uncheckpointed_wal_frames", func(t *testing.T) {
		dir := t.TempDir()
		s, err := Open(dir)
		if err != nil {
			t.Fatal(err)
		}
		defer func() { _ = s.Close() }()
		if err := s.PutProof(ctx, "wal-row", makeBlob(99, 4096)); err != nil {
			t.Fatal(err)
		}
		st, err := StatsOffline(ctx, dir)
		if err != nil {
			t.Fatalf("StatsOffline with live WAL: %v", err)
		}
		if st.CachedProofs != 1 {
			t.Fatalf("expected CachedProofs=1 from WAL, got %+v", st)
		}
	})

	t.Run("rejects_symlink_db_and_sidecar", func(t *testing.T) {
		dir := t.TempDir()
		if err := os.Symlink(filepath.Join(t.TempDir(), "missing.sqlite"), filepath.Join(dir, DBFileName)); err != nil {
			t.Fatal(err)
		}
		if _, err := StatsOffline(ctx, dir); !errors.Is(err, ErrPathEscape) {
			t.Fatalf("symlink db err = %v, want ErrPathEscape", err)
		}

		dir2 := t.TempDir()
		s, err := Open(dir2)
		if err != nil {
			t.Fatal(err)
		}
		_ = s.Close()
		if err := os.Symlink(filepath.Join(t.TempDir(), "evil-wal"), filepath.Join(dir2, DBFileName+"-wal")); err != nil {
			t.Fatal(err)
		}
		if _, err := DryRunCleanOffline(ctx, dir2, CleanOptions{RemoveProofs: true}); !errors.Is(err, ErrPathEscape) {
			t.Fatalf("symlink -wal err = %v, want ErrPathEscape", err)
		}
	})

	t.Run("canceled_context", func(t *testing.T) {
		cctx, cancel := context.WithCancel(ctx)
		cancel()
		if _, err := StatsOffline(cctx, t.TempDir()); !errors.Is(err, context.Canceled) {
			t.Fatalf("expected context.Canceled, got %v", err)
		}
		if _, err := DryRunCleanOffline(cctx, t.TempDir(), CleanOptions{}); !errors.Is(err, context.Canceled) {
			t.Fatalf("expected context.Canceled, got %v", err)
		}
	})
}

func TestHasOverlappingModuleRefUsesIndexAndSemantics(t *testing.T) {
	ctx := context.Background()
	s, err := Open(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	// Verify query plan uses covering index idx_modules_rel_dir across depths.
	for _, relDir := range []string{"pkg", "ab/foo", "a/b/c/d"} {
		q, args := overlappingModuleRefQuery(relDir, "k-self")
		rows, err := s.readDB.Query("EXPLAIN QUERY PLAN "+q, args...)
		if err != nil {
			t.Fatalf("EXPLAIN QUERY PLAN(%q): %v", relDir, err)
		}
		var details []string
		for rows.Next() {
			var id, parent, notused int
			var detail string
			if err := rows.Scan(&id, &parent, &notused, &detail); err != nil {
				_ = rows.Close()
				t.Fatal(err)
			}
			details = append(details, detail)
		}
		if err := rows.Err(); err != nil {
			_ = rows.Close()
			t.Fatal(err)
		}
		_ = rows.Close()
		joined := strings.Join(details, "\n")
		if !strings.Contains(joined, "USING COVERING INDEX idx_modules_rel_dir") {
			t.Fatalf("plan for %q does not use covering index idx_modules_rel_dir:\n%s", relDir, joined)
		}
		if strings.Contains(joined, "SCAN modules") {
			t.Fatalf("plan for %q performs full scan:\n%s", relDir, joined)
		}
	}

	seed := [][2]string{
		{"k-foo", "ab/foo"},
		{"k-foobar", "ab/foobar"},
		{"k-foo0", "ab/foo0"},
		{"k-foo-bar", "ab/foo-bar"},
		{"k-foo-dot", "ab/foo.bar"},
		{"k-wild", "p%q/x_y"},
		{"k-wild-sib", "p123q/xAy"},
		{"k-tree-root", "tree/a"},
		{"k-tree-mid", "tree/a/b"},
		{"k-tree-leaf", "tree/a/b/c"},
	}
	for _, row := range seed {
		if err := os.MkdirAll(filepath.Join(s.ModulesDir(), filepath.FromSlash(row[1])), 0o700); err != nil {
			t.Fatal(err)
		}
		if err := s.RegisterModule(ctx, row[0], row[1], 1024); err != nil {
			t.Fatalf("RegisterModule(%q, %q): %v", row[0], row[1], err)
		}
	}

	tx, err := s.writeDB.BeginTx(ctx, nil)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = tx.Rollback() }()

	cases := []struct {
		name    string
		relDir  string
		exclude string
		want    bool
	}{
		{"sibling_foobar_and_foo0_no_overlap", "ab/foo", "k-foo", false},
		{"sibling_foobar_isolated", "ab/foobar", "k-foobar", false},
		{"sibling_foo0_isolated", "ab/foo0", "k-foo0", false},
		{"sibling_dash_isolated", "ab/foo-bar", "k-foo-bar", false},
		{"sibling_dot_isolated", "ab/foo.bar", "k-foo-dot", false},
		{"exact_other_key", "ab/foo", "k-other", true},
		{"descendant_of_existing", "ab/foo/sub", "k-other", true},
		{"ancestor_of_existing", "ab", "k-other", true},
		{"wildcard_no_false_match", "p%q/x_y", "k-wild", false},
		{"wildcard_sibling_no_false_match", "p123q/xAy", "k-wild-sib", false},
		{"wildcard_descendant_match", "p%q/x_y/sub", "k-other", true},
		{"wildcard_ancestor_match", "p%q", "k-other", true},
		{"tree_root_has_descendants", "tree/a", "k-tree-root", true},
		{"tree_mid_has_neighbors", "tree/a/b", "k-tree-mid", true},
		{"tree_leaf_has_ancestors", "tree/a/b/c", "k-tree-leaf", true},
		{"unrelated_miss", "zz/none", "k-other", false},
	}
	for _, tc := range cases {
		got, err := hasOverlappingModuleRef(ctx, tx, tc.relDir, tc.exclude)
		if err != nil {
			t.Fatalf("%s: err = %v", tc.name, err)
		}
		if got != tc.want {
			t.Fatalf("%s: hasOverlappingModuleRef(%q, %q) = %v, want %v", tc.name, tc.relDir, tc.exclude, got, tc.want)
		}
	}
}

func TestOpenAddsModulesRelDirIndexToExistingV1DB(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(5_000_000)
	dir := t.TempDir()

	s, err := Open(dir, WithNow(clk.Now))
	if err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(filepath.Join(s.ModulesDir(), "ab", "mod1"), 0o700); err != nil {
		t.Fatal(err)
	}
	if err := s.RegisterModule(ctx, "k1", "ab/mod1", 4096); err != nil {
		t.Fatal(err)
	}
	if _, err := s.writeDB.Exec(`UPDATE eviction_counters SET evicted_total = 7, evicted_under_24h = 2 WHERE id = 1`); err != nil {
		t.Fatal(err)
	}
	if _, err := s.writeDB.Exec(`DROP INDEX idx_modules_rel_dir`); err != nil {
		t.Fatal(err)
	}
	_ = s.Close()

	// Reopening a pre-existing schema v1 DB without idx_modules_rel_dir must
	// create the index idempotently without bumping schema_version or losing state.
	clk.Advance(time.Hour)
	s2, err := Open(dir, WithNow(clk.Now))
	if err != nil {
		t.Fatalf("reopen v1 DB: %v", err)
	}
	defer func() { _ = s2.Close() }()

	var idxCount int
	if err := s2.readDB.QueryRow(`SELECT COUNT(*) FROM sqlite_master WHERE type = 'index' AND name = 'idx_modules_rel_dir'`).Scan(&idxCount); err != nil {
		t.Fatal(err)
	}
	if idxCount != 1 {
		t.Fatalf("idx_modules_rel_dir count = %d, want 1", idxCount)
	}
	var ver int
	var updatedUnix int64
	if err := s2.readDB.QueryRow(`SELECT version, updated_unix FROM schema_meta WHERE id = 1`).Scan(&ver, &updatedUnix); err != nil {
		t.Fatal(err)
	}
	if ver != SchemaVersion || updatedUnix != 5_000_000 {
		t.Fatalf("schema_meta = (v%d, %d), want (v%d, 5000000)", ver, updatedUnix, SchemaVersion)
	}
	st, err := s2.Stats(ctx)
	if err != nil {
		t.Fatal(err)
	}
	if st.CachedModules != 1 || st.EvictedTotal != 7 || st.EvictedUnder24h != 2 {
		t.Fatalf("unexpected stats after v1 index migration: %+v", st)
	}
}

func TestCollapseNestedPaths(t *testing.T) {
	cases := []struct {
		name string
		in   []string
		want []string
	}{
		{
			name: "empty_and_blanks",
			in:   []string{"", ""},
			want: []string{},
		},
		{
			name: "dedup_and_nested_trees",
			in: []string{
				"/cache/a/b/c",
				"/cache/a/b",
				"/cache/a/b/",
				"/cache/a/./b",
				"/cache/a/b/d/e",
				"/cache/x/y",
			},
			want: []string{"/cache/a/b", "/cache/x/y"},
		},
		{
			name: "sibling_prefix_collisions",
			in: []string{
				"/m/ab/foo/sub",
				"/m/ab/foo",
				"/m/ab/foobar",
				"/m/ab/foo0",
				"/m/ab/foo-bar",
				"/m/ab/foo.bar",
				"/m/ab/foo_bar",
			},
			want: []string{
				"/m/ab/foo",
				"/m/ab/foo0",
				"/m/ab/foobar",
				"/m/ab/foo-bar",
				"/m/ab/foo.bar",
				"/m/ab/foo_bar",
			},
		},
		{
			name: "relative_and_root_paths",
			in:   []string{".", "a/b/c", "a/b", "a/bc", "/", "/x", "/x/y"},
			want: []string{".", "/", "/x", "a/b", "a/bc"},
		},
	}
	for _, tc := range cases {
		got := collapseNestedPaths(tc.in)
		if !slices.Equal(got, tc.want) {
			t.Fatalf("%s: collapseNestedPaths(%v) = %v, want %v", tc.name, tc.in, got, tc.want)
		}
	}
}

func worktreeRow(t *testing.T, s *Store, key string) (string, int64) {
	t.Helper()
	var path string
	var lastUsed int64
	if err := s.readDB.QueryRow(
		`SELECT worktree_path, last_used_unix FROM worktrees WHERE key = ?`, key,
	).Scan(&path, &lastUsed); err != nil {
		t.Fatalf("worktreeRow(%q): %v", key, err)
	}
	return path, lastUsed
}

func TestRecordWorktreeThrottledPreCheck(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(1_000_000)
	dir := t.TempDir()

	s, err := Open(dir, WithNow(clk.Now)) // default touchInterval = 1h
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	wt1 := filepath.Join(t.TempDir(), "wt1")
	wt2 := filepath.Join(t.TempDir(), "wt2")

	// Initial insert writes the row.
	if err := s.RecordWorktree(ctx, "wt1", wt1); err != nil {
		t.Fatalf("initial RecordWorktree: %v", err)
	}
	gotPath, lastUsed := worktreeRow(t, s, "wt1")
	if gotPath != filepath.Clean(wt1) || lastUsed != 1_000_000 {
		t.Fatalf("initial row = (%q, %d), want (%q, 1000000)", gotPath, lastUsed, filepath.Clean(wt1))
	}

	observer, err := sql.Open("sqlite", buildDSN(s.DBPath(), true, false))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = observer.Close() }()
	verBefore := pragmaInt(t, observer, "data_version")

	// Advance 3599s (< 1h): unchanged path (even uncleaned) MUST skip SQLite writes.
	clk.Set(1_000_000 + 3599)
	if err := s.RecordWorktree(ctx, "wt1", wt1+string(filepath.Separator)+"."); err != nil {
		t.Fatalf("throttled RecordWorktree: %v", err)
	}
	gotPath, lastUsed = worktreeRow(t, s, "wt1")
	if gotPath != filepath.Clean(wt1) || lastUsed != 1_000_000 {
		t.Fatalf("expected throttled skip at +3599s, got (%q, %d)", gotPath, lastUsed)
	}
	if verAfter := pragmaInt(t, observer, "data_version"); verAfter != verBefore {
		t.Fatalf("expected zero writes during throttled RecordWorktree: data_version %d -> %d", verBefore, verAfter)
	}

	// While another connection holds BEGIN IMMEDIATE (SQLite write lock),
	// a throttled RecordWorktree must return immediately without blocking.
	blockerDB, err := sql.Open("sqlite", buildDSN(s.DBPath(), false, false))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = blockerDB.Close() }()
	blockerConn, err := blockerDB.Conn(ctx)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = blockerConn.Close() }()
	if _, err := blockerConn.ExecContext(ctx, "BEGIN IMMEDIATE"); err != nil {
		t.Fatalf("BEGIN IMMEDIATE: %v", err)
	}
	unlocked := false
	defer func() {
		if !unlocked {
			_, _ = blockerConn.ExecContext(context.Background(), "ROLLBACK")
		}
	}()

	shortCtx, cancel := context.WithTimeout(ctx, 500*time.Millisecond)
	defer cancel()
	if err := s.RecordWorktree(shortCtx, "wt1", wt1); err != nil {
		t.Fatalf("throttled RecordWorktree blocked under BEGIN IMMEDIATE: %v", err)
	}
	if _, err := blockerConn.ExecContext(ctx, "ROLLBACK"); err != nil {
		t.Fatalf("ROLLBACK: %v", err)
	}
	unlocked = true

	// Path change within touchInterval writes immediately.
	clk.Set(1_000_000 + 100)
	if err := s.RecordWorktree(ctx, "wt1", wt2); err != nil {
		t.Fatalf("path-change RecordWorktree: %v", err)
	}
	gotPath, lastUsed = worktreeRow(t, s, "wt1")
	if gotPath != filepath.Clean(wt2) || lastUsed != 1_000_100 {
		t.Fatalf("after path change = (%q, %d), want (%q, 1000100)", gotPath, lastUsed, filepath.Clean(wt2))
	}

	// Advancing by exact touchInterval (+3600s) updates last_used_unix.
	clk.Set(1_000_100 + 3600)
	if err := s.RecordWorktree(ctx, "wt1", wt2); err != nil {
		t.Fatalf("post-interval RecordWorktree: %v", err)
	}
	gotPath, lastUsed = worktreeRow(t, s, "wt1")
	if gotPath != filepath.Clean(wt2) || lastUsed != 1_003_700 {
		t.Fatalf("at +3600s = (%q, %d), want (%q, 1003700)", gotPath, lastUsed, filepath.Clean(wt2))
	}

	// Backward clock skew with unchanged path skips without regressing last_used_unix.
	verBefore = pragmaInt(t, observer, "data_version")
	clk.Set(1_000_500)
	if err := s.RecordWorktree(ctx, "wt1", wt2); err != nil {
		t.Fatalf("backward-skew RecordWorktree: %v", err)
	}
	gotPath, lastUsed = worktreeRow(t, s, "wt1")
	if gotPath != filepath.Clean(wt2) || lastUsed != 1_003_700 {
		t.Fatalf("backward clock regressed row to (%q, %d)", gotPath, lastUsed)
	}
	if verAfter := pragmaInt(t, observer, "data_version"); verAfter != verBefore {
		t.Fatalf("expected zero writes on backward clock skew: data_version %d -> %d", verBefore, verAfter)
	}

	// Read-only store still returns ErrReadOnly even when the existing row
	// matches cleanPath and is within touchInterval.
	ro, err := OpenReadOnly(ctx, dir, WithNow(clk.Now))
	if err != nil {
		t.Fatalf("OpenReadOnly: %v", err)
	}
	defer func() { _ = ro.Close() }()
	if err := ro.RecordWorktree(ctx, "wt1", wt2); !errors.Is(err, ErrReadOnly) {
		t.Fatalf("ro.RecordWorktree on unchanged row = %v, want ErrReadOnly", err)
	}
}

func TestRecordWorktreeZeroTouchInterval(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(2_000_000)

	s, err := Open(t.TempDir(), WithNow(clk.Now), WithTouchInterval(0))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	wt := filepath.Join(t.TempDir(), "wt0")
	if err := s.RecordWorktree(ctx, "wt0", wt); err != nil {
		t.Fatalf("initial RecordWorktree: %v", err)
	}
	_, lastUsed := worktreeRow(t, s, "wt0")
	if lastUsed != 2_000_000 {
		t.Fatalf("initial last_used_unix = %d, want 2000000", lastUsed)
	}

	// Same-second call with unchanged path skips redundant write.
	observer, err := sql.Open("sqlite", buildDSN(s.DBPath(), true, false))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = observer.Close() }()
	verBefore := pragmaInt(t, observer, "data_version")
	if err := s.RecordWorktree(ctx, "wt0", wt); err != nil {
		t.Fatalf("same-second RecordWorktree: %v", err)
	}
	if verAfter := pragmaInt(t, observer, "data_version"); verAfter != verBefore {
		t.Fatalf("expected zero writes for same-second unchanged row: data_version %d -> %d", verBefore, verAfter)
	}

	// Next second writes immediately when touchInterval is 0.
	clk.Set(2_000_001)
	if err := s.RecordWorktree(ctx, "wt0", wt); err != nil {
		t.Fatalf("next-second RecordWorktree: %v", err)
	}
	_, lastUsed = worktreeRow(t, s, "wt0")
	if lastUsed != 2_000_001 {
		t.Fatalf("next-second last_used_unix = %d, want 2000001", lastUsed)
	}
}

func TestStatusStatsOfflineSkipsFileStampsScanAndPreservesContracts(t *testing.T) {
	ctx := context.Background()

	t.Run("matches_stats_except_file_stamps_and_avoids_btree_scan", func(t *testing.T) {
		dir := t.TempDir()
		s, err := Open(dir)
		if err != nil {
			t.Fatal(err)
		}
		if err := s.PutProof(ctx, "p1", makeBlob(1, 4096)); err != nil {
			t.Fatal(err)
		}
		if err := s.PutProof(ctx, "p2", makeBlob(2, 4096)); err != nil {
			t.Fatal(err)
		}
		alloc := writeModuleBundle(t, s, "ab/mod1", 3, 8192)
		if err := s.RegisterModule(ctx, "mod1", "ab/mod1", alloc); err != nil {
			t.Fatal(err)
		}
		wtPath := filepath.Join(t.TempDir(), "wt")
		if err := os.MkdirAll(wtPath, 0o700); err != nil {
			t.Fatal(err)
		}
		if err := s.RecordWorktree(ctx, "wt1", wtPath); err != nil {
			t.Fatal(err)
		}
		const stampCount = 12
		stamps := make([]FileStamp, stampCount)
		for i := range stamps {
			sum := sha256.Sum256([]byte(fmt.Sprintf("file-%d", i)))
			stamps[i] = FileStamp{
				Path:        fmt.Sprintf("/repo/Foo/Mod%02d.olean", i),
				SizeBytes:   int64(1024 + i),
				MtimeNS:     int64(1_700_000_000 + i),
				Ino:         uint64(100 + i),
				SHA256:      sum[:],
				ImportsJSON: `["Init","Lean"]`,
			}
		}
		if err := s.UpsertFileStamps(ctx, stamps); err != nil {
			t.Fatal(err)
		}
		if _, err := s.writeDB.ExecContext(ctx, `UPDATE eviction_counters SET evicted_total = 5, evicted_under_24h = 2 WHERE id = 1`); err != nil {
			t.Fatal(err)
		}

		live, err := s.Stats(ctx)
		if err != nil {
			t.Fatalf("Stats: %v", err)
		}
		if live.CachedFileStamps != stampCount {
			t.Fatalf("Stats.CachedFileStamps = %d, want %d", live.CachedFileStamps, stampCount)
		}
		if err := s.Close(); err != nil {
			t.Fatal(err)
		}

		offline, err := StatsOffline(ctx, dir)
		if err != nil {
			t.Fatalf("StatsOffline: %v", err)
		}
		if offline.CachedFileStamps != stampCount {
			t.Fatalf("StatsOffline.CachedFileStamps = %d, want %d", offline.CachedFileStamps, stampCount)
		}

		statusStats, err := StatusStatsOffline(ctx, dir)
		if err != nil {
			t.Fatalf("StatusStatsOffline: %v", err)
		}
		want := StatusStats{
			CacheDiskBytes:  offline.CacheDiskBytes,
			CachedModules:   offline.CachedModules,
			CachedProofs:    offline.CachedProofs,
			EvictedTotal:    offline.EvictedTotal,
			EvictedUnder24h: offline.EvictedUnder24h,
		}
		if statusStats != want {
			t.Fatalf("StatusStatsOffline = %+v, want %+v", statusStats, want)
		}
	})

	t.Run("absent_and_canceled", func(t *testing.T) {
		absent := filepath.Join(t.TempDir(), "absent")
		if _, err := StatusStatsOffline(ctx, absent); !errors.Is(err, os.ErrNotExist) {
			t.Fatalf("StatusStatsOffline(absent) err = %v, want os.ErrNotExist", err)
		}
		cctx, cancel := context.WithCancel(ctx)
		cancel()
		if _, err := StatusStatsOffline(cctx, t.TempDir()); !errors.Is(err, context.Canceled) {
			t.Fatalf("StatusStatsOffline(canceled) err = %v, want context.Canceled", err)
		}
	})

	t.Run("missing_file_stamps_table_errors_identically", func(t *testing.T) {
		dir := t.TempDir()
		s, err := Open(dir)
		if err != nil {
			t.Fatal(err)
		}
		dbPath := s.DBPath()
		if err := s.Close(); err != nil {
			t.Fatal(err)
		}
		rawDB, err := sql.Open("sqlite", buildDSN(dbPath, false, false))
		if err != nil {
			t.Fatal(err)
		}
		if _, err := rawDB.ExecContext(ctx, `DROP TABLE file_stamps`); err != nil {
			_ = rawDB.Close()
			t.Fatal(err)
		}
		if err := rawDB.Close(); err != nil {
			t.Fatal(err)
		}

		_, fullErr := StatsOffline(ctx, dir)
		_, statusErr := StatusStatsOffline(ctx, dir)
		if fullErr == nil || statusErr == nil {
			t.Fatalf("expected both to fail when file_stamps is missing: fullErr=%v statusErr=%v", fullErr, statusErr)
		}
		if fullErr.Error() != statusErr.Error() {
			t.Fatalf("missing file_stamps error mismatch:\n  StatsOffline:       %v\n  StatusStatsOffline: %v", fullErr, statusErr)
		}
	})

	t.Run("unreadable_worktrees_dir_errors_identically", func(t *testing.T) {
		if runtime.GOOS == "windows" || os.Geteuid() == 0 {
			t.Skip("requires non-root POSIX permissions")
		}
		dir := t.TempDir()
		s, err := Open(dir)
		if err != nil {
			t.Fatal(err)
		}
		wtDir := s.WorktreesDir()
		if err := s.Close(); err != nil {
			t.Fatal(err)
		}
		if err := os.Chmod(wtDir, 0o000); err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() {
			_ = os.Chmod(wtDir, 0o700)
		})

		_, fullErr := StatsOffline(ctx, dir)
		_, statusErr := StatusStatsOffline(ctx, dir)
		if !errors.Is(fullErr, os.ErrPermission) || !errors.Is(statusErr, os.ErrPermission) {
			t.Fatalf("expected permission errors: fullErr=%v statusErr=%v", fullErr, statusErr)
		}
		if fullErr.Error() != statusErr.Error() {
			t.Fatalf("unreadable worktrees error mismatch:\n  StatsOffline:       %v\n  StatusStatsOffline: %v", fullErr, statusErr)
		}
	})
}

func TestTouchModulesBatchingAndEdgeCases(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(3_000_000)
	dir := t.TempDir()
	s, err := Open(dir, WithNow(clk.Now), WithTouchInterval(10*time.Second))
	if err != nil {
		t.Fatalf("Open: %v", err)
	}
	defer func() { _ = s.Close() }()

	if missing, err := s.TouchModules(ctx, nil); err != nil || len(missing) != 0 {
		t.Fatalf("TouchModules(nil) = (%v, %v), want (nil, nil)", missing, err)
	}
	if _, err := s.TouchModules(ctx, []string{"ok", ""}); !errors.Is(err, ErrInvalidKey) {
		t.Fatalf("TouchModules invalid key err = %v, want ErrInvalidKey", err)
	}

	canceled, cancel := context.WithCancel(ctx)
	cancel()
	if _, err := s.TouchModules(canceled, []string{"k1"}); !errors.Is(err, context.Canceled) {
		t.Fatalf("TouchModules canceled err = %v, want context.Canceled", err)
	}

	ro, err := OpenReadOnly(ctx, dir)
	if err != nil {
		t.Fatalf("OpenReadOnly: %v", err)
	}
	defer func() { _ = ro.Close() }()
	if _, err := ro.TouchModules(ctx, []string{"k1"}); !errors.Is(err, ErrReadOnly) {
		t.Fatalf("OpenReadOnly TouchModules err = %v, want ErrReadOnly", err)
	}

	const total = 1050
	alloc := writeModuleBundle(t, s, "sh/mod", 1, 4096)
	nowUnix := clk.Now().Unix()
	tx, err := s.writeDB.BeginTx(ctx, nil)
	if err != nil {
		t.Fatal(err)
	}
	stmt, err := tx.PrepareContext(ctx, `INSERT INTO modules (key, rel_dir, alloc_bytes, last_used_unix, created_unix) VALUES (?, ?, ?, ?, ?)`)
	if err != nil {
		_ = tx.Rollback()
		t.Fatal(err)
	}
	keys := make([]string, 0, total+4)
	for i := 0; i < total; i++ {
		k := fmt.Sprintf("mod:%04d", i)
		ts := nowUnix
		if i%2 == 0 {
			ts = nowUnix - 20
		}
		if _, err := stmt.ExecContext(ctx, k, "sh/mod", alloc, ts, ts); err != nil {
			_ = stmt.Close()
			_ = tx.Rollback()
			t.Fatal(err)
		}
		keys = append(keys, k)
	}
	if err := stmt.Close(); err != nil {
		_ = tx.Rollback()
		t.Fatal(err)
	}
	if err := tx.Commit(); err != nil {
		t.Fatal(err)
	}

	keys = append(keys, "missing:b", "mod:0000", "missing:a", "missing:b")
	missing, err := s.TouchModules(ctx, keys)
	if err != nil {
		t.Fatalf("TouchModules: %v", err)
	}
	wantMissing := []string{"missing:b", "missing:a"}
	if len(missing) != len(wantMissing) || missing[0] != wantMissing[0] || missing[1] != wantMissing[1] {
		t.Fatalf("TouchModules missing = %v, want %v", missing, wantMissing)
	}
	for i := 0; i < total; i++ {
		k := fmt.Sprintf("mod:%04d", i)
		last, created := moduleTimestamps(t, s, k)
		if i%2 == 0 {
			if last != nowUnix || created != nowUnix-20 {
				t.Fatalf("%s stale touch: got (%d, %d), want (%d, %d)", k, last, created, nowUnix, nowUnix-20)
			}
		} else if last != nowUnix || created != nowUnix {
			t.Fatalf("%s fresh touch: got (%d, %d), want (%d, %d)", k, last, created, nowUnix, nowUnix)
		}
	}

	clk.Advance(5 * time.Second)
	if missing, err := s.TouchModules(ctx, []string{"mod:0000", "mod:0001"}); err != nil || len(missing) != 0 {
		t.Fatalf("TouchModules within interval = (%v, %v)", missing, err)
	}
	if last, _ := moduleTimestamps(t, s, "mod:0000"); last != nowUnix {
		t.Fatalf("TouchModules mutated timestamp within interval: got %d, want %d", last, nowUnix)
	}

	clk.Advance(30 * time.Second)
	if _, err := s.writeDB.Exec(`PRAGMA query_only = ON;`); err != nil {
		t.Fatal(err)
	}
	defer func() { _, _ = s.writeDB.Exec(`PRAGMA query_only = OFF;`) }()
	missing, err = s.TouchModules(ctx, []string{"mod:0000", "missing:z"})
	if err != nil || len(missing) != 1 || missing[0] != "missing:z" {
		t.Fatalf("TouchModules on advisory write error = (%v, %v), want ([missing:z], nil)", missing, err)
	}
}

func BenchmarkTouchModules1000(b *testing.B) {
	ctx := context.Background()
	clk := newFakeClock(4_000_000)
	dir := b.TempDir()
	s, err := Open(dir, WithNow(clk.Now), WithTouchInterval(10*time.Second))
	if err != nil {
		b.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	const n = 1000
	const alloc int64 = 4096
	keys := make([]string, n)
	nowUnix := clk.Now().Unix()
	tx, err := s.writeDB.BeginTx(ctx, nil)
	if err != nil {
		b.Fatal(err)
	}
	stmt, err := tx.PrepareContext(ctx, `INSERT INTO modules (key, rel_dir, alloc_bytes, last_used_unix, created_unix) VALUES (?, ?, ?, ?, ?)`)
	if err != nil {
		_ = tx.Rollback()
		b.Fatal(err)
	}
	for i := 0; i < n; i++ {
		keys[i] = fmt.Sprintf("bench:%04d", i)
		if _, err := stmt.ExecContext(ctx, keys[i], "sh/mod", alloc, nowUnix, nowUnix); err != nil {
			_ = stmt.Close()
			_ = tx.Rollback()
			b.Fatal(err)
		}
	}
	if err := stmt.Close(); err != nil {
		_ = tx.Rollback()
		b.Fatal(err)
	}
	if err := tx.Commit(); err != nil {
		b.Fatal(err)
	}

	b.Run("FreshSingleLoop", func(b *testing.B) {
		b.ReportAllocs()
		for i := 0; i < b.N; i++ {
			for _, k := range keys {
				if hit, err := s.TouchModule(ctx, k); err != nil || !hit {
					b.Fatalf("TouchModule(%s) = (%v, %v)", k, hit, err)
				}
			}
		}
	})
	b.Run("FreshBatch", func(b *testing.B) {
		b.ReportAllocs()
		for i := 0; i < b.N; i++ {
			if missing, err := s.TouchModules(ctx, keys); err != nil || len(missing) != 0 {
				b.Fatalf("TouchModules = (%v, %v)", missing, err)
			}
		}
	})
	b.Run("StaleSingleLoop", func(b *testing.B) {
		b.ReportAllocs()
		for i := 0; i < b.N; i++ {
			clk.Advance(20 * time.Second)
			for _, k := range keys {
				if hit, err := s.TouchModule(ctx, k); err != nil || !hit {
					b.Fatalf("TouchModule(%s) = (%v, %v)", k, hit, err)
				}
			}
		}
	})
	b.Run("StaleBatch", func(b *testing.B) {
		b.ReportAllocs()
		for i := 0; i < b.N; i++ {
			clk.Advance(20 * time.Second)
			if missing, err := s.TouchModules(ctx, keys); err != nil || len(missing) != 0 {
				b.Fatalf("TouchModules = (%v, %v)", missing, err)
			}
		}
	})
}
