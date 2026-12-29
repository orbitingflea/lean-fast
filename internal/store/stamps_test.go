package store

import (
	"bytes"
	"context"
	"crypto/sha256"
	"database/sql"
	"errors"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"sync"
	"testing"
	"time"
)

func TestFileStampsCRUDChunkingAndHighBitIno(t *testing.T) {
	ctx := context.Background()
	cacheDir := filepath.Join(t.TempDir(), "cache")
	clk := newFakeClock(1_700_000_000)

	s, err := Open(cacheDir, WithNow(clk.Now))
	if err != nil {
		t.Fatalf("Open: %v", err)
	}

	// Empty load/upsert returns non-nil empty map and zero errors.
	empty, err := s.LoadFileStamps(ctx, nil)
	if err != nil || empty == nil || len(empty) != 0 {
		t.Fatalf("LoadFileStamps(nil) = (%v, %v), want empty non-nil map", empty, err)
	}
	if err := s.UpsertFileStamps(ctx, nil); err != nil {
		t.Fatalf("UpsertFileStamps(nil): %v", err)
	}

	// Build 1250 stamps (crosses multiple 500-parameter SQLite IN-clause chunks).
	const total = 1250
	stamps := make([]FileStamp, total)
	paths := make([]string, 0, total+10)
	for i := 0; i < total; i++ {
		p := fmt.Sprintf("Mathlib/Mod%04d.olean", i)
		sum := sha256.Sum256([]byte(fmt.Sprintf("payload-%d", i)))
		ino := uint64(i + 1)
		switch i {
		case 0:
			ino = 0
		case 1:
			ino = math.MaxInt64
		case 2:
			ino = (uint64(1) << 63) | 0x12345
		case 3:
			ino = math.MaxUint64
		}
		var sha []byte
		if i == 4 {
			// Verify nil SHA256 stores as empty non-NULL BLOB.
			sha = nil
		} else {
			sha = sum[:]
		}
		stamps[i] = FileStamp{
			Path:        p,
			SizeBytes:   int64(i * 64),
			MtimeNS:     1_700_000_000_000_000_000 + int64(i)*123,
			Ino:         ino,
			SHA256:      sha,
			ImportsJSON: fmt.Sprintf(`["Init","Mod%d"]`, i),
		}
		paths = append(paths, p)
	}
	// Include duplicate paths and missing paths to verify dedup and omission.
	paths = append(paths, stamps[0].Path, stamps[total-1].Path, "missing/a.olean", "missing/b.olean")

	if err := s.UpsertFileStamps(ctx, stamps); err != nil {
		t.Fatalf("UpsertFileStamps(%d): %v", total, err)
	}

	got, err := s.LoadFileStamps(ctx, paths)
	if err != nil {
		t.Fatalf("LoadFileStamps: %v", err)
	}
	if len(got) != total {
		t.Fatalf("len(got) = %d, want %d", len(got), total)
	}
	for i, want := range stamps {
		item, ok := got[want.Path]
		if !ok {
			t.Fatalf("missing stamp %q", want.Path)
		}
		if item.Path != want.Path || item.SizeBytes != want.SizeBytes || item.MtimeNS != want.MtimeNS ||
			item.Ino != want.Ino || item.ImportsJSON != want.ImportsJSON || item.UpdatedUnix != clk.Now().Unix() {
			t.Fatalf("stamp %d mismatch: got=%+v want=%+v", i, item, want)
		}
		if i == 4 {
			if item.SHA256 == nil || len(item.SHA256) != 0 {
				t.Fatalf("nil sha256 did not round-trip as empty non-nil slice: %#v", item.SHA256)
			}
		} else if !bytes.Equal(item.SHA256, want.SHA256) {
			t.Fatalf("stamp %d sha256 mismatch", i)
		}
	}

	// Binary digest containing NUL bytes and caller mutation isolation.
	nulDigest := make([]byte, 32)
	nulDigest[0] = 0
	nulDigest[15] = 0xff
	clk.Advance(10 * time.Second)
	dupPath := stamps[0].Path
	if err := s.UpsertFileStamps(ctx, []FileStamp{
		{Path: dupPath, SizeBytes: 10, MtimeNS: 11, Ino: 12, SHA256: []byte{1}, ImportsJSON: `["Old"]`},
		{Path: dupPath, SizeBytes: 99, MtimeNS: 22, Ino: (uint64(1) << 63) + 7, SHA256: nulDigest, ImportsJSON: `["Init","Final"]`},
	}); err != nil {
		t.Fatalf("duplicate UpsertFileStamps: %v", err)
	}
	reloaded, err := s.LoadFileStamps(ctx, []string{dupPath})
	if err != nil {
		t.Fatalf("reload dup: %v", err)
	}
	first := reloaded[dupPath]
	if first.SizeBytes != 99 || first.MtimeNS != 22 || first.Ino != (uint64(1)<<63)+7 ||
		!bytes.Equal(first.SHA256, nulDigest) || first.ImportsJSON != `["Init","Final"]` ||
		first.UpdatedUnix != clk.Now().Unix() {
		t.Fatalf("last-write-wins mismatch: %+v", first)
	}
	first.SHA256[0] ^= 0xaa
	checkAlias, err := s.LoadFileStamps(ctx, []string{dupPath})
	if err != nil {
		t.Fatal(err)
	}
	if checkAlias[dupPath].SHA256[0] != 0 {
		t.Fatalf("mutating returned SHA256 slice affected stored row")
	}

	// Verify Stats reports CachedFileStamps accurately.
	stats, err := s.Stats(ctx)
	if err != nil {
		t.Fatalf("Stats: %v", err)
	}
	if stats.CachedFileStamps != total {
		t.Fatalf("CachedFileStamps = %d, want %d", stats.CachedFileStamps, total)
	}

	// Validation rejects whole batch without partial commit.
	badBatch := []FileStamp{
		{Path: "should/not/persist.olean", SizeBytes: 1, SHA256: []byte{1}, ImportsJSON: `[]`},
		{Path: "", SizeBytes: 1},
	}
	if err := s.UpsertFileStamps(ctx, badBatch); !errors.Is(err, ErrInvalidKey) {
		t.Fatalf("empty path err = %v, want ErrInvalidKey", err)
	}
	if err := s.UpsertFileStamps(ctx, []FileStamp{
		{Path: "should/not/persist.olean", SizeBytes: 1},
		{Path: "neg/size.olean", SizeBytes: -1},
	}); !errors.Is(err, ErrInvalidPath) {
		t.Fatalf("negative size err = %v, want ErrInvalidPath", err)
	}
	if err := s.UpsertFileStamps(ctx, []FileStamp{{Path: "bad\x00path"}}); !errors.Is(err, ErrInvalidKey) {
		t.Fatalf("NUL path err = %v, want ErrInvalidKey", err)
	}
	if _, err := s.LoadFileStamps(ctx, []string{"good.olean", "bad\x00path"}); !errors.Is(err, ErrInvalidKey) {
		t.Fatalf("LoadFileStamps NUL path err = %v, want ErrInvalidKey", err)
	}
	if checkAbsent, err := s.LoadFileStamps(ctx, []string{"should/not/persist.olean"}); err != nil || len(checkAbsent) != 0 {
		t.Fatalf("invalid batch leaked row: %v err=%v", checkAbsent, err)
	}

	// Persistence across Close + reopen.
	if err := s.Close(); err != nil {
		t.Fatal(err)
	}
	s2, err := Open(cacheDir)
	if err != nil {
		t.Fatalf("reopen: %v", err)
	}
	defer func() { _ = s2.Close() }()
	st2, err := s2.Stats(ctx)
	if err != nil || st2.CachedFileStamps != total {
		t.Fatalf("after reopen CachedFileStamps = %d err=%v, want %d", st2.CachedFileStamps, err, total)
	}
}

func TestPruneFileStampsOrderAndQueryPlan(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(2_000_000)
	s, err := Open(t.TempDir(), WithNow(clk.Now))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	// Seed rows across distinct timestamps with a tie at t=2_000_000.
	if err := s.UpsertFileStamps(ctx, []FileStamp{
		{Path: "b.olean", SizeBytes: 1, ImportsJSON: `[]`},
		{Path: "a.olean", SizeBytes: 1, ImportsJSON: `[]`},
	}); err != nil {
		t.Fatal(err)
	}
	clk.Advance(time.Minute)
	if err := s.UpsertFileStamps(ctx, []FileStamp{
		{Path: "c.olean", SizeBytes: 1, ImportsJSON: `[]`},
	}); err != nil {
		t.Fatal(err)
	}
	clk.Advance(time.Minute)
	if err := s.UpsertFileStamps(ctx, []FileStamp{
		{Path: "d.olean", SizeBytes: 1, ImportsJSON: `[]`},
		{Path: "e.olean", SizeBytes: 1, ImportsJSON: `[]`},
	}); err != nil {
		t.Fatal(err)
	}

	// Default (maxRows <= 0 => DefaultMaxFileStamps) is a no-op when well below cap.
	for _, lim := range []int{0, -5, 5, 10} {
		n, err := s.PruneFileStamps(ctx, lim)
		if err != nil || n != 0 {
			t.Fatalf("PruneFileStamps(%d) = (%d, %v), want (0, nil)", lim, n, err)
		}
	}

	// Prune down to 4 removes the single oldest row breaking tie by path ASC: a.olean.
	n, err := s.PruneFileStamps(ctx, 4)
	if err != nil || n != 1 {
		t.Fatalf("PruneFileStamps(4) = (%d, %v), want (1, nil)", n, err)
	}
	got, err := s.LoadFileStamps(ctx, []string{"a.olean", "b.olean", "c.olean", "d.olean", "e.olean"})
	if err != nil {
		t.Fatal(err)
	}
	if _, ok := got["a.olean"]; ok {
		t.Fatal("expected a.olean pruned first on tie-break")
	}
	if len(got) != 4 {
		t.Fatalf("expected 4 rows left, got %d", len(got))
	}

	// Prune down to 2 removes b.olean and c.olean, leaving d.olean and e.olean.
	n, err = s.PruneFileStamps(ctx, 2)
	if err != nil || n != 2 {
		t.Fatalf("PruneFileStamps(2) = (%d, %v), want (2, nil)", n, err)
	}
	got, err = s.LoadFileStamps(ctx, []string{"a.olean", "b.olean", "c.olean", "d.olean", "e.olean"})
	if err != nil {
		t.Fatal(err)
	}
	if len(got) != 2 || got["d.olean"].Path != "d.olean" || got["e.olean"].Path != "e.olean" {
		t.Fatalf("expected only d.olean and e.olean surviving, got %+v", got)
	}

	prunePlan := explainQueryPlan(t, s.writeDB, pruneFileStampsQuery, int64(math.MaxInt64), 10)
	if !strings.Contains(prunePlan, "idx_file_stamps_updated") {
		t.Fatalf("pruneFileStampsQuery plan does not use idx_file_stamps_updated:\n%s", prunePlan)
	}
	if strings.Contains(strings.ToUpper(prunePlan), "TEMP B-TREE") {
		t.Fatalf("pruneFileStampsQuery plan uses unexpected TEMP B-TREE:\n%s", prunePlan)
	}

	oldestPlan := explainQueryPlan(t, s.readDB, oldestFileStampUnixQuery)
	if !strings.Contains(oldestPlan, "idx_file_stamps_updated") {
		t.Fatalf("oldestFileStampUnixQuery plan does not use idx_file_stamps_updated:\n%s", oldestPlan)
	}
	if strings.Contains(strings.ToUpper(oldestPlan), "TEMP B-TREE") {
		t.Fatalf("oldestFileStampUnixQuery plan uses unexpected TEMP B-TREE:\n%s", oldestPlan)
	}
}

func explainQueryPlan(t *testing.T, db *sql.DB, query string, args ...any) string {
	t.Helper()
	rows, err := db.Query("EXPLAIN QUERY PLAN "+query, args...)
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
	return strings.Join(details, "\n")
}

func TestOpenMigratesLegacyFiveTableV1DBToIncludeFileStamps(t *testing.T) {
	ctx := context.Background()
	dir := t.TempDir()
	s, err := Open(dir)
	if err != nil {
		t.Fatal(err)
	}
	if err := s.PutProof(ctx, "keep-proof", []byte("saved")); err != nil {
		t.Fatal(err)
	}
	// Simulate an older v1 DB missing the file_stamps table.
	if _, err := s.writeDB.ExecContext(ctx, `DROP TABLE file_stamps`); err != nil {
		t.Fatal(err)
	}
	if err := s.Close(); err != nil {
		t.Fatal(err)
	}

	s2, err := Open(dir)
	if err != nil {
		t.Fatalf("reopen legacy 5-table DB: %v", err)
	}
	defer func() { _ = s2.Close() }()

	got, hit, err := s2.GetProof(ctx, "keep-proof")
	if err != nil || !hit || string(got) != "saved" {
		t.Fatalf("existing proof lost on reopen: hit=%v got=%q err=%v", hit, got, err)
	}
	if err := s2.UpsertFileStamps(ctx, []FileStamp{{
		Path:        "Init.olean",
		SizeBytes:   128,
		MtimeNS:     42,
		Ino:         99,
		SHA256:      []byte{1, 2, 3},
		ImportsJSON: `[]`,
	}}); err != nil {
		t.Fatalf("UpsertFileStamps after upgrade: %v", err)
	}
}

func TestOpenReadOnlyExportedAPIAndWriteGuards(t *testing.T) {
	ctx := context.Background()
	dir := filepath.Join(t.TempDir(), "ro-store")

	// Populate a store with proofs, modules, and file_stamps.
	clk := newFakeClock(1_000_000)
	rw, err := Open(dir, WithNow(clk.Now), WithTouchInterval(0))
	if err != nil {
		t.Fatal(err)
	}
	if err := rw.PutProof(ctx, "thm1", []byte("proof-bytes")); err != nil {
		t.Fatal(err)
	}
	alloc := writeModuleBundle(t, rw, "ab/mod1", 5, 4096)
	if err := rw.RegisterModule(ctx, "mod1", "ab/mod1", alloc); err != nil {
		t.Fatal(err)
	}
	if err := rw.UpsertFileStamps(ctx, []FileStamp{{
		Path:        "Foo.olean",
		SizeBytes:   1024,
		MtimeNS:     999,
		Ino:         77,
		SHA256:      []byte{9, 8, 7},
		ImportsJSON: `["Init"]`,
	}}); err != nil {
		t.Fatal(err)
	}
	if err := rw.Close(); err != nil {
		t.Fatal(err)
	}

	// Advance clock so a normal GetProof would touch last_used_unix.
	clk.Advance(48 * time.Hour)
	ro, err := OpenReadOnly(ctx, dir, WithNow(clk.Now), WithTouchInterval(0))
	if err != nil {
		t.Fatalf("OpenReadOnly: %v", err)
	}
	defer func() { _ = ro.Close() }()

	// Read methods work without error and do not touch/mutate DB.
	st, err := ro.Stats(ctx)
	if err != nil || st.CachedProofs != 1 || st.CachedModules != 1 || st.CachedFileStamps != 1 {
		t.Fatalf("ro.Stats = (%+v, %v)", st, err)
	}
	gotBlob, hit, err := ro.GetProof(ctx, "thm1")
	if err != nil || !hit || string(gotBlob) != "proof-bytes" {
		t.Fatalf("ro.GetProof = (%q, %v, %v)", gotBlob, hit, err)
	}
	var lastUsed int64
	if err := ro.withReadDB(ctx, func(db *sql.DB) error {
		return db.QueryRowContext(ctx, `SELECT last_used_unix FROM proofs WHERE key = 'thm1'`).Scan(&lastUsed)
	}); err != nil {
		t.Fatal(err)
	}
	if lastUsed != 1_000_000 {
		t.Fatalf("ro.GetProof modified last_used_unix: got %d, want 1000000", lastUsed)
	}
	if ok, err := ro.HasModule(ctx, "mod1"); err != nil || !ok {
		t.Fatalf("ro.HasModule = (%v, %v)", ok, err)
	}
	if entry, ok, err := ro.GetModule(ctx, "mod1"); err != nil || !ok || entry.RelDir != "ab/mod1" {
		t.Fatalf("ro.GetModule = (%+v, %v, %v)", entry, ok, err)
	}
	stamps, err := ro.LoadFileStamps(ctx, []string{"Foo.olean"})
	if err != nil || len(stamps) != 1 || stamps["Foo.olean"].ImportsJSON != `["Init"]` {
		t.Fatalf("ro.LoadFileStamps = (%+v, %v)", stamps, err)
	}
	if _, _, err := ro.SweepDeadWorktrees(ctx, true); err != nil {
		t.Fatalf("ro.SweepDeadWorktrees(dryRun=true): %v", err)
	}
	if rep, err := ro.Clean(ctx, CleanOptions{RemoveProofs: true, RemoveModules: true, DryRun: true}); err != nil || rep.ProofsRemoved != 1 || rep.ModulesRemoved != 1 {
		t.Fatalf("ro.Clean(DryRun=true) = (%+v, %v)", rep, err)
	}

	// Every mutating method must return ErrReadOnly without panicking.
	mutating := []struct {
		name string
		err  error
	}{
		{"PutProof", ro.PutProof(ctx, "x", []byte("y"))},
		{"DeleteProof", ro.DeleteProof(ctx, "thm1")},
		{"RegisterModule", ro.RegisterModule(ctx, "m2", "m2", 0)},
		{"DeleteModule", ro.DeleteModule(ctx, "mod1")},
		{"RecordWorktree", ro.RecordWorktree(ctx, "wt", filepath.Join(t.TempDir(), "wt"))},
		{"UpsertFileStamps", ro.UpsertFileStamps(ctx, []FileStamp{{Path: "x.olean"}})},
	}
	for _, tc := range mutating {
		if !errors.Is(tc.err, ErrReadOnly) {
			t.Errorf("%s on read-only store = %v, want ErrReadOnly", tc.name, tc.err)
		}
	}
	if _, err := ro.TouchModule(ctx, "mod1"); !errors.Is(err, ErrReadOnly) {
		t.Errorf("TouchModule on read-only store = %v, want ErrReadOnly", err)
	}
	if _, err := ro.PruneFileStamps(ctx, 1); !errors.Is(err, ErrReadOnly) {
		t.Errorf("PruneFileStamps on read-only store = %v, want ErrReadOnly", err)
	}
	if _, _, err := ro.SweepDeadWorktrees(ctx, false); !errors.Is(err, ErrReadOnly) {
		t.Errorf("SweepDeadWorktrees(dryRun=false) on read-only store = %v, want ErrReadOnly", err)
	}
	if _, err := ro.EnforceBudget(ctx, 0, clk.Now()); !errors.Is(err, ErrReadOnly) {
		t.Errorf("EnforceBudget on read-only store = %v, want ErrReadOnly", err)
	}
	if _, err := ro.Clean(ctx, CleanOptions{RemoveProofs: true}); !errors.Is(err, ErrReadOnly) {
		t.Errorf("Clean(dryRun=false) on read-only store = %v, want ErrReadOnly", err)
	}

	// Incompatible future schema version returns ErrUnsupportedSchema.
	_ = ro.Close()
	raw, err := sql.Open("sqlite", buildDSN(filepath.Join(dir, DBFileName), false, false))
	if err != nil {
		t.Fatal(err)
	}
	if _, err := raw.Exec(`UPDATE schema_meta SET version = 99 WHERE id = 1`); err != nil {
		_ = raw.Close()
		t.Fatal(err)
	}
	_ = raw.Close()
	if _, err := OpenReadOnly(ctx, dir); !errors.Is(err, ErrUnsupportedSchema) {
		t.Fatalf("OpenReadOnly future schema = %v, want ErrUnsupportedSchema", err)
	}

	var nilCtx context.Context
	if _, err := OpenReadOnly(nilCtx, filepath.Join(t.TempDir(), "absent")); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("OpenReadOnly(nil) absent = %v, want os.ErrNotExist", err)
	}
}

func TestNestedModuleRelDirOverlapSafety(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(3_000_000)
	s, err := Open(t.TempDir(), WithNow(clk.Now))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	// Register parent "pkg" and child "pkg/sub".
	writeModuleBundle(t, s, "pkg", 1, 4096)
	childAlloc := writeModuleBundle(t, s, "pkg/sub", 2, 4096)
	if err := s.RegisterModule(ctx, "parent", "pkg", 4096); err != nil {
		t.Fatal(err)
	}
	if err := s.RegisterModule(ctx, "child", "pkg/sub", childAlloc); err != nil {
		t.Fatal(err)
	}
	// Sibling paths containing LIKE wildcards ('_' and '%') must NOT be treated as overlaps.
	writeModuleBundle(t, s, "a_b/m1", 3, 4096)
	writeModuleBundle(t, s, "axb/m2", 4, 4096)
	writeModuleBundle(t, s, "p%q/m3", 5, 4096)
	if err := s.RegisterModule(ctx, "wild_us", "a_b/m1", 4096); err != nil {
		t.Fatal(err)
	}
	if err := s.RegisterModule(ctx, "wild_x", "axb/m2", 4096); err != nil {
		t.Fatal(err)
	}
	if err := s.RegisterModule(ctx, "wild_pct", "p%q/m3", 4096); err != nil {
		t.Fatal(err)
	}

	// Deleting parent "pkg" must NOT wipe live child directory "pkg/sub".
	if err := s.DeleteModule(ctx, "parent"); err != nil {
		t.Fatalf("DeleteModule(parent): %v", err)
	}
	childFile := filepath.Join(s.ModulesDir(), "pkg", "sub", "module.olean")
	if _, err := os.Stat(childFile); err != nil {
		t.Fatalf("DeleteModule(parent) deleted live nested child file: %v", err)
	}

	// Re-register parent and delete child: parent's tree remains intact.
	if err := s.RegisterModule(ctx, "parent", "pkg", 4096); err != nil {
		t.Fatal(err)
	}
	if err := s.DeleteModule(ctx, "child"); err != nil {
		t.Fatalf("DeleteModule(child): %v", err)
	}
	if _, err := os.Stat(childFile); err != nil {
		t.Fatalf("DeleteModule(child) deleted tree beneath live parent: %v", err)
	}
	// Deleting the sole remaining parent removes the entire pkg tree.
	if err := s.DeleteModule(ctx, "parent"); err != nil {
		t.Fatalf("DeleteModule(parent final): %v", err)
	}
	if _, err := os.Stat(filepath.Join(s.ModulesDir(), "pkg")); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("expected pkg tree removed after last ref gone, err=%v", err)
	}

	// Non-overlapping wildcard-char siblings delete cleanly.
	if err := s.DeleteModule(ctx, "wild_us"); err != nil {
		t.Fatal(err)
	}
	if _, err := os.Stat(filepath.Join(s.ModulesDir(), "a_b")); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("expected a_b removed despite axb sibling, err=%v", err)
	}
	if _, err := os.Stat(filepath.Join(s.ModulesDir(), "axb", "m2", "module.olean")); err != nil {
		t.Fatalf("sibling axb damaged: %v", err)
	}
	if err := s.DeleteModule(ctx, "wild_pct"); err != nil {
		t.Fatal(err)
	}
	if _, err := os.Stat(filepath.Join(s.ModulesDir(), "p%q")); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("expected p%%q removed, err=%v", err)
	}

	// Re-binding parent key away from "nest" must NOT wipe live child "nest/sub".
	writeModuleBundle(t, s, "nest", 10, 4096)
	na := writeModuleBundle(t, s, "nest/sub", 11, 4096)
	nb := writeModuleBundle(t, s, "moved", 12, 4096)
	if err := s.RegisterModule(ctx, "p-nest", "nest", 4096); err != nil {
		t.Fatal(err)
	}
	clk.Advance(time.Minute)
	if err := s.RegisterModule(ctx, "c-nest", "nest/sub", na); err != nil {
		t.Fatal(err)
	}
	if err := s.RegisterModule(ctx, "p-nest", "moved", nb); err != nil {
		t.Fatalf("rebind p-nest: %v", err)
	}
	if _, err := os.Stat(filepath.Join(s.ModulesDir(), "nest", "sub", "module.olean")); err != nil {
		t.Fatalf("re-binding parent away wiped nested child: %v", err)
	}

	// EnforceBudget evicting oldest parent row must preserve nested child on disk.
	_ = s.DeleteModule(ctx, "wild_x")
	_ = s.DeleteModule(ctx, "p-nest")
	_ = s.DeleteModule(ctx, "c-nest")
	ea := writeModuleBundle(t, s, "eb", 13, 64*1024)
	eb := writeModuleBundle(t, s, "eb/child", 14, 64*1024)
	clk.Set(4_000_000)
	if err := s.RegisterModule(ctx, "eb-parent", "eb", ea); err != nil {
		t.Fatal(err)
	}
	clk.Set(4_000_600)
	if err := s.RegisterModule(ctx, "eb-child", "eb/child", eb); err != nil {
		t.Fatal(err)
	}
	// Extra unshared older proof pushes one-step budget flush safely while keeping eb-child alive if not hit,
	// or force eb-parent deletion while checking eb-child stays intact after evictOldestCandidateTx.
	step, ok, err := s.evictOldestCandidateTx(ctx, clk.Now().Unix())
	if err != nil || !ok || step.staged {
		t.Fatalf("expected eb-parent evicted without staging shared eb tree: step=%+v ok=%v err=%v", step, ok, err)
	}
	if _, err := os.Stat(filepath.Join(s.ModulesDir(), "eb", "child", "module.olean")); err != nil {
		t.Fatalf("evicting parent deleted live nested child directory: %v", err)
	}
}

func TestEnforceBudgetExternalHardlinkDoesNotOverEvict(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("POSIX hardlinks require Unix")
	}
	ctx := context.Background()
	clk := newFakeClock(5_000_000)
	root := t.TempDir()
	cacheDir := filepath.Join(root, "cache")
	s, err := Open(cacheDir, WithNow(clk.Now))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	// Seed 2 independent 128 KiB modules. m1 is ALSO hardlinked to an external
	// worktree file (st_nlink == 2) so unlinking modules/m1 immediately shrinks
	// liveDiskBytes() even though the inode stays alive in worktrees/.
	donorFile := filepath.Join(root, "donor.olean")
	if err := os.WriteFile(donorFile, makeBlob(1, 128*1024), 0o600); err != nil {
		t.Fatal(err)
	}
	m1Dir, err := s.ModuleDir("m1")
	if err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(m1Dir, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.Link(donorFile, filepath.Join(m1Dir, "shared.olean")); err != nil {
		t.Fatal(err)
	}
	a1, err := ComputeAllocBytes(m1Dir)
	if err != nil {
		t.Fatal(err)
	}
	if err := s.RegisterModule(ctx, "m1", "m1", a1); err != nil {
		t.Fatal(err)
	}

	clk.Advance(time.Minute)
	a2 := writeModuleBundle(t, s, "m2", 2, 128*1024)
	if err := s.RegisterModule(ctx, "m2", "m2", a2); err != nil {
		t.Fatal(err)
	}
	if _, err := s.walCheckpointTruncate(ctx); err != nil {
		t.Fatal(err)
	}

	// Set budget so dropping m1 alone fits while keeping m2 alive.
	totalAfterTwo, err := s.liveDiskBytes()
	if err != nil {
		t.Fatal(err)
	}
	budget := totalAfterTwo - (a1 / 2)
	rep, err := s.EnforceBudget(ctx, budget, clk.Now())
	if err != nil {
		t.Fatalf("EnforceBudget: %v", err)
	}
	if rep.EvictedCount != 1 || rep.EvictedModules != 1 {
		t.Fatalf("expected exactly 1 module evicted (m1), got %+v", rep)
	}
	if ok, err := s.HasModule(ctx, "m2"); err != nil || !ok {
		t.Fatalf("live module m2 was over-evicted: ok=%v err=%v", ok, err)
	}
	if _, err := os.Stat(donorFile); err != nil {
		t.Fatalf("external donor hardlink broken: %v", err)
	}
}

func TestCleanRemoveModulesPreservesUnregisteredTempsAndReapsInitTemp(t *testing.T) {
	ctx := context.Background()
	now := time.Unix(8_000_000, 0).UTC()
	clk := newFakeClock(now.Unix())
	dir := filepath.Join(t.TempDir(), "cache")
	s, err := Open(dir, WithNow(clk.Now), WithOrphanTempGrace(time.Hour))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	// Seed a regular module and a registered module whose name starts with tmp.
	a1 := writeModuleBundle(t, s, "ab/mod1", 1, 8192)
	if err := s.RegisterModule(ctx, "mod1", "ab/mod1", a1); err != nil {
		t.Fatal(err)
	}
	a2 := writeModuleBundle(t, s, "tmp.registered", 2, 8192)
	if err := s.RegisterModule(ctx, "tmp.registered", "tmp.registered", a2); err != nil {
		t.Fatal(err)
	}
	// Seed an unregistered fresh tmp.* dir under modulesDir (simulating an in-flight worker).
	inflightDir := filepath.Join(s.ModulesDir(), "tmp.inflight")
	if err := os.MkdirAll(inflightDir, 0o700); err != nil {
		t.Fatal(err)
	}
	inflightFile := filepath.Join(inflightDir, "part.olean")
	if err := os.WriteFile(inflightFile, []byte("building"), 0o600); err != nil {
		t.Fatal(err)
	}
	_ = os.Chtimes(inflightFile, now, now)
	_ = os.Chtimes(inflightDir, now, now)

	// DryRun with RemoveModules only must NOT include tmp.inflight.
	dry, err := s.Clean(ctx, CleanOptions{RemoveModules: true, DryRun: true})
	if err != nil {
		t.Fatalf("DryRun Clean: %v", err)
	}
	if dry.ModulesRemoved != 2 || dry.FilesRemoved != 2 {
		t.Fatalf("DryRun Clean = %+v, want ModulesRemoved=2 FilesRemoved=2", dry)
	}

	// Real Clean with RemoveModules only removes ab/mod1 and tmp.registered, keeping tmp.inflight.
	rep, err := s.Clean(ctx, CleanOptions{RemoveModules: true})
	if err != nil {
		t.Fatalf("Clean RemoveModules: %v", err)
	}
	if rep.ModulesRemoved != 2 || rep.FilesRemoved != 2 {
		t.Fatalf("Clean RemoveModules = %+v, want ModulesRemoved=2 FilesRemoved=2", rep)
	}
	if _, err := os.Stat(inflightFile); err != nil {
		t.Fatalf("in-flight tmp.* entry wiped by RemoveModules: %v", err)
	}
	if _, err := os.Stat(filepath.Join(s.ModulesDir(), "tmp.registered")); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("registered tmp.* module survived RemoveModules: err=%v", err)
	}

	// Crash leftover matching atomicInitDB temp pattern ("tmp.cache.sqlite.init-*")
	// is preserved while fresh and reaped once past orphanTempGrace.
	initLeftover := filepath.Join(dir, "tmp.cache.sqlite.init-deadbeef")
	if err := os.WriteFile(initLeftover, []byte("partial"), 0o600); err != nil {
		t.Fatal(err)
	}
	stale := now.Add(-2 * time.Hour)
	_ = os.Chtimes(initLeftover, now, now)
	if n, _, err := s.SweepDeadWorktrees(ctx, false); err != nil || n != 0 {
		t.Fatalf("fresh init temp swept early: n=%d err=%v", n, err)
	}
	_ = os.Chtimes(initLeftover, stale, stale)
	if n, _, err := s.SweepDeadWorktrees(ctx, false); err != nil || n != 1 {
		t.Fatalf("stale init temp not swept: n=%d err=%v", n, err)
	}
	if _, err := os.Lstat(initLeftover); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("stale init temp remained on disk: %v", err)
	}
}

func TestAdvisoryInitLockSerialization(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("advisory flock helper test targets BSD/Linux/Darwin")
	}
	dir := t.TempDir()
	lockPath := filepath.Join(dir, "tmp.cache.sqlite.init.lock")

	// Rejects symlinked lock path.
	outside := filepath.Join(t.TempDir(), "victim")
	if err := os.Symlink(outside, lockPath); err != nil {
		t.Fatal(err)
	}
	if err := withAdvisoryLock(lockPath, func() error { return nil }); !errors.Is(err, ErrPathEscape) {
		t.Fatalf("symlink lockPath err = %v, want ErrPathEscape", err)
	}
	_ = os.Remove(lockPath)

	// Serializes concurrent callers.
	var active int
	var maxActive int
	var mu sync.Mutex
	var wg sync.WaitGroup
	errs := make(chan error, 8)
	for i := 0; i < 8; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			err := withAdvisoryLock(lockPath, func() error {
				mu.Lock()
				active++
				if active > maxActive {
					maxActive = active
				}
				mu.Unlock()
				time.Sleep(2 * time.Millisecond)
				mu.Lock()
				active--
				mu.Unlock()
				return nil
			})
			if err != nil {
				errs <- err
			}
		}()
	}
	wg.Wait()
	close(errs)
	for err := range errs {
		t.Fatalf("withAdvisoryLock error: %v", err)
	}
	if maxActive != 1 {
		t.Fatalf("max concurrent holders = %d, want 1", maxActive)
	}
}

func TestConcurrentFileStampsMultiHandleNoBusy(t *testing.T) {
	ctx := context.Background()
	dir := t.TempDir()
	s0, err := Open(dir)
	if err != nil {
		t.Fatal(err)
	}
	_ = s0.Close()

	const procs = 4
	handles := make([]*Store, procs)
	for i := 0; i < procs; i++ {
		h, err := Open(dir)
		if err != nil {
			t.Fatal(err)
		}
		handles[i] = h
	}
	defer func() {
		for _, h := range handles {
			_ = h.Close()
		}
	}()

	errCh := make(chan error, procs*20)
	var wg sync.WaitGroup
	for p := 0; p < procs; p++ {
		wg.Add(1)
		go func(id int, st *Store) {
			defer wg.Done()
			batch := make([]FileStamp, 25)
			paths := make([]string, 25)
			for r := 0; r < 10; r++ {
				for i := range batch {
					path := fmt.Sprintf("Pkg%d/Mod%02d.olean", id, i)
					paths[i] = path
					batch[i] = FileStamp{
						Path:        path,
						SizeBytes:   int64(r*100 + i),
						MtimeNS:     int64(r*1000 + i),
						Ino:         uint64(id*100 + i),
						SHA256:      []byte{byte(id), byte(r), byte(i)},
						ImportsJSON: `["Init"]`,
					}
				}
				if err := st.UpsertFileStamps(ctx, batch); err != nil {
					errCh <- fmt.Errorf("proc %d upsert: %w", id, err)
					return
				}
				loaded, err := st.LoadFileStamps(ctx, paths)
				if err != nil {
					errCh <- fmt.Errorf("proc %d load: %w", id, err)
					return
				}
				if len(loaded) != len(paths) {
					errCh <- fmt.Errorf("proc %d loaded %d want %d", id, len(loaded), len(paths))
					return
				}
			}
			if _, err := st.PruneFileStamps(ctx, 200); err != nil {
				errCh <- fmt.Errorf("proc %d prune: %w", id, err)
			}
		}(p, handles[p])
	}
	wg.Wait()
	close(errCh)
	for err := range errCh {
		t.Fatal(err)
	}
}

func TestFileStampsContextCancellation(t *testing.T) {
	s, err := Open(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	canceled, cancel := context.WithCancel(context.Background())
	cancel()
	if _, err := s.LoadFileStamps(canceled, []string{"a.olean"}); !errors.Is(err, context.Canceled) {
		t.Fatalf("LoadFileStamps canceled = %v", err)
	}
	if err := s.UpsertFileStamps(canceled, []FileStamp{{Path: "a.olean"}}); !errors.Is(err, context.Canceled) {
		t.Fatalf("UpsertFileStamps canceled = %v", err)
	}
	if _, err := s.PruneFileStamps(canceled, 10); !errors.Is(err, context.Canceled) {
		t.Fatalf("PruneFileStamps canceled = %v", err)
	}
	if _, err := OpenReadOnly(canceled, s.CacheDir()); !errors.Is(err, context.Canceled) {
		t.Fatalf("OpenReadOnly canceled = %v", err)
	}
}

func TestLoadFileStampsByPrefixAndIndexPlan(t *testing.T) {
	dir := t.TempDir()
	s, err := Open(dir)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	ctx := context.Background()
	digA := sha256.Sum256([]byte("a"))
	digB := sha256.Sum256([]byte("b"))
	highIno := (uint64(1) << 63) + 42

	inPrefixA := filepath.Join("/tc", "v1", "bin", "lean")
	inPrefixB := filepath.Join("/tc", "v1", "lib", "lean", "Init.olean")
	exactDir := filepath.Join("/tc", "v1")
	siblingDash := filepath.Join("/tc", "v1-other", "bin", "lean")
	siblingZero := filepath.Join("/tc", "v10", "bin", "lean")
	siblingDot := filepath.Join("/tc", "v1.old", "bin", "lean")
	otherRoot := filepath.Join("/other", "x.olean")

	rows := []FileStamp{
		{Path: inPrefixA, SizeBytes: 10, MtimeNS: 111, Ino: 7, SHA256: digA[:], ImportsJSON: `{"v":2}`},
		{Path: inPrefixB, SizeBytes: 20, MtimeNS: 222, Ino: highIno, SHA256: digB[:], ImportsJSON: `{"v":2}`},
		{Path: exactDir, SizeBytes: 0, MtimeNS: 333, Ino: 9, SHA256: []byte{}, ImportsJSON: `{}`},
		{Path: siblingDash, SizeBytes: 30, MtimeNS: 444, Ino: 10, SHA256: digA[:], ImportsJSON: `{}`},
		{Path: siblingZero, SizeBytes: 40, MtimeNS: 555, Ino: 11, SHA256: digA[:], ImportsJSON: `{}`},
		{Path: siblingDot, SizeBytes: 50, MtimeNS: 666, Ino: 12, SHA256: digA[:], ImportsJSON: `{}`},
		{Path: otherRoot, SizeBytes: 60, MtimeNS: 777, Ino: 13, SHA256: digA[:], ImportsJSON: `{}`},
	}
	if err := s.UpsertFileStamps(ctx, rows); err != nil {
		t.Fatalf("UpsertFileStamps: %v", err)
	}

	for _, query := range []string{exactDir, exactDir + string(filepath.Separator)} {
		got, err := s.LoadFileStampsByPrefix(ctx, query)
		if err != nil {
			t.Fatalf("LoadFileStampsByPrefix(%q): %v", query, err)
		}
		if len(got) != 2 {
			t.Fatalf("LoadFileStampsByPrefix(%q) returned %d rows (%v), want exactly 2", query, len(got), got)
		}
		if a, ok := got[inPrefixA]; !ok || a.Ino != 7 || !bytes.Equal(a.SHA256, digA[:]) {
			t.Fatalf("missing/corrupt row %q: %+v", inPrefixA, a)
		}
		if b, ok := got[inPrefixB]; !ok || b.Ino != highIno || !bytes.Equal(b.SHA256, digB[:]) {
			t.Fatalf("missing/corrupt row %q: %+v", inPrefixB, b)
		}
	}

	lo, hi := dirPrefixBounds(exactDir)
	prefixPlan := explainQueryPlan(t, s.readDB, loadFileStampsByPrefixQuery, lo, hi)
	if !strings.Contains(prefixPlan, "sqlite_autoindex_file_stamps_1") {
		t.Fatalf("loadFileStampsByPrefixQuery plan does not use primary-key range scan:\n%s", prefixPlan)
	}
	if strings.Contains(strings.ToUpper(prefixPlan), "SCAN ") {
		t.Fatalf("loadFileStampsByPrefixQuery plan uses full table SCAN:\n%s", prefixPlan)
	}

	ro, err := OpenReadOnly(ctx, dir)
	if err != nil {
		t.Fatalf("OpenReadOnly: %v", err)
	}
	defer func() { _ = ro.Close() }()
	gotRO, err := ro.LoadFileStampsByPrefix(ctx, exactDir)
	if err != nil || len(gotRO) != 2 {
		t.Fatalf("OpenReadOnly LoadFileStampsByPrefix = (%d, %v), want (2, nil)", len(gotRO), err)
	}

	// Root prefix covers every stored path starting with "/".
	allUnderRoot, err := s.LoadFileStampsByPrefix(ctx, string(filepath.Separator))
	if err != nil || len(allUnderRoot) != len(rows) {
		t.Fatalf("root prefix returned %d rows err=%v, want %d", len(allUnderRoot), err, len(rows))
	}

	// Invalid keys and canceled contexts are rejected cleanly.
	if _, err := s.LoadFileStampsByPrefix(ctx, ""); !errors.Is(err, ErrInvalidKey) {
		t.Fatalf("empty prefix err = %v, want ErrInvalidKey", err)
	}
	if _, err := s.LoadFileStampsByPrefix(ctx, "/a\x00b"); !errors.Is(err, ErrInvalidKey) {
		t.Fatalf("NUL prefix err = %v, want ErrInvalidKey", err)
	}
	canceled, cancel := context.WithCancel(ctx)
	cancel()
	if _, err := s.LoadFileStampsByPrefix(canceled, exactDir); !errors.Is(err, context.Canceled) {
		t.Fatalf("canceled err = %v, want context.Canceled", err)
	}
}

func TestUpdateFileStampAtomicAcrossHandles(t *testing.T) {
	ctx, dir := context.Background(), t.TempDir()
	s1, err := Open(dir)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s1.Close() }()
	s2, err := Open(dir)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s2.Close() }()

	const key = "ram_peak:atomic"
	if err := s1.UpsertFileStamps(ctx, []FileStamp{{Path: key, SizeBytes: 200, ImportsJSON: `{"v":3,"est_mib":200}`}}); err != nil {
		t.Fatal(err)
	}

	entered, release := make(chan struct{}), make(chan struct{})
	errCh := make(chan error, 2)
	go func() {
		updated, uerr := s1.UpdateFileStamp(ctx, key, func(cur FileStamp, exists bool) (FileStamp, bool, error) {
			close(entered)
			<-release
			if !exists || cur.SizeBytes != 200 {
				return FileStamp{}, false, fmt.Errorf("got exists=%v size=%d", exists, cur.SizeBytes)
			}
			return FileStamp{Path: key, SizeBytes: 800, ImportsJSON: `{"v":3,"est_mib":800}`}, true, nil
		})
		if uerr == nil && !updated {
			uerr = errors.New("expected write")
		}
		errCh <- uerr
	}()
	<-entered
	var observed int64
	go func() {
		updated, uerr := s2.UpdateFileStamp(ctx, key, func(cur FileStamp, exists bool) (FileStamp, bool, error) {
			observed = cur.SizeBytes
			if !exists || cur.SizeBytes >= 500 {
				return FileStamp{}, false, nil
			}
			return FileStamp{Path: key, SizeBytes: 500, ImportsJSON: `{"v":3,"est_mib":500}`}, true, nil
		})
		if uerr == nil && updated {
			uerr = errors.New("unexpected overwrite")
		}
		errCh <- uerr
	}()
	time.Sleep(30 * time.Millisecond)
	close(release)
	for range 2 {
		if err := <-errCh; err != nil {
			t.Fatal(err)
		}
	}
	if got, err := s1.LoadFileStamps(ctx, []string{key}); err != nil || observed != 800 || got[key].SizeBytes != 800 {
		t.Fatalf("observed=%d final=%+v err=%v, want 800", observed, got[key], err)
	}
}

func TestVisitFileStampsChunkReuseSnapshotAndIsolation(t *testing.T) {
	ctx := context.Background()
	dir := t.TempDir()
	s1, err := Open(dir)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s1.Close() }()
	s2, err := Open(dir)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s2.Close() }()

	// Seed 1,250 rows (2 full 500-path prepared chunks + 1 remainder chunk of 250).
	const total = 1250
	stamps := make([]FileStamp, total)
	paths := make([]string, total)
	for i := 0; i < total; i++ {
		p := fmt.Sprintf("Mathlib/Stream%04d.olean", i)
		sum := sha256.Sum256([]byte(fmt.Sprintf("stream-%d", i)))
		stamps[i] = FileStamp{
			Path:        p,
			SizeBytes:   int64(i + 1),
			MtimeNS:     int64(1000 + i),
			Ino:         uint64(i + 1),
			SHA256:      sum[:],
			ImportsJSON: fmt.Sprintf(`["Mod%d"]`, i),
		}
		paths[i] = p
	}
	if err := s1.UpsertFileStamps(ctx, stamps); err != nil {
		t.Fatalf("UpsertFileStamps: %v", err)
	}

	// Verify single read snapshot across chunks AND per-row SHA256 slice isolation.
	visited := make(map[string]FileStamp, total)
	updatedChunk2 := false
	chunk2Target := paths[fileStampLoadChunkSize+10]
	var savedSlices [][]byte
	if err := s1.VisitFileStamps(ctx, paths, func(st FileStamp) {
		if !updatedChunk2 {
			updatedChunk2 = true
			// Concurrently modify a row in chunk 2 via s2 after chunk 1 started reading.
			if uerr := s2.UpsertFileStamps(ctx, []FileStamp{{
				Path:        chunk2Target,
				SizeBytes:   999999,
				MtimeNS:     999999,
				Ino:         999999,
				SHA256:      bytes.Repeat([]byte{0xee}, sha256.Size),
				ImportsJSON: `["Mutated"]`,
			}}); uerr != nil {
				t.Errorf("concurrent UpsertFileStamps: %v", uerr)
			}
		}
		// Keep a reference and mutate a byte in the previous row's slice to ensure
		// scanning the next row neither aliases nor shares backing storage.
		if len(savedSlices) > 0 && len(savedSlices[len(savedSlices)-1]) > 0 {
			savedSlices[len(savedSlices)-1][0] ^= 0xff
		}
		savedSlices = append(savedSlices, st.SHA256)
		visited[st.Path] = FileStamp{
			Path:        st.Path,
			SizeBytes:   st.SizeBytes,
			MtimeNS:     st.MtimeNS,
			Ino:         st.Ino,
			SHA256:      append([]byte(nil), st.SHA256...),
			ImportsJSON: st.ImportsJSON,
			UpdatedUnix: st.UpdatedUnix,
		}
	}); err != nil {
		t.Fatalf("VisitFileStamps: %v", err)
	}
	if len(visited) != total {
		t.Fatalf("visited %d rows, want %d", len(visited), total)
	}
	// Chunk 2 target must still reflect the original snapshot, not s2's concurrent update.
	if got := visited[chunk2Target]; got.SizeBytes != int64(fileStampLoadChunkSize+11) || got.ImportsJSON != fmt.Sprintf(`["Mod%d"]`, fileStampLoadChunkSize+10) {
		t.Fatalf("chunk 2 saw post-snapshot write: %+v", got)
	}
	// Verify every row's SHA256 matched its original digest cleanly.
	for i, want := range stamps {
		if !bytes.Equal(visited[want.Path].SHA256, want.SHA256) {
			t.Fatalf("row %d SHA256 mismatch (possible slice aliasing)", i)
		}
	}

	// Read-only store and prefix streaming.
	ro, err := OpenReadOnly(ctx, dir)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = ro.Close() }()
	roCount := 0
	if err := ro.VisitFileStamps(ctx, paths[:10], func(FileStamp) { roCount++ }); err != nil || roCount != 10 {
		t.Fatalf("ro.VisitFileStamps = (%d, %v), want (10, nil)", roCount, err)
	}
	pfxCount := 0
	if err := ro.VisitFileStampsByPrefix(ctx, "Mathlib", func(FileStamp) { pfxCount++ }); err != nil || pfxCount != total {
		t.Fatalf("ro.VisitFileStampsByPrefix = (%d, %v), want (%d, nil)", pfxCount, err, total)
	}

	// Validation & edge cases: empty paths, nil callback, invalid key, canceled ctx, closed store.
	emptyCalled := 0
	if err := s1.VisitFileStamps(ctx, nil, func(FileStamp) { emptyCalled++ }); err != nil || emptyCalled != 0 {
		t.Fatalf("VisitFileStamps(nil) = (%d, %v), want (0, nil)", emptyCalled, err)
	}
	if err := s1.VisitFileStamps(ctx, paths[:1], nil); !errors.Is(err, ErrInvalidKey) {
		t.Fatalf("VisitFileStamps(nil visit) = %v, want ErrInvalidKey", err)
	}
	if err := s1.VisitFileStampsByPrefix(ctx, "Mathlib", nil); !errors.Is(err, ErrInvalidKey) {
		t.Fatalf("VisitFileStampsByPrefix(nil visit) = %v, want ErrInvalidKey", err)
	}
	if err := s1.VisitFileStamps(ctx, []string{"good", "bad\x00key"}, func(FileStamp) {}); !errors.Is(err, ErrInvalidKey) {
		t.Fatalf("VisitFileStamps(NUL key) = %v, want ErrInvalidKey", err)
	}
	canceled, cancel := context.WithCancel(ctx)
	cancel()
	if err := s1.VisitFileStamps(canceled, paths[:1], func(FileStamp) {}); !errors.Is(err, context.Canceled) {
		t.Fatalf("VisitFileStamps(canceled) = %v, want context.Canceled", err)
	}
	if err := s1.VisitFileStampsByPrefix(canceled, "Mathlib", func(FileStamp) {}); !errors.Is(err, context.Canceled) {
		t.Fatalf("VisitFileStampsByPrefix(canceled) = %v, want context.Canceled", err)
	}

	sClosed, err := Open(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	if err := sClosed.Close(); err != nil {
		t.Fatal(err)
	}
	if err := sClosed.VisitFileStamps(ctx, nil, func(FileStamp) {}); !errors.Is(err, ErrClosed) {
		t.Fatalf("VisitFileStamps(closed) = %v, want ErrClosed", err)
	}
	if err := sClosed.VisitFileStampsByPrefix(ctx, "Mathlib", func(FileStamp) {}); !errors.Is(err, ErrClosed) {
		t.Fatalf("VisitFileStampsByPrefix(closed) = %v, want ErrClosed", err)
	}
}
