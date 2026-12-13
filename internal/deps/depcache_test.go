package deps

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"runtime"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/fsutil"
)

func fileAlloc(t *testing.T, path string) int64 {
	t.Helper()
	info, err := os.Lstat(path)
	if err != nil {
		t.Fatalf("lstat %s: %v", path, err)
	}
	alloc := fsutil.StatInode(info).AllocBytes
	return alloc
}

func writeFilledFile(t *testing.T, path string, size int, mt time.Time) int64 {
	t.Helper()
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		t.Fatalf("mkdir %s: %v", path, err)
	}
	data := bytes.Repeat([]byte("a"), size)
	if err := os.WriteFile(path, data, 0o644); err != nil {
		t.Fatalf("write %s: %v", path, err)
	}
	if !mt.IsZero() {
		if err := os.Chtimes(path, mt, mt); err != nil {
			t.Fatalf("chtimes %s: %v", path, err)
		}
	}
	return fileAlloc(t, path)
}

func TestDefaultDepCacheDirPrecedence(t *testing.T) {
	home := filepath.Join(t.TempDir(), "home")
	xdg := filepath.Join(t.TempDir(), "xdg")
	custom := filepath.Join(t.TempDir(), "mathlib-custom")

	mkLookup := func(m map[string]string) func(string) (string, bool) {
		return func(k string) (string, bool) { v, ok := m[k]; return v, ok }
	}
	noHome := func() (string, error) { return "", errors.New("no home") }

	got, err := resolveDepCacheDir(abstract.DirPath(custom), mkLookup(map[string]string{"MATHLIB_CACHE_DIR": xdg}), noHome)
	if err != nil || got != custom {
		t.Fatalf("configured override = (%q, %v), want %q", got, err, custom)
	}
	got, err = resolveDepCacheDir("", mkLookup(map[string]string{"MATHLIB_CACHE_DIR": "  " + custom + " ", "XDG_CACHE_HOME": xdg, "HOME": home}), noHome)
	if err != nil || got != custom {
		t.Fatalf("MATHLIB_CACHE_DIR = (%q, %v), want %q", got, err, custom)
	}
	got, err = resolveDepCacheDir("", mkLookup(map[string]string{"MATHLIB_CACHE_DIR": "   ", "XDG_CACHE_HOME": xdg, "HOME": home}), noHome)
	wantXDG := filepath.Join(xdg, "mathlib")
	if err != nil || got != wantXDG {
		t.Fatalf("XDG_CACHE_HOME = (%q, %v), want %q", got, err, wantXDG)
	}
	got, err = resolveDepCacheDir("", mkLookup(map[string]string{"HOME": home}), noHome)
	wantHome := filepath.Join(home, ".cache", "mathlib")
	if err != nil || got != wantHome {
		t.Fatalf("HOME = (%q, %v), want %q", got, err, wantHome)
	}
	got, err = resolveDepCacheDir("", mkLookup(nil), func() (string, error) { return home, nil })
	if err != nil || got != wantHome {
		t.Fatalf("homeFn fallback = (%q, %v), want %q", got, err, wantHome)
	}
	if _, err := resolveDepCacheDir("", mkLookup(nil), noHome); err == nil {
		t.Fatal("expected error when no env or home resolves")
	}
	if _, err := resolveDepCacheDir(abstract.DirPath("bad\x00dir"), mkLookup(nil), noHome); err == nil {
		t.Fatal("expected error for NUL byte in configured dep cache dir")
	}
	if _, err := resolveDepCacheDir("", mkLookup(map[string]string{"MATHLIB_CACHE_DIR": "bad\x00dir"}), noHome); err == nil {
		t.Fatal("expected error for NUL byte in MATHLIB_CACHE_DIR")
	}

	// Verify exported DefaultDepCacheDir reads host env cleanly.
	t.Setenv("MATHLIB_CACHE_DIR", custom)
	def, err := DefaultDepCacheDir()
	if err != nil || string(def) != custom {
		t.Fatalf("DefaultDepCacheDir = (%q, %v), want %q", def, err, custom)
	}
}

func TestBytesToMiBRoundingAndOverflow(t *testing.T) {
	cases := []struct {
		in   int64
		want abstract.MiB
	}{
		{-10, 0},
		{0, 0},
		{bytesPerMiB/2 - 1, 0},
		{bytesPerMiB / 2, 1},
		{bytesPerMiB, 1},
		{bytesPerMiB + bytesPerMiB/2 - 1, 1},
		{bytesPerMiB + bytesPerMiB/2, 2},
		{math.MaxInt64, abstract.MiB(math.MaxInt64/bytesPerMiB + 1)},
	}
	for _, tc := range cases {
		if got := bytesToMiB(tc.in); got != tc.want {
			t.Errorf("bytesToMiB(%d) = %d, want %d", tc.in, got, tc.want)
		}
	}
}

func TestDepCacheDiskMiBReadOnlyAndHardlinks(t *testing.T) {
	missing := filepath.Join(t.TempDir(), "does-not-exist")
	got, err := DepCacheDiskMiB(abstract.DirPath(missing))
	if err != nil || got != 0 {
		t.Fatalf("missing dir: got (%d, %v), want (0, nil)", got, err)
	}
	if _, statErr := os.Lstat(missing); !errors.Is(statErr, os.ErrNotExist) {
		t.Fatalf("DepCacheDiskMiB created missing directory %s", missing)
	}
	if got, err := DepCacheDiskMiB(""); err != nil || got != 0 {
		t.Fatalf("empty dir path: got (%d, %v), want (0, nil)", got, err)
	}
	if _, err := DepCacheDiskMiB(abstract.DirPath("bad\x00path")); err == nil {
		t.Fatal("expected error for NUL byte path")
	}

	regFile := filepath.Join(t.TempDir(), "file.ltar")
	writeFilledFile(t, regFile, 16, time.Time{})
	if _, err := DepCacheDiskMiB(abstract.DirPath(regFile)); err == nil {
		t.Fatal("expected error when depCacheDir is a regular file")
	}

	cacheDir := t.TempDir()
	// Exact 1 MiB archive, hardlinked once, should count as 1 MiB (not 2 MiB).
	fA := filepath.Join(cacheDir, "aaaa.ltar")
	allocA := writeFilledFile(t, fA, int(bytesPerMiB), time.Time{})
	fB := filepath.Join(cacheDir, "bbbb.ltar")
	if err := os.Link(fA, fB); err != nil {
		t.Skipf("hardlinks unsupported: %v", err)
	}
	// Helper tools, dot-files, locks, and non-archive files are skipped.
	writeFilledFile(t, filepath.Join(cacheDir, "leantar-v0.1.0"), int(2*bytesPerMiB), time.Time{})
	writeFilledFile(t, filepath.Join(cacheDir, "curl-8.0"), int(bytesPerMiB), time.Time{})
	writeFilledFile(t, filepath.Join(cacheDir, ".hidden.ltar"), int(bytesPerMiB), time.Time{})
	writeFilledFile(t, filepath.Join(cacheDir, "aaaa.ltar.lock"), int(bytesPerMiB), time.Time{})
	writeFilledFile(t, filepath.Join(cacheDir, ".locks", "nested.ltar"), int(bytesPerMiB), time.Time{})
	writeFilledFile(t, filepath.Join(cacheDir, "README.txt"), int(bytesPerMiB), time.Time{})

	// Outside symlink must not be followed or counted.
	outside := filepath.Join(t.TempDir(), "escape.ltar")
	writeFilledFile(t, outside, int(2*bytesPerMiB), time.Time{})
	if err := os.Symlink(outside, filepath.Join(cacheDir, "sym.ltar")); err != nil && runtime.GOOS != "windows" {
		t.Fatalf("symlink: %v", err)
	}
	outSub := t.TempDir()
	writeFilledFile(t, filepath.Join(outSub, "inside.ltar"), int(2*bytesPerMiB), time.Time{})
	_ = os.Symlink(outSub, filepath.Join(cacheDir, "symdir"))

	_, totalBytes, err := scanDepCache(context.Background(), cacheDir)
	if err != nil {
		t.Fatalf("scanDepCache: %v", err)
	}
	if totalBytes != allocA {
		t.Fatalf("scanDepCache bytes = %d, want %d (single hardlink inode)", totalBytes, allocA)
	}
	mib, err := DepCacheDiskMiB(abstract.DirPath(cacheDir))
	if err != nil {
		t.Fatalf("DepCacheDiskMiB: %v", err)
	}
	if want := bytesToMiB(allocA); mib != want {
		t.Fatalf("DepCacheDiskMiB = %d, want %d", mib, want)
	}

	// Verify broken root symlink fails.
	broken := filepath.Join(t.TempDir(), "broken")
	if err := os.Symlink(filepath.Join(t.TempDir(), "nope"), broken); err == nil {
		if _, err := DepCacheDiskMiB(abstract.DirPath(broken)); err == nil {
			t.Fatal("expected error for broken symlink depCacheDir")
		}
	}

	// Sparse `.ltar` file on Unix allocates 0 disk blocks (`st_blocks == 0`).
	if runtime.GOOS != "windows" {
		sparseDir := t.TempDir()
		sp := filepath.Join(sparseDir, "sparse.ltar")
		f, err := os.Create(sp)
		if err != nil {
			t.Fatalf("create sparse: %v", err)
		}
		if err := f.Truncate(4 * bytesPerMiB); err != nil {
			_ = f.Close()
			t.Fatalf("truncate sparse: %v", err)
		}
		_ = f.Close()
		info, err := os.Lstat(sp)
		if err != nil {
			t.Fatalf("lstat sparse: %v", err)
		}
		allocSparse := fsutil.StatInode(info).AllocBytes
		if got, err := DepCacheDiskMiB(abstract.DirPath(sparseDir)); err != nil || got != bytesToMiB(allocSparse) {
			t.Fatalf("sparse DepCacheDiskMiB = (%d, %v), want %d", got, err, bytesToMiB(allocSparse))
		}
	}
}

func TestTrimDepCacheNoOpsAndGuards(t *testing.T) {
	dir := t.TempDir()
	keep := filepath.Join(dir, "keep.ltar")
	writeFilledFile(t, keep, int(bytesPerMiB), time.Time{})

	// targetMiB == 0 is a no-op (CleanRequest sentinel).
	rec, rm, err := TrimDepCache(context.Background(), abstract.DirPath(dir), 0, false)
	if err != nil || rec != 0 || rm != 0 {
		t.Fatalf("target=0: got (%d, %d, %v), want (0, 0, nil)", rec, rm, err)
	}
	if _, err := os.Stat(keep); err != nil {
		t.Fatalf("target=0 must not delete keep.ltar: %v", err)
	}
	// Negative target returns error.
	if _, _, err := TrimDepCache(context.Background(), abstract.DirPath(dir), -1, false); err == nil {
		t.Fatal("expected error for negative targetMiB")
	}
	// Huge targetMiB must not overflow int64.
	if rec, rm, err := TrimDepCache(context.Background(), abstract.DirPath(dir), abstract.MiB(math.MaxInt64), false); err != nil || rec != 0 || rm != 0 {
		t.Fatalf("huge targetMiB: got (%d, %d, %v), want (0, 0, nil)", rec, rm, err)
	}
	// Missing dir returns (0, 0, nil).
	missing := filepath.Join(t.TempDir(), "absent")
	if rec, rm, err := TrimDepCache(context.Background(), abstract.DirPath(missing), 1, false); err != nil || rec != 0 || rm != 0 {
		t.Fatalf("missing dir: got (%d, %d, %v), want (0, 0, nil)", rec, rm, err)
	}
	// Context canceled returns context.Canceled immediately.
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	if _, _, err := TrimDepCache(ctx, abstract.DirPath(dir), 1, false); !errors.Is(err, context.Canceled) {
		t.Fatalf("canceled err = %v, want context.Canceled", err)
	}
}

func TestTrimDepCacheMtimeOrderTieBreakDryRunAndPreserve(t *testing.T) {
	dir := t.TempDir()
	base := time.Date(2026, 1, 1, 0, 0, 0, 0, time.UTC)

	fOldA := filepath.Join(dir, "b_tie.ltar")
	fOldB := filepath.Join(dir, "a_tie.ltar")
	fSidecar := filepath.Join(dir, "old.ltar.hash")
	fPart := filepath.Join(dir, "dl.ltar.1234.part")
	fNew := filepath.Join(dir, "newest.ltar")

	allocOldA := writeFilledFile(t, fOldA, int(bytesPerMiB), base)
	allocOldB := writeFilledFile(t, fOldB, int(bytesPerMiB), base) // same mtime -> "a_tie.ltar" before "b_tie.ltar"
	allocSide := writeFilledFile(t, fSidecar, int(bytesPerMiB), base.Add(1*time.Minute))
	allocPart := writeFilledFile(t, fPart, int(bytesPerMiB), base.Add(2*time.Minute))
	allocNew := writeFilledFile(t, fNew, int(bytesPerMiB), base.Add(10*time.Minute))
	_ = allocOldA + allocOldB + allocSide + allocPart

	// Preserved files that must NEVER be removed even under tight trim target.
	leantar := filepath.Join(dir, "leantar-v0.1.0")
	leantarExt := filepath.Join(dir, "leantar.bin")
	hiddenLock := filepath.Join(dir, ".cache.lock")
	ltarLock := filepath.Join(dir, "newest.ltar.lock")
	note := filepath.Join(dir, "notes.txt")
	outside := filepath.Join(t.TempDir(), "outside.ltar")
	writeFilledFile(t, leantar, 8192, base.Add(-time.Hour))
	writeFilledFile(t, leantarExt, 8192, base.Add(-time.Hour))
	writeFilledFile(t, hiddenLock, 4096, base.Add(-time.Hour))
	writeFilledFile(t, ltarLock, 4096, base.Add(-time.Hour))
	writeFilledFile(t, note, 4096, base.Add(-time.Hour))
	writeFilledFile(t, outside, int(bytesPerMiB), base.Add(-time.Hour))
	sym := filepath.Join(dir, "external.ltar")
	_ = os.Symlink(outside, sym)

	// DryRun to target 2 MiB: expects removing a_tie, b_tie, and old.ltar.hash (leaving dl.ltar.1234.part + newest.ltar = 2 MiB).
	targetMiB := bytesToMiB(allocNew + allocPart)
	dryRec, dryRm, err := TrimDepCache(context.Background(), abstract.DirPath(dir), targetMiB, true)
	if err != nil {
		t.Fatalf("dry-run TrimDepCache: %v", err)
	}
	if dryRm != 3 || dryRec < 2 {
		t.Fatalf("dry-run = (reclaimed=%d MiB, removed=%d), want removed=3", dryRec, dryRm)
	}
	// Verify every file still exists on disk after dry-run.
	for _, p := range []string{fOldA, fOldB, fSidecar, fPart, fNew} {
		if _, err := os.Stat(p); err != nil {
			t.Fatalf("dry-run removed %s", p)
		}
	}

	// Tie-break precision: trim to 4 * bytes via internal helper removes ONLY a_tie.ltar!
	tieBytes := allocOldA + allocSide + allocPart + allocNew
	rm1, _, err := trimDepCacheBytes(context.Background(), dir, tieBytes, false)
	if err != nil || rm1 != 1 {
		t.Fatalf("tie-break trim removed=%d err=%v, want 1", rm1, err)
	}
	if _, err := os.Stat(fOldB); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("expected a_tie.ltar deleted first on tie-break, stat err=%v", err)
	}
	if _, err := os.Stat(fOldA); err != nil {
		t.Fatalf("expected b_tie.ltar retained after tie-break: %v", err)
	}

	// Now live TrimDepCache down to target 1 MiB (only newest.ltar remains).
	liveRec, liveRm, err := TrimDepCache(context.Background(), abstract.DirPath(dir), bytesToMiB(allocNew), false)
	if err != nil {
		t.Fatalf("live TrimDepCache: %v", err)
	}
	if liveRm != 3 || liveRec != bytesToMiB(allocOldA+allocSide+allocPart) {
		t.Fatalf("live trim = (reclaimed=%d, removed=%d), want removed=3", liveRec, liveRm)
	}
	for _, kept := range []string{fNew, leantar, leantarExt, hiddenLock, ltarLock, note, outside} {
		if _, err := os.Stat(kept); err != nil {
			t.Fatalf("expected preserved file %s to remain: %v", kept, err)
		}
	}
	if after, err := DepCacheDiskMiB(abstract.DirPath(dir)); err != nil || after > bytesToMiB(allocNew) {
		t.Fatalf("after DepCacheDiskMiB = (%d, %v), want <= %d", after, err, bytesToMiB(allocNew))
	}
}

func TestTrimDepCacheHardlinkRefCount(t *testing.T) {
	dir := t.TempDir()
	t0 := time.Date(2026, 1, 1, 0, 0, 0, 0, time.UTC)
	old1 := filepath.Join(dir, "h1.ltar")
	old2 := filepath.Join(dir, "h2.ltar")
	keep := filepath.Join(dir, "keep.ltar")

	allocOld := writeFilledFile(t, old1, 65536, t0)
	if err := os.Link(old1, old2); err != nil {
		t.Skipf("hardlinks unsupported: %v", err)
	}
	if err := os.Chtimes(old2, t0.Add(time.Second), t0.Add(time.Second)); err != nil {
		t.Fatalf("chtimes: %v", err)
	}
	allocKeep := writeFilledFile(t, keep, 65536, t0.Add(time.Hour))

	// Must unlink BOTH h1.ltar and h2.ltar to drop usage from (allocOld+allocKeep) to allocKeep.
	rm, reclaimed, err := trimDepCacheBytes(context.Background(), dir, allocKeep, false)
	if err != nil {
		t.Fatalf("trimDepCacheBytes: %v", err)
	}
	if rm != 2 || reclaimed != allocOld {
		t.Fatalf("got (rm=%d, reclaimed=%d), want (2, %d)", rm, reclaimed, allocOld)
	}
	if _, err := os.Stat(keep); err != nil {
		t.Fatalf("keep.ltar must survive: %v", err)
	}
}

func TestIsDepCacheArchiveNames(t *testing.T) {
	allow := []string{"abc.ltar", "ABC.LTAR", "abc.ltar.hash", "abc.ltar.part", "abc.ltar.1234.part"}
	for _, n := range allow {
		if !isDepCacheArchive(n) {
			t.Errorf("isDepCacheArchive(%q) = false, want true", n)
		}
	}
	deny := []string{"", ".", ".ltar", ".abc.ltar", ".lock", "leantar", "leantar-v0.1.0", "leantar-v0.1.ltar", "leantar.exe", "curl-8.0", "abc.ltar.lock", "abc.part", "README.md", "foo.olean"}
	for _, n := range deny {
		if isDepCacheArchive(n) {
			t.Errorf("isDepCacheArchive(%q) = true, want false", n)
		}
	}
}

func TestTrimDepCacheExternalHardlinkAccounting(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("st_nlink hardlink accounting is Unix-only")
	}
	dir := t.TempDir()
	extDir := t.TempDir()
	t0 := time.Date(2026, 1, 1, 0, 0, 0, 0, time.UTC)

	// Oldest archive hardlinked externally outside depCacheDir (st_nlink == 2).
	extArchived := filepath.Join(dir, "ext.ltar")
	allocExt := writeFilledFile(t, extArchived, 65536, t0)
	extPin := filepath.Join(extDir, "pinned.ltar")
	if err := os.Link(extArchived, extPin); err != nil {
		t.Skipf("hardlinks unsupported: %v", err)
	}
	// Second oldest archive hardlinked to a non-archive sibling inside depCacheDir (st_nlink == 2).
	sibArchived := filepath.Join(dir, "sib.ltar")
	_ = writeFilledFile(t, sibArchived, 65536, t0.Add(time.Minute))
	sibPin := filepath.Join(dir, "keep.bin")
	if err := os.Link(sibArchived, sibPin); err != nil {
		t.Fatalf("link sib: %v", err)
	}
	// Newest solo archive (st_nlink == 1) that must survive when target == allocKeep.
	keep := filepath.Join(dir, "keep.ltar")
	allocKeep := writeFilledFile(t, keep, 65536, t0.Add(time.Hour))

	// Dry-run removes both ext.ltar and sib.ltar from cache footprint, reports 0 bytes freed.
	dryRm, dryRec, err := trimDepCacheBytes(context.Background(), dir, allocKeep, true)
	if err != nil {
		t.Fatalf("dry trimDepCacheBytes: %v", err)
	}
	if dryRm != 2 || dryRec != 0 {
		t.Fatalf("dry got (rm=%d, reclaimed=%d), want (2, 0)", dryRm, dryRec)
	}
	// Live run unlinks both old entries without over-evicting keep.ltar, and reports 0 reclaimed.
	rm, rec, err := trimDepCacheBytes(context.Background(), dir, allocKeep, false)
	if err != nil {
		t.Fatalf("live trimDepCacheBytes: %v", err)
	}
	if rm != 2 || rec != 0 {
		t.Fatalf("live got (rm=%d, reclaimed=%d), want (2, 0)", rm, rec)
	}
	if _, err := os.Stat(extArchived); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("ext.ltar must be removed, err=%v", err)
	}
	if _, err := os.Stat(sibArchived); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("sib.ltar must be removed, err=%v", err)
	}
	for _, survive := range []string{keep, extPin, sibPin} {
		if _, err := os.Stat(survive); err != nil {
			t.Fatalf("expected %s to survive: %v", survive, err)
		}
	}
	// Cache footprint after trimming equals allocKeep (not 0 or inflated by non-archive keep.bin).
	_, afterBytes, err := scanDepCache(context.Background(), dir)
	if err != nil || afterBytes != allocKeep {
		t.Fatalf("after scanDepCache bytes = (%d, %v), want %d (allocExt=%d)", afterBytes, err, allocKeep, allocExt)
	}

	// Mid-loop removal failure after unlinking only 1 of 2 in-cache hardlinks must report 0 reclaimed.
	if os.Geteuid() != 0 {
		pDir := t.TempDir()
		subA := filepath.Join(pDir, "a")
		subZ := filepath.Join(pDir, "z")
		if err := os.MkdirAll(subA, 0o755); err != nil {
			t.Fatalf("mkdir subA: %v", err)
		}
		if err := os.MkdirAll(subZ, 0o755); err != nil {
			t.Fatalf("mkdir subZ: %v", err)
		}
		h1 := filepath.Join(subA, "dup.ltar")
		h2 := filepath.Join(subZ, "dup.ltar")
		_ = writeFilledFile(t, h1, 65536, t0)
		if err := os.Link(h1, h2); err != nil {
			t.Fatalf("link h2: %v", err)
		}
		if err := os.Chmod(subZ, 0o555); err != nil {
			t.Fatalf("chmod subZ: %v", err)
		}
		t.Cleanup(func() { _ = os.Chmod(subZ, 0o755) })
		rmP, recP, errP := trimDepCacheBytes(context.Background(), pDir, 1, false)
		if errP == nil {
			t.Fatalf("expected error removing %s in read-only dir", h2)
		}
		if rmP != 1 || recP != 0 {
			t.Fatalf("partial hardlink trim = (rm=%d, rec=%d), want (1, 0)", rmP, recP)
		}
		if errors.Is(errP, ErrInvalidInput) {
			t.Fatalf("permission error must not match ErrInvalidInput: %v", errP)
		}
	}
}

func TestDepCacheErrorClassification(t *testing.T) {
	noHome := func() (string, error) { return "", errors.New("no home") }
	mkLookup := func(m map[string]string) func(string) (string, bool) {
		return func(k string) (string, bool) { v, ok := m[k]; return v, ok }
	}
	checkInvalid := func(label string, err error) {
		t.Helper()
		if err == nil {
			t.Fatalf("%s: expected error, got nil", label)
		}
		if !errors.Is(err, ErrInvalidInput) {
			t.Fatalf("%s: errors.Is(err, ErrInvalidInput) = false for %v", label, err)
		}
		if k, ok := ErrorKind(err); !ok || k != abstract.ErrInvalidInput {
			t.Fatalf("%s: ErrorKind = (%q, %v), want (%q, true)", label, k, ok, abstract.ErrInvalidInput)
		}
	}

	_, err := resolveDepCacheDir(abstract.DirPath("bad\x00dir"), mkLookup(nil), noHome)
	checkInvalid("resolveDepCacheDir cfg NUL", err)
	_, err = resolveDepCacheDir("", mkLookup(map[string]string{"MATHLIB_CACHE_DIR": "bad\x00env"}), noHome)
	checkInvalid("resolveDepCacheDir env NUL", err)

	reg := filepath.Join(t.TempDir(), "file.ltar")
	writeFilledFile(t, reg, 8, time.Time{})
	_, err = DepCacheDiskMiB(abstract.DirPath("bad\x00path"))
	checkInvalid("DepCacheDiskMiB NUL", err)
	_, err = DepCacheDiskMiB(abstract.DirPath(reg))
	checkInvalid("DepCacheDiskMiB file", err)

	_, _, err = TrimDepCache(context.Background(), abstract.DirPath("bad\x00path"), 1, false)
	checkInvalid("TrimDepCache NUL", err)
	_, _, err = TrimDepCache(context.Background(), abstract.DirPath(t.TempDir()), -1, false)
	checkInvalid("TrimDepCache negative target", err)
	_, _, err = TrimDepCache(context.Background(), abstract.DirPath(reg), 1, false)
	checkInvalid("TrimDepCache file", err)

	if runtime.GOOS != "windows" {
		broken := filepath.Join(t.TempDir(), "broken")
		if sErr := os.Symlink(filepath.Join(t.TempDir(), "missing"), broken); sErr == nil {
			_, err = DepCacheDiskMiB(abstract.DirPath(broken))
			checkInvalid("DepCacheDiskMiB broken symlink", err)
			_, _, err = TrimDepCache(context.Background(), abstract.DirPath(broken), 1, false)
			checkInvalid("TrimDepCache broken symlink", err)
		}
	}

	// Context cancellation & deadline classification.
	cCtx, cancel := context.WithCancel(context.Background())
	cancel()
	if _, _, err = TrimDepCache(cCtx, abstract.DirPath(t.TempDir()), 1, false); err == nil {
		t.Fatal("expected canceled error")
	} else if k, ok := ErrorKind(err); !ok || k != abstract.ErrCanceled || errors.Is(err, ErrInvalidInput) {
		t.Fatalf("canceled ErrorKind = (%q, %v), isInvalid=%v", k, ok, errors.Is(err, ErrInvalidInput))
	}
	dCtx, dCancel := context.WithDeadline(context.Background(), time.Now().Add(-time.Second))
	defer dCancel()
	if _, _, err = TrimDepCache(dCtx, abstract.DirPath(t.TempDir()), 1, false); err == nil {
		t.Fatal("expected deadline error")
	} else if k, ok := ErrorKind(err); !ok || k != abstract.ErrTimedOut {
		t.Fatalf("deadline ErrorKind = (%q, %v), want ErrTimedOut", k, ok)
	}

	// Non-invalid depError, nil, and plain errors.
	if k, ok := ErrorKind(nil); ok || k != "" {
		t.Fatalf("ErrorKind(nil) = (%q, %v), want (\"\", false)", k, ok)
	}
	if k, ok := ErrorKind(errors.New("plain io failure")); ok || k != "" {
		t.Fatalf("ErrorKind(plain) = (%q, %v), want (\"\", false)", k, ok)
	}
	missErr := errMissing("missing pkg")
	if k, ok := ErrorKind(missErr); !ok || k != abstract.ErrMissingDep || errors.Is(missErr, ErrInvalidInput) {
		t.Fatalf("ErrorKind(missing) = (%q, %v)", k, ok)
	}
	if k, ok := ErrorKind(ErrInvalidInput); !ok || k != abstract.ErrInvalidInput {
		t.Fatalf("ErrorKind(sentinel) = (%q, %v)", k, ok)
	}
	_, noEnvErr := resolveDepCacheDir("", mkLookup(nil), noHome)
	if noEnvErr == nil || errors.Is(noEnvErr, ErrInvalidInput) {
		t.Fatalf("missing-env err should not match ErrInvalidInput: %v", noEnvErr)
	}
}

func TestDepCacheDiskMiBContextSampledLargeCache(t *testing.T) {
	dir := t.TempDir()
	// Create > depCacheExactFileLimit (4096) files to exercise the stratified
	// sampling path across both .ltar archives and .ltar.hash files.
	const (
		nArchives = 4200
		nHashes   = 500
	)
	archPayload := bytes.Repeat([]byte("a"), 8192)
	hashPayload := []byte("0123456789abcdef\n")
	for i := range nArchives {
		p := filepath.Join(dir, fmt.Sprintf("%06x.ltar", i))
		if err := os.WriteFile(p, archPayload, 0o600); err != nil {
			t.Fatal(err)
		}
	}
	for i := range nHashes {
		p := filepath.Join(dir, fmt.Sprintf("%06x.ltar.hash", i))
		if err := os.WriteFile(p, hashPayload, 0o600); err != nil {
			t.Fatal(err)
		}
	}
	// Hidden files and non-archive files must be ignored.
	if err := os.WriteFile(filepath.Join(dir, ".hidden.ltar"), bytes.Repeat([]byte("h"), 4*1024*1024), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "leantar-bin"), bytes.Repeat([]byte("b"), 4*1024*1024), 0o600); err != nil {
		t.Fatal(err)
	}

	_, exactTotal, err := scanDepCache(context.Background(), dir)
	if err != nil {
		t.Fatalf("scanDepCache: %v", err)
	}
	wantMiB := bytesToMiB(exactTotal)

	gotMiB, err := DepCacheDiskMiBContext(context.Background(), abstract.DirPath(dir))
	if err != nil {
		t.Fatalf("DepCacheDiskMiBContext: %v", err)
	}
	diff := gotMiB - wantMiB
	if diff < 0 {
		diff = -diff
	}
	if diff > 2 {
		t.Fatalf("sampled DepCacheDiskMiBContext = %d MiB, exact = %d MiB (diff=%d > 2)", gotMiB, wantMiB, diff)
	}

	cctx, cancel := context.WithCancel(context.Background())
	cancel()
	if _, err := DepCacheDiskMiBContext(cctx, abstract.DirPath(dir)); !errors.Is(err, context.Canceled) {
		t.Fatalf("canceled DepCacheDiskMiBContext err = %v, want context.Canceled", err)
	}
}
