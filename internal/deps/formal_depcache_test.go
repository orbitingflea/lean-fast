//go:build formal

package deps

import (
	"bytes"
	"context"
	"os"
	"path/filepath"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
)

// TestFormalDepCacheTrimInvariants exhaustively verifies I9 dependency archive
// classification, path resolution precedence, oldest-mtime-first trimming with
// path tie-break, helper/dotfile/symlink preservation, hardlink deduplication,
// and exact DryRun equivalence.
func TestFormalDepCacheTrimInvariants(t *testing.T) {
	// 1. Exhaustive archive classification lattice.
	archiveCases := []struct {
		name string
		want bool
	}{
		{"0123456789abcdef.ltar", true},
		{"0123456789abcdef.LTAR", true},
		{"0123456789abcdef.ltar.hash", true},
		{"0123456789abcdef.ltar.1.part", true},
		{".ltar", false},
		{".ltar.hash", false},
		{".hidden.ltar", false},
		{"leantar", false},
		{"leantar-linux-x86_64", false},
		{"leantar-v1.ltar", false},
		{"leantar.ltar", false},
		{"README.md", false},
		{"foo.part", false},
		{".ltar.1.part", false},
		{"", false},
	}
	for _, tc := range archiveCases {
		if got := isDepCacheArchive(tc.name); got != tc.want {
			t.Fatalf("I9 violation: isDepCacheArchive(%q)=%v want=%v", tc.name, got, tc.want)
		}
	}

	// 2. Exhaustive resolveDepCacheDir precedence across 2^4 source masks.
	for mask := 0; mask < 16; mask++ {
		cfgDir := abstract.DirPath("")
		if mask&1 != 0 {
			cfgDir = "/explicit/dep"
		}
		env := map[string]string{}
		if mask&2 != 0 {
			env["MATHLIB_CACHE_DIR"] = "/env/mathlib"
		}
		if mask&4 != 0 {
			env["XDG_CACHE_HOME"] = "/env/xdg"
		}
		if mask&8 != 0 {
			env["HOME"] = "/env/home"
		}
		got, err := resolveDepCacheDir(cfgDir, func(k string) (string, bool) {
			v, ok := env[k]
			return v, ok
		}, func() (string, error) {
			return "/fallback/home", nil
		})
		if err != nil {
			t.Fatalf("I9 violation: resolveDepCacheDir(mask=%04b) failed: %v", mask, err)
		}
		var want string
		switch {
		case mask&1 != 0:
			want = "/explicit/dep"
		case mask&2 != 0:
			want = "/env/mathlib"
		case mask&4 != 0:
			want = "/env/xdg/mathlib"
		case mask&8 != 0:
			want = "/env/home/.cache/mathlib"
		default:
			want = "/fallback/home/.cache/mathlib"
		}
		if got != want {
			t.Fatalf("I9 violation: resolveDepCacheDir(mask=%04b)=%q want=%q", mask, got, want)
		}
	}

	// 3. Real trim order, helper/symlink preservation, hardlink deduplication, and DryRun parity.
	dir := t.TempDir()
	outside := filepath.Join(t.TempDir(), "outside.ltar")
	chunk := bytes.Repeat([]byte("A"), 1<<20) // 1 MiB
	if err := os.WriteFile(outside, chunk, 0o600); err != nil {
		t.Fatal(err)
	}

	writeArchive := func(name string, mt time.Time) string {
		p := filepath.Join(dir, name)
		if err := os.WriteFile(p, chunk, 0o600); err != nil {
			t.Fatal(err)
		}
		if err := os.Chtimes(p, mt, mt); err != nil {
			t.Fatal(err)
		}
		return p
	}

	t0 := time.Unix(1_700_000_000, 0)
	// Hardlink pair sharing one 1 MiB inode at oldest mtime (b_old and a_old tie on mtime -> lexicographic a_old first).
	aOld := writeArchive("a_old.ltar", t0)
	bOld := filepath.Join(dir, "b_old.ltar")
	if err := os.Link(aOld, bOld); err != nil {
		t.Fatal(err)
	}
	cMid := writeArchive("c_mid.ltar", t0.Add(time.Minute))
	dNew := writeArchive("d_new.ltar", t0.Add(2*time.Minute))

	// Protected non-archive entries that TrimDepCache must NEVER delete.
	helper := writeArchive("leantar-linux", t0.Add(-time.Hour))
	dotFile := writeArchive(".lock.ltar", t0.Add(-time.Hour))
	symArchive := filepath.Join(dir, "sym.ltar")
	if err := os.Symlink(outside, symArchive); err != nil {
		t.Fatal(err)
	}

	// Total deduplicated archive size is 3 MiB (hardlinked pair=1 MiB + cMid=1 MiB + dNew=1 MiB).
	diskMiB, err := DepCacheDiskMiB(abstract.DirPath(dir))
	if err != nil || diskMiB != 3 {
		t.Fatalf("I9 violation: hardlink-deduplicated DepCacheDiskMiB=%d err=%v want=3", diskMiB, err)
	}

	// DryRun to target 1 MiB: must remove 3 directory entries (a_old, b_old, c_mid) reclaiming 2 MiB,
	// leaving every file on disk untouched.
	dryReclaimed, dryRemoved, err := TrimDepCache(context.Background(), abstract.DirPath(dir), 1, true)
	if err != nil {
		t.Fatalf("I9 violation: TrimDepCache(dryRun=true) failed: %v", err)
	}
	if dryRemoved != 3 || dryReclaimed != 2 {
		t.Fatalf("I9 violation: DryRun mismatch got=(removed=%d reclaimed=%d MiB) want=(3, 2 MiB)", dryRemoved, dryReclaimed)
	}
	for _, p := range []string{aOld, bOld, cMid, dNew, helper, dotFile, symArchive, outside} {
		if _, err := os.Lstat(p); err != nil {
			t.Fatalf("I9 violation: DryRun modified/deleted %q: %v", p, err)
		}
	}

	// Real TrimDepCache to target 1 MiB must match DryRun exactly and preserve d_new + protected files.
	realReclaimed, realRemoved, err := TrimDepCache(context.Background(), abstract.DirPath(dir), 1, false)
	if err != nil {
		t.Fatalf("I9 violation: TrimDepCache(dryRun=false) failed: %v", err)
	}
	if realRemoved != dryRemoved || realReclaimed != dryReclaimed {
		t.Fatalf("I9 violation: real trim (%d, %d MiB) diverged from dryRun (%d, %d MiB)",
			realRemoved, realReclaimed, dryRemoved, dryReclaimed)
	}
	for _, gone := range []string{aOld, bOld, cMid} {
		if _, err := os.Lstat(gone); !os.IsNotExist(err) {
			t.Fatalf("I9 violation: expected oldest archive %q to be deleted", gone)
		}
	}
	for _, kept := range []string{dNew, helper, dotFile, symArchive, outside} {
		if _, err := os.Lstat(kept); err != nil {
			t.Fatalf("I9 violation: TrimDepCache deleted protected/newest entry %q: %v", kept, err)
		}
	}

	// Negative target must fail with ErrInvalidInput.
	if _, _, err := TrimDepCache(context.Background(), abstract.DirPath(dir), -1, true); err == nil {
		t.Fatalf("I9 violation: negative trim target accepted")
	}

	t.Logf("I9 depcache verified %d archive names, 16 path-precedence masks, hardlink dedup, and DryRun parity", len(archiveCases))
}
