//go:build formal

package store

import (
	"errors"
	"os"
	"path/filepath"
	"testing"
)

// TestFormalStorePathContainment exhaustively verifies I9 path-containment and
// symlink-escape defenses in internal/store/paths.go.
func TestFormalStorePathContainment(t *testing.T) {
	// 1. Exhaustive relDir lattice: combinations of safe and adversarial segments.
	badRelDirs := []string{
		"",
		"\x00",
		"ab\x00cd",
		"/",
		"/etc/passwd",
		"ab\\cd",
		".",
		"..",
		"../escape",
		"ab/..",
		"ab/../cd",
		"ab/./cd",
		"ab//cd",
		"ab/",
		"/ab/cd",
		"a/b/..",
	}
	for _, rel := range badRelDirs {
		if _, err := validateRelDir(rel); err == nil {
			t.Fatalf("I9 violation: validateRelDir accepted adversarial path %q", rel)
		}
	}
	goodRelDirs := []string{
		"ab/abcdef0123456789",
		"00/key",
		"a/b/c",
	}
	for _, rel := range goodRelDirs {
		got, err := validateRelDir(rel)
		if err != nil || got != rel {
			t.Fatalf("I9 violation: validateRelDir rejected valid path %q: got=%q err=%v", rel, got, err)
		}
	}

	// 2. Worktree key single-segment containment lattice.
	badWorktreeKeys := []string{
		"",
		".",
		"..",
		"a/b",
		"a\\b",
		"wt\x001",
		"/abs",
	}
	for _, k := range badWorktreeKeys {
		if err := validateWorktreeKey(k); err == nil {
			t.Fatalf("I9 violation: validateWorktreeKey accepted unsafe key %q", k)
		}
	}
	if err := validateWorktreeKey("wt_0123456789abcdef"); err != nil {
		t.Fatalf("I9 violation: validateWorktreeKey rejected valid key: %v", err)
	}

	// 3. resolveSubpath and ensureNoSymlinkUnder containment against symlink escape.
	root := t.TempDir()
	base := filepath.Join(root, "cache", "modules")
	outside := filepath.Join(root, "outside")
	if err := os.MkdirAll(filepath.Join(base, "ab"), 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(outside, 0o700); err != nil {
		t.Fatal(err)
	}
	if _, err := resolveSubpath(base, "../outside"); !errors.Is(err, ErrPathEscape) {
		t.Fatalf("I9 violation: resolveSubpath failed to reject escape: %v", err)
	}
	if _, err := resolveSubpath(base, "."); !errors.Is(err, ErrPathEscape) {
		t.Fatalf("I9 violation: resolveSubpath must reject base dir itself ('.'): %v", err)
	}

	// Symlinked intermediate dir inside cache root MUST be rejected by ensureNoSymlinkUnder.
	symPrefix := filepath.Join(base, "cd")
	if err := os.Symlink(outside, symPrefix); err != nil {
		t.Fatal(err)
	}
	if err := ensureNoSymlinkUnder(base, filepath.Join(symPrefix, "bundle")); !errors.Is(err, ErrPathEscape) {
		t.Fatalf("I9 violation: ensureNoSymlinkUnder allowed intermediate symlink: %v", err)
	}
	// Symlinked base dir itself MUST be rejected.
	symBase := filepath.Join(root, "sym-modules")
	if err := os.Symlink(outside, symBase); err != nil {
		t.Fatal(err)
	}
	if err := ensureNoSymlinkUnder(symBase, filepath.Join(symBase, "ab", "key")); !errors.Is(err, ErrPathEscape) {
		t.Fatalf("I9 violation: ensureNoSymlinkUnder allowed symlinked base dir: %v", err)
	}
	// Real non-symlink path (existing or non-existing leaf) MUST pass.
	if err := ensureNoSymlinkUnder(base, filepath.Join(base, "ab", "newkey")); err != nil {
		t.Fatalf("I9 violation: ensureNoSymlinkUnder rejected clean path: %v", err)
	}

	// 4. parseTempOwnerPID lattice: strictly accepts only tmp.<pid>.<seq>, run.<pid>.<seq>, tmp.del.<pid>.<seq>.
	pidCases := []struct {
		name    string
		wantPID int
		wantOK  bool
	}{
		{"tmp.123.1", 123, true},
		{"run.42.99", 42, true},
		{"tmp.del.77.0", 77, true},
		{"tmp.0.1", 0, false},
		{"tmp.-1.1", 0, false},
		{"tmp.abc.1", 0, false},
		{"tmp.123.abc", 0, false},
		{"tmp.123", 0, false},
		{"tmp.123.1.2", 0, false},
		{"other.123.1", 0, false},
		{"", 0, false},
	}
	for _, tc := range pidCases {
		gotPID, gotOK := parseTempOwnerPID(tc.name)
		if gotOK != tc.wantOK || gotPID != tc.wantPID {
			t.Fatalf("I9 violation: parseTempOwnerPID(%q)=(%d,%v) want (%d,%v)",
				tc.name, gotPID, gotOK, tc.wantPID, tc.wantOK)
		}
	}

	t.Logf("I9 store paths verified %d relDir, %d worktreeKey, and %d temp-PID cases",
		len(badRelDirs)+len(goodRelDirs), len(badWorktreeKeys)+1, len(pidCases))
}
