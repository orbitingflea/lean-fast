package toolchain

import (
	"fmt"
	"os"
	"path/filepath"
	"runtime"
)

// Distinct path types enforce isolation at compile time: exploration `.olean` writes accept only
// OverlayLibDir, never ReadOnlySearchDir (donor `.lake/packages` or toolchain `lib/lean`).
type (
	SysrootDir        string
	OverlayDir        string
	OverlayLibDir     string
	ReadOnlySearchDir string
)

func (s SysrootDir) String() string { return string(s) }

func (s SysrootDir) BinLean() string {
	return filepath.Join(string(s), "bin", exeSuffix("lean"))
}

func (s SysrootDir) BinLeanc() string {
	return filepath.Join(string(s), "bin", exeSuffix("leanc"))
}

func (s SysrootDir) binLake() string {
	return filepath.Join(string(s), "bin", exeSuffix("lake"))
}

func (s SysrootDir) LibLeanDir() ReadOnlySearchDir {
	return ReadOnlySearchDir(filepath.Join(string(s), "lib", "lean"))
}

func (d OverlayDir) String() string { return string(d) }

func (d OverlayDir) DonorRecordPath() string {
	return filepath.Join(string(d), "donor.json")
}

func (d OverlayDir) LibDir() OverlayLibDir {
	return OverlayLibDir(filepath.Join(string(d), "lib", "lean"))
}

func (d OverlayLibDir) String() string     { return string(d) }
func (d ReadOnlySearchDir) String() string { return string(d) }

func exeSuffix(name string) string {
	if runtime.GOOS == "windows" {
		return name + ".exe"
	}
	return name
}

// CanonicalPathAllowMissingTail resolves symlinks on the deepest existing ancestor of p while
// preserving missing trailing path components.
func CanonicalPathAllowMissingTail(p string) (string, error) {
	abs, err := filepath.Abs(p)
	if err != nil {
		return "", err
	}
	var tail []string
	cur := abs
	for {
		realCur, rErr := filepath.EvalSymlinks(cur)
		if rErr == nil {
			for i := len(tail) - 1; i >= 0; i-- {
				realCur = filepath.Join(realCur, tail[i])
			}
			return filepath.Clean(realCur), nil
		}
		parent := filepath.Dir(cur)
		if parent == cur {
			return filepath.Clean(abs), nil
		}
		tail = append(tail, filepath.Base(cur))
		cur = parent
	}
}

// AnchorExistingDir walks upward from p until an existing file or directory is found, returning
// the directory containing it (or p itself if p is a directory).
func AnchorExistingDir(p string) (string, error) {
	abs, err := filepath.Abs(p)
	if err != nil {
		return "", err
	}
	cur := abs
	for {
		st, sErr := os.Stat(cur)
		if sErr == nil {
			if st.IsDir() {
				return cur, nil
			}
			return filepath.Dir(cur), nil
		}
		if !os.IsNotExist(sErr) {
			return "", sErr
		}
		parent := filepath.Dir(cur)
		if parent == cur {
			return "", fmt.Errorf("no existing ancestor for %q: %w", p, os.ErrNotExist)
		}
		cur = parent
	}
}
