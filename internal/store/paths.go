package store

import (
	"errors"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"time"
)

func validateKey(key string) error {
	if key == "" || strings.ContainsRune(key, 0) {
		return fmt.Errorf("%w: key must be non-empty without NUL bytes", ErrInvalidKey)
	}
	return nil
}

func validateWorktreeKey(key string) error {
	if err := validateKey(key); err != nil {
		return err
	}
	if key == "." || key == ".." || strings.ContainsAny(key, "/\\") {
		return fmt.Errorf("%w: worktree key %q must be a single path segment", ErrPathEscape, key)
	}
	if filepath.VolumeName(key) != "" {
		return fmt.Errorf("%w: worktree key %q contains volume prefix", ErrPathEscape, key)
	}
	return nil
}

// validateRelDir checks that relDir is a clean relative path under <cacheDir>/modules/
// with no absolute root, traversal segments, backslashes, or empty components.
func validateRelDir(relDir string) (string, error) {
	if relDir == "" || strings.ContainsRune(relDir, 0) {
		return "", fmt.Errorf("%w: empty or NUL module path", ErrInvalidPath)
	}
	if strings.Contains(relDir, "\\") {
		return "", fmt.Errorf("%w: backslash in module path %q", ErrPathEscape, relDir)
	}
	if strings.HasPrefix(relDir, "/") || filepath.IsAbs(relDir) || filepath.VolumeName(relDir) != "" {
		return "", fmt.Errorf("%w: absolute module path %q", ErrPathEscape, relDir)
	}
	parts := strings.Split(relDir, "/")
	for _, seg := range parts {
		if seg == "" || seg == "." || seg == ".." {
			return "", fmt.Errorf("%w: invalid path segment %q in %q", ErrPathEscape, seg, relDir)
		}
	}
	return strings.Join(parts, "/"), nil
}

func resolveSubpath(baseDir, relSlash string) (string, error) {
	target := filepath.Join(baseDir, filepath.FromSlash(relSlash))
	rel, err := filepath.Rel(baseDir, target)
	if err != nil {
		return "", fmt.Errorf("%w: %v", ErrPathEscape, err)
	}
	if rel == "." || rel == ".." || strings.HasPrefix(rel, ".."+string(filepath.Separator)) {
		return "", fmt.Errorf("%w: %q leaves %q", ErrPathEscape, relSlash, baseDir)
	}
	return target, nil
}

// ensureNoSymlinkUnder verifies that baseDir itself and every existing component
// under baseDir up through target is not a symlink, preventing RemoveAll or
// traversal from redirecting outside the cache subtree.
func ensureNoSymlinkUnder(baseDir, target string) error {
	if info, err := os.Lstat(baseDir); err == nil {
		if info.Mode()&os.ModeSymlink != 0 {
			return fmt.Errorf("%w: base dir %q is a symlink", ErrPathEscape, baseDir)
		}
	} else if !errors.Is(err, os.ErrNotExist) {
		return err
	}

	rel, err := filepath.Rel(baseDir, target)
	if err != nil {
		return fmt.Errorf("%w: %v", ErrPathEscape, err)
	}
	if rel == "." || rel == ".." || strings.HasPrefix(rel, ".."+string(filepath.Separator)) {
		return fmt.Errorf("%w: %q escapes %q", ErrPathEscape, target, baseDir)
	}

	cur := baseDir
	for _, seg := range strings.Split(filepath.ToSlash(rel), "/") {
		if seg == "" || seg == "." {
			continue
		}
		cur = filepath.Join(cur, seg)
		info, lerr := os.Lstat(cur)
		if lerr != nil {
			if errors.Is(lerr, os.ErrNotExist) {
				return nil
			}
			return lerr
		}
		if info.Mode()&os.ModeSymlink != 0 {
			return fmt.Errorf("%w: symlink component %q inside cache root", ErrPathEscape, cur)
		}
	}
	return nil
}

func isOrphanTempName(name string) bool {
	return strings.HasPrefix(name, "tmp.") || strings.HasPrefix(name, "run.")
}

func parseTempOwnerPID(name string) (int, bool) {
	parts := strings.Split(name, ".")
	var pidStr, seqStr string
	switch {
	case len(parts) == 3 && (parts[0] == "tmp" || parts[0] == "run"):
		pidStr, seqStr = parts[1], parts[2]
	case len(parts) == 4 && parts[0] == "tmp" && parts[1] == "del":
		pidStr, seqStr = parts[2], parts[3]
	default:
		return 0, false
	}
	pid, err := strconv.Atoi(pidStr)
	if err != nil || pid <= 0 {
		return 0, false
	}
	if _, err := strconv.ParseUint(seqStr, 10, 64); err != nil {
		return 0, false
	}
	return pid, true
}

// pathMaxModTime returns the newest mtime under root (without following symlinks)
// so a directory being actively written to by a concurrent check is not judged stale.
func pathMaxModTime(root string) (time.Time, bool, error) {
	info, err := os.Lstat(root)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return time.Time{}, false, nil
		}
		return time.Time{}, false, err
	}
	newest := info.ModTime()
	if !info.IsDir() {
		return newest, true, nil
	}
	werr := filepath.WalkDir(root, func(_ string, d fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			if errors.Is(walkErr, os.ErrNotExist) {
				return nil
			}
			return walkErr
		}
		fi, infoErr := d.Info()
		if infoErr != nil {
			if errors.Is(infoErr, os.ErrNotExist) {
				return nil
			}
			return infoErr
		}
		if mt := fi.ModTime(); mt.After(newest) {
			newest = mt
		}
		return nil
	})
	if werr != nil {
		return time.Time{}, false, werr
	}
	return newest, true, nil
}

func firstSegment(relSlash string) string {
	if idx := strings.IndexByte(relSlash, '/'); idx >= 0 {
		return relSlash[:idx]
	}
	return relSlash
}

// ensureCacheRoot verifies dir exists as a directory, creating it with mode 0700
// if absent. Pre-existing user-supplied directories keep their existing mode.
func ensureCacheRoot(dir string) error {
	if info, err := os.Stat(dir); err == nil {
		if !info.IsDir() {
			return fmt.Errorf("%w: %q exists and is not a directory", ErrInvalidPath, dir)
		}
		return nil
	} else if !errors.Is(err, os.ErrNotExist) {
		return err
	}
	if err := os.MkdirAll(dir, 0o700); err != nil {
		return err
	}
	return os.Chmod(dir, 0o700)
}

func ensureDir0700(dir string) error {
	if info, err := os.Lstat(dir); err == nil {
		if info.Mode()&os.ModeSymlink != 0 {
			return fmt.Errorf("%w: %q is a symlink", ErrPathEscape, dir)
		}
		if !info.IsDir() {
			return fmt.Errorf("%w: %q exists and is not a directory", ErrInvalidPath, dir)
		}
		return os.Chmod(dir, 0o700)
	} else if !errors.Is(err, os.ErrNotExist) {
		return err
	}
	if err := os.MkdirAll(dir, 0o700); err != nil {
		return err
	}
	return os.Chmod(dir, 0o700)
}

func tightenFileMode0600(path string) error {
	info, err := os.Lstat(path)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return nil
		}
		return err
	}
	if info.Mode()&os.ModeSymlink != 0 {
		return fmt.Errorf("%w: %q is a symlink", ErrPathEscape, path)
	}
	if info.IsDir() {
		return fmt.Errorf("%w: %q is a directory", ErrInvalidPath, path)
	}
	if err := os.Chmod(path, 0o600); err != nil && !errors.Is(err, os.ErrNotExist) {
		return err
	}
	return nil
}

func syncPath(path string) error {
	f, err := os.Open(path)
	if err != nil {
		return err
	}
	syncErr := f.Sync()
	closeErr := f.Close()
	if syncErr != nil {
		return syncErr
	}
	return closeErr
}

// syncDir flushes directory metadata after an atomic link/rename. Some virtual
// filesystems (e.g. tmpfs or non-POSIX wrappers) return EINVAL/EBADF on dir fsync.
func syncDir(dir string) {
	f, err := os.Open(dir)
	if err != nil {
		return
	}
	_ = f.Sync()
	_ = f.Close()
}
