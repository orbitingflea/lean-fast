package fsutil

import (
	"bytes"
	"encoding/json"
	"io/fs"
	"os"
	"path/filepath"
	"runtime"
	"strings"
)

func defaultCacheDir() (string, error) {
	if v := strings.TrimSpace(os.Getenv("LEAN_FAST_CACHE_DIR")); v != "" {
		return filepath.Abs(v)
	}
	if xdg := strings.TrimSpace(os.Getenv("XDG_CACHE_HOME")); xdg != "" {
		return filepath.Join(filepath.Clean(xdg), "lean-fast", "v1"), nil
	}
	home, err := os.UserHomeDir()
	if err != nil {
		return "", err
	}
	return filepath.Join(home, ".cache", "lean-fast", "v1"), nil
}

// ResolveCacheDir resolves cacheRoot if provided or falls back to the default cache directory
// (`LEAN_FAST_CACHE_DIR`, `XDG_CACHE_HOME`, or `~/.cache/lean-fast/v1`).
func ResolveCacheDir(cacheRoot string) (string, error) {
	if strings.TrimSpace(cacheRoot) == "" {
		return defaultCacheDir()
	}
	return filepath.Abs(cacheRoot)
}

func writeFileAtomic(dst string, data []byte, perm fs.FileMode) error {
	dir := filepath.Dir(dst)
	if err := os.MkdirAll(dir, 0o700); err != nil {
		return err
	}
	tmp, err := os.CreateTemp(dir, "."+filepath.Base(dst)+".tmp.*")
	if err != nil {
		return err
	}
	tmpName := tmp.Name()
	cleanup := func() {
		_ = tmp.Close()
		_ = os.Remove(tmpName)
	}
	if _, err := tmp.Write(data); err != nil {
		cleanup()
		return err
	}
	if err := tmp.Chmod(perm); err != nil {
		cleanup()
		return err
	}
	if err := tmp.Close(); err != nil {
		_ = os.Remove(tmpName)
		return err
	}
	if err := os.Rename(tmpName, dst); err != nil {
		_ = os.Remove(tmpName)
		return err
	}
	return nil
}

// WriteJSONAtomic marshals v with indentation and atomically writes it to dst.
func WriteJSONAtomic(dst string, v any) error {
	data, err := json.MarshalIndent(v, "", "  ")
	if err != nil {
		return err
	}
	data = append(data, '\n')
	return writeFileAtomic(dst, data, 0o600)
}

// IsExecutableFile reports whether p exists, is a non-empty regular file, and has executable mode.
func IsExecutableFile(p string) bool {
	st, err := os.Stat(p)
	if err != nil || st.IsDir() || st.Size() == 0 {
		return false
	}
	if runtime.GOOS != "windows" && st.Mode()&0o111 == 0 {
		return false
	}
	return true
}

// FirstNonEmptyLine returns the first trimmed line in b that is non-empty and not a `#` comment.
func FirstNonEmptyLine(b []byte) string {
	b = bytes.TrimPrefix(b, []byte{0xEF, 0xBB, 0xBF})
	for _, line := range strings.Split(string(b), "\n") {
		s := strings.TrimSpace(line)
		if s != "" && !strings.HasPrefix(s, "#") {
			return s
		}
	}
	return ""
}
