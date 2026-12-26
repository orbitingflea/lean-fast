// Package deps discovers Lean/Lake dependency import boundaries, fetches cached
// remote artifacts via `lake exe cache get`, optionally prunes non-proof
// external build intermediates, and measures or trims the mathlib `.ltar` cache.
package deps

import (
	"context"
	"errors"
	"fmt"
	"io/fs"
	"math"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/fsutil"
)

const bytesPerMiB int64 = 1024 * 1024

type inodeKey struct{ dev, ino uint64 }

func bytesToMiB(b int64) abstract.MiB { return abstract.MiB(fsutil.BytesToMiBRound(b)) }

func absClean(raw string) string {
	c := filepath.Clean(raw)
	if !filepath.IsAbs(c) {
		if abs, err := filepath.Abs(c); err == nil {
			return abs
		}
	}
	return c
}

// DefaultDepCacheDir returns `$MATHLIB_CACHE_DIR`, else `$XDG_CACHE_HOME/mathlib`,
// else `~/.cache/mathlib`.
func DefaultDepCacheDir() (abstract.DirPath, error) {
	p, err := resolveDepCacheDir("", os.LookupEnv, os.UserHomeDir)
	return abstract.DirPath(p), err
}

func resolveDepCacheDir(cfg abstract.DirPath, lookup func(string) (string, bool), homeFn func() (string, error)) (string, error) {
	if s := string(cfg); fsutil.ContainsNUL(s) {
		return "", errInvalid("dep cache path contains NUL byte")
	} else if v := strings.TrimSpace(s); v != "" {
		return absClean(v), nil
	}
	if lookup != nil {
		for _, k := range []string{"MATHLIB_CACHE_DIR", "XDG_CACHE_HOME", "HOME"} {
			raw, ok := lookup(k)
			v := strings.TrimSpace(raw)
			if !ok || v == "" {
				continue
			}
			if fsutil.ContainsNUL(v) {
				return "", errInvalid("%s contains NUL byte", k)
			}
			switch k {
			case "MATHLIB_CACHE_DIR":
				return absClean(v), nil
			case "XDG_CACHE_HOME":
				return filepath.Join(absClean(v), "mathlib"), nil
			default:
				return filepath.Join(absClean(v), ".cache", "mathlib"), nil
			}
		}
	}
	if homeFn != nil {
		if h, err := homeFn(); err == nil && strings.TrimSpace(h) != "" {
			if fsutil.ContainsNUL(h) {
				return "", errInvalid("home directory contains NUL byte")
			}
			return filepath.Join(absClean(strings.TrimSpace(h)), ".cache", "mathlib"), nil
		}
	}
	return "", errors.New("unable to determine default dependency cache directory")
}

// DepCacheDiskMiB reports the read-only, hardlink-deduplicated disk space used
// by archive files (`*.ltar`, `*.ltar.hash`, `*.ltar.*.part`) inside
// depCacheDir, rounded half-up to MiB. An empty depCacheDir is a no-op returning
// (0, nil) rather than consulting DefaultDepCacheDir, and an absent directory
// also returns (0, nil).
func DepCacheDiskMiB(depCacheDir abstract.DirPath) (abstract.MiB, error) {
	total, err := depCacheBytes(context.Background(), string(depCacheDir), nil)
	return bytesToMiB(total), err
}

// TrimDepCache removes oldest-mtime archive files (`*.ltar`, `*.ltar.hash`,
// `*.ltar.*.part`) under depCacheDir (path tie-break) until in-cache archive
// usage is at most targetMiB. Helper binaries (`leantar-*`), hidden files and
// dot-locks, symlinks, directories, and unrelated files are kept intact. On
// Unix, reclaimedMiB counts allocated blocks only when the final hardlink to an
// inode (`st_nlink`) is removed. An empty depCacheDir does not fall back to
// DefaultDepCacheDir; an empty path or targetMiB == 0 is a no-op (matching
// abstract.CleanRequest.TrimDepCacheToMiB), and negative values return ErrInvalidInput.
func TrimDepCache(ctx context.Context, depCacheDir abstract.DirPath, targetMiB abstract.MiB, dryRun bool) (reclaimedMiB abstract.MiB, filesRemoved int, err error) {
	if ctx == nil {
		ctx = context.Background()
	}
	if fsutil.ContainsNUL(string(depCacheDir)) {
		return 0, 0, errInvalid("dep cache path contains NUL byte")
	}
	if targetMiB < 0 {
		return 0, 0, errInvalid("trim target %d MiB must not be negative", targetMiB)
	}
	if ctx.Err() != nil || targetMiB == 0 || strings.TrimSpace(string(depCacheDir)) == "" {
		return 0, 0, ctx.Err()
	}
	maxBytes := int64(math.MaxInt64)
	if int64(targetMiB) <= math.MaxInt64/bytesPerMiB {
		maxBytes = int64(targetMiB) * bytesPerMiB
	}
	removed, reclaimed, err := trimDepCacheBytes(ctx, string(depCacheDir), maxBytes, dryRun)
	return bytesToMiB(reclaimed), removed, err
}

type cacheEntry struct {
	path, rel string
	modTime   time.Time
	inode     inodeKey
	nlink     uint64
	hasInode  bool
	alloc     int64
}

func trimDepCacheBytes(ctx context.Context, rawDir string, maxBytes int64, dryRun bool) (removed int, reclaimed int64, err error) {
	entries, total, err := scanDepCache(ctx, rawDir)
	if err != nil || maxBytes <= 0 || total <= maxBytes || len(entries) == 0 {
		return 0, 0, err
	}
	refs := make(map[inodeKey]int, len(entries))
	nlinks := make(map[inodeKey]uint64, len(entries))
	for _, e := range entries {
		if e.hasInode {
			refs[e.inode]++
			if e.nlink > nlinks[e.inode] {
				nlinks[e.inode] = e.nlink
			}
		}
	}
	unlinked := make(map[inodeKey]uint64, len(entries))
	sort.Slice(entries, func(i, j int) bool {
		return entries[i].modTime.Before(entries[j].modTime) ||
			(entries[i].modTime.Equal(entries[j].modTime) && entries[i].rel < entries[j].rel)
	})
	for rem := total; len(entries) > 0 && rem > maxBytes; entries = entries[1:] {
		if err = ctx.Err(); err != nil {
			return removed, reclaimed, err
		}
		e, gone := entries[0], false
		if !dryRun {
			if rErr := os.Remove(e.path); errors.Is(rErr, os.ErrNotExist) {
				gone = true
			} else if rErr != nil {
				return removed, reclaimed, fmt.Errorf("remove dep cache file %s: %w", e.path, rErr)
			}
		}
		dropRem := e.alloc
		if e.hasInode {
			if refs[e.inode]--; refs[e.inode] > 0 {
				dropRem = 0
			}
		}
		if rem < dropRem {
			rem = 0
		} else {
			rem -= dropRem
		}
		if !gone {
			removed++
			if !e.hasInode {
				reclaimed = satAdd(reclaimed, e.alloc)
			} else {
				unlinked[e.inode]++
				if n := nlinks[e.inode]; n > 0 && unlinked[e.inode] == n {
					reclaimed = satAdd(reclaimed, e.alloc)
				}
			}
		}
	}
	return removed, reclaimed, nil
}

func scanDepCache(ctx context.Context, rawDir string) ([]cacheEntry, int64, error) {
	var entries []cacheEntry
	total, err := depCacheBytes(ctx, rawDir, &entries)
	return entries, total, err
}

// depCacheBytes counts each inode once. Trimming also needs every archive path, including hardlinks.
func depCacheBytes(ctx context.Context, rawDir string, entries *[]cacheEntry) (int64, error) {
	if err := ctx.Err(); err != nil {
		return 0, err
	}
	canon, ok, err := checkDir(rawDir, "dep cache", dirAllowMissing)
	if err != nil || !ok {
		return 0, err
	}
	var total int64
	seen := map[inodeKey]struct{}{}
	err = walkRealDirs(ctx, canon, func(d string) bool { return filepath.Base(d)[0] != '.' }, func(p string, info fs.FileInfo) error {
		if !isDepCacheArchive(filepath.Base(p)) {
			return nil
		}
		m := fsutil.StatInode(info)
		k := inodeKey{m.Dev, m.Ino}
		if entries != nil {
			rel, rErr := filepath.Rel(canon, p)
			if rErr != nil {
				return rErr
			}
			*entries = append(*entries, cacheEntry{p, filepath.ToSlash(rel), info.ModTime(), k, m.Nlink, m.Valid, m.AllocBytes})
		}
		if m.Valid {
			if _, dup := seen[k]; dup {
				return nil
			}
			seen[k] = struct{}{}
		}
		total = satAdd(total, m.AllocBytes)
		return nil
	})
	return total, err
}

func satAdd(a, b int64) int64 {
	if b > math.MaxInt64-a {
		return math.MaxInt64
	}
	return a + b
}

func isDepCacheArchive(name string) bool {
	if name == "" || name[0] == '.' {
		return false
	}
	low := strings.ToLower(name)
	if low == "leantar" || strings.HasPrefix(low, "leantar-") || strings.HasPrefix(low, "leantar.") {
		return false
	}
	return (strings.HasSuffix(low, ".ltar") && len(low) > len(".ltar")) ||
		(strings.HasSuffix(low, ".ltar.hash") && len(low) > len(".ltar.hash")) ||
		(strings.HasSuffix(low, ".part") && strings.Index(low, ".ltar.") > 0)
}
