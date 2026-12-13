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
	"runtime"
	"sort"
	"strings"
	"sync"
	"sync/atomic"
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
	return DepCacheDiskMiBContext(context.Background(), depCacheDir)
}

// DepCacheDiskMiBContext is like DepCacheDiskMiB but honors ctx cancellation
// and uses parallel exact statting for small caches and bounded stratified
// sampling for very large caches (> 4096 archive files).
func DepCacheDiskMiBContext(ctx context.Context, depCacheDir abstract.DirPath) (abstract.MiB, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	total, err := scanDepCacheBytes(ctx, string(depCacheDir))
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

const (
	depCacheExactFileLimit     = 4096
	depCacheArchiveSampleCount = 2048
	depCacheHashSampleCount    = 256
)

// scanDepCacheBytes computes allocated bytes for dep cache archives without
// sorting directory entries or allocating per-file metadata structs. Caches up
// to depCacheExactFileLimit files are stat'd in parallel with exact hardlink
// deduplication; larger caches use stratified sampling across archive vs hash
// buckets so status stays sub-100ms even on 100k+ file caches.
type depCachePathRef struct {
	dir  string
	name string
}

func (r depCachePathRef) fullPath() string {
	return filepath.Join(r.dir, r.name)
}

func scanDepCacheBytes(ctx context.Context, rawDir string) (int64, error) {
	if err := ctx.Err(); err != nil {
		return 0, err
	}
	canon, ok, err := checkDir(rawDir, "dep cache", dirAllowMissing)
	if err != nil || !ok {
		return 0, err
	}
	archivePaths, hashPaths, err := collectDepCacheArchivePaths(ctx, canon)
	if err != nil {
		return 0, err
	}
	totalCount := len(archivePaths) + len(hashPaths)
	if totalCount == 0 {
		return 0, nil
	}
	if totalCount <= depCacheExactFileLimit {
		all := make([]depCachePathRef, 0, totalCount)
		all = append(all, archivePaths...)
		all = append(all, hashPaths...)
		return statPathsExactAlloc(ctx, all)
	}
	archBytes, err := statBucketSampledAlloc(ctx, archivePaths, depCacheArchiveSampleCount)
	if err != nil {
		return 0, err
	}
	hashBytes, err := statBucketSampledAlloc(ctx, hashPaths, depCacheHashSampleCount)
	if err != nil {
		return 0, err
	}
	return satAdd(archBytes, hashBytes), nil
}

func classifyDepCacheArchive(name string) (ok, isHash bool) {
	if name == "" || name[0] == '.' {
		return false, false
	}
	// Fast path for lowercase names (avoids allocating strings.ToLower on every dirent).
	if strings.HasSuffix(name, ".ltar") {
		if len(name) <= len(".ltar") || isLeantarHelper(name) {
			return false, false
		}
		return true, false
	}
	if strings.HasSuffix(name, ".ltar.hash") {
		if len(name) <= len(".ltar.hash") || isLeantarHelper(name) {
			return false, false
		}
		return true, true
	}
	if strings.HasSuffix(name, ".part") {
		if strings.Index(name, ".ltar.") > 0 && !isLeantarHelper(name) {
			return true, false
		}
		return false, false
	}
	// Fallback for mixed/uppercase extensions.
	if !hasUpperASCII(name) {
		return false, false
	}
	low := strings.ToLower(name)
	if !isDepCacheArchive(low) {
		return false, false
	}
	return true, strings.HasSuffix(low, ".ltar.hash")
}

func isLeantarHelper(name string) bool {
	if len(name) < len("leantar") {
		return false
	}
	if !strings.EqualFold(name[:len("leantar")], "leantar") {
		return false
	}
	return len(name) == len("leantar") || name[len("leantar")] == '-' || name[len("leantar")] == '.'
}

func hasUpperASCII(s string) bool {
	for i := 0; i < len(s); i++ {
		if s[i] >= 'A' && s[i] <= 'Z' {
			return true
		}
	}
	return false
}

func collectDepCacheArchivePaths(ctx context.Context, canon string) (archivePaths, hashPaths []depCachePathRef, err error) {
	queue := []string{canon}
	for len(queue) > 0 {
		if err := ctx.Err(); err != nil {
			return nil, nil, err
		}
		dir := queue[len(queue)-1]
		queue = queue[:len(queue)-1]

		f, oErr := os.Open(dir)
		if oErr != nil {
			if errors.Is(oErr, os.ErrNotExist) && dir != canon {
				continue
			}
			return nil, nil, oErr
		}
		entries, rErr := f.ReadDir(-1)
		cErr := f.Close()
		if rErr != nil {
			if errors.Is(rErr, os.ErrNotExist) && dir != canon {
				continue
			}
			return nil, nil, rErr
		}
		if cErr != nil {
			return nil, nil, cErr
		}

		for _, d := range entries {
			name := d.Name()
			if name == "" || name[0] == '.' {
				continue
			}
			typ := d.Type()
			if typ&os.ModeSymlink != 0 {
				continue
			}
			if typ.IsDir() {
				queue = append(queue, filepath.Join(dir, name))
				continue
			}
			if !typ.IsRegular() {
				continue
			}
			isArch, isHash := classifyDepCacheArchive(name)
			if !isArch {
				continue
			}
			ref := depCachePathRef{dir: dir, name: name}
			if isHash {
				hashPaths = append(hashPaths, ref)
			} else {
				archivePaths = append(archivePaths, ref)
			}
		}
	}
	return archivePaths, hashPaths, nil
}

func statPathsExactAlloc(ctx context.Context, paths []depCachePathRef) (int64, error) {
	type multiLinkEntry struct {
		key   inodeKey
		alloc int64
	}
	workers := runtime.GOMAXPROCS(0)
	if workers > 16 {
		workers = 16
	}
	if workers > len(paths) {
		workers = len(paths)
	}
	if workers < 1 {
		workers = 1
	}

	var (
		nextIdx     atomic.Int64
		mu          sync.Mutex
		firstErr    error
		uniqueTotal int64
		multiLinks  []multiLinkEntry
	)
	var wg sync.WaitGroup
	wg.Add(workers)
	for range workers {
		go func() {
			defer wg.Done()
			var localUnique int64
			var localMulti []multiLinkEntry
			for {
				if ctx.Err() != nil {
					return
				}
				i := int(nextIdx.Add(1) - 1)
				if i >= len(paths) {
					break
				}
				info, lErr := os.Lstat(paths[i].fullPath())
				if errors.Is(lErr, os.ErrNotExist) {
					continue
				}
				if lErr != nil {
					mu.Lock()
					if firstErr == nil {
						firstErr = lErr
					}
					mu.Unlock()
					return
				}
				if info.Mode()&os.ModeSymlink != 0 || !info.Mode().IsRegular() {
					continue
				}
				m := fsutil.StatInode(info)
				if m.Valid && m.Nlink > 1 {
					localMulti = append(localMulti, multiLinkEntry{
						key:   inodeKey{dev: m.Dev, ino: m.Ino},
						alloc: m.AllocBytes,
					})
				} else {
					localUnique = satAdd(localUnique, m.AllocBytes)
				}
			}
			mu.Lock()
			uniqueTotal = satAdd(uniqueTotal, localUnique)
			if len(localMulti) > 0 {
				multiLinks = append(multiLinks, localMulti...)
			}
			mu.Unlock()
		}()
	}
	wg.Wait()
	if firstErr != nil {
		return 0, firstErr
	}
	if err := ctx.Err(); err != nil {
		return 0, err
	}
	total := uniqueTotal
	if len(multiLinks) > 0 {
		seen := make(map[inodeKey]struct{}, len(multiLinks))
		for _, e := range multiLinks {
			if _, dup := seen[e.key]; dup {
				continue
			}
			seen[e.key] = struct{}{}
			total = satAdd(total, e.alloc)
		}
	}
	return total, nil
}

func statBucketSampledAlloc(ctx context.Context, paths []depCachePathRef, sampleBudget int) (int64, error) {
	n := len(paths)
	if n == 0 {
		return 0, nil
	}
	if n <= sampleBudget || sampleBudget <= 0 {
		return statPathsExactAlloc(ctx, paths)
	}
	sample := make([]depCachePathRef, sampleBudget)
	for i := range sampleBudget {
		sample[i] = paths[(i*n)/sampleBudget]
	}
	sampledBytes, err := statPathsExactAlloc(ctx, sample)
	if err != nil {
		return 0, err
	}
	est := math.Round(float64(sampledBytes) * (float64(n) / float64(sampleBudget)))
	if est >= float64(math.MaxInt64) {
		return math.MaxInt64, nil
	}
	if est <= 0 {
		return 0, nil
	}
	return int64(est), nil
}

func scanDepCache(ctx context.Context, rawDir string) ([]cacheEntry, int64, error) {
	if err := ctx.Err(); err != nil {
		return nil, 0, err
	}
	canon, ok, err := checkDir(rawDir, "dep cache", dirAllowMissing)
	if err != nil || !ok {
		return nil, 0, err
	}
	var entries []cacheEntry
	var total int64
	seen := map[inodeKey]struct{}{}
	err = walkRealDirs(ctx, canon, func(d string) bool { return filepath.Base(d)[0] != '.' }, func(p string, info fs.FileInfo) error {
		if !isDepCacheArchive(filepath.Base(p)) {
			return nil
		}
		rel, rErr := filepath.Rel(canon, p)
		if rErr != nil {
			return rErr
		}
		m := fsutil.StatInode(info)
		k := inodeKey{m.Dev, m.Ino}
		entries = append(entries, cacheEntry{p, filepath.ToSlash(rel), info.ModTime(), k, m.Nlink, m.Valid, m.AllocBytes})
		if m.Valid {
			if _, dup := seen[k]; dup {
				return nil
			}
			seen[k] = struct{}{}
		}
		total = satAdd(total, m.AllocBytes)
		return nil
	})
	return entries, total, err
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
