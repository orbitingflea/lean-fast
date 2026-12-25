package fsutil

import (
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"runtime"
	"sort"
	"sync"
	"sync/atomic"
	"time"
)

// Hash256 is a fixed 32-byte SHA-256 digest used across CAS, toolchain, and external asset keys.
type Hash256 [32]byte

// Hex returns the lowercase 64-character hex encoding of the digest.
func (h Hash256) Hex() string { return hex.EncodeToString(h[:]) }

// IsZero reports whether the digest is all zero bytes.
func (h Hash256) IsZero() bool { return h == (Hash256{}) }

// WriteUint64 appends a big-endian uint64 to w.
func WriteUint64(w io.Writer, v uint64) {
	var buf [8]byte
	binary.BigEndian.PutUint64(buf[:], v)
	_, _ = w.Write(buf[:])
}

// WriteFramed writes a length-prefixed byte slice to w to prevent domain collisions.
func WriteFramed(w io.Writer, b []byte) {
	WriteUint64(w, uint64(len(b)))
	_, _ = w.Write(b)
}

// WriteStatStamp appends size and nanosecond mtime metadata to w.
func WriteStatStamp(w io.Writer, st fs.FileInfo) {
	var buf [16]byte
	binary.BigEndian.PutUint64(buf[0:8], uint64(st.Size()))
	binary.BigEndian.PutUint64(buf[8:16], uint64(st.ModTime().UnixNano()))
	_, _ = w.Write(buf[:])
}

// StrictFileStamp identifies an immutable snapshot of a regular file via
// (dev, ino, size, mtime, ctime) so same-size/same-mtime overwrites invalidate
// cached metadata via kernel ctime updates.
type StrictFileStamp struct {
	dev       uint64
	ino       uint64
	size      int64
	mtimeSec  int64
	mtimeNsec int64
	ctimeSec  int64
	ctimeNsec int64
}

// StrictStampFromStat extracts a StrictFileStamp from info when the host OS
// exposes inode and nanosecond ctime metadata (Linux/Darwin) for a regular file.
func StrictStampFromStat(info fs.FileInfo) (StrictFileStamp, bool) {
	k, ok := strictKeyFromStat(info)
	if !ok {
		return StrictFileStamp{}, false
	}
	return StrictFileStamp(k), true
}

// NewStrictFileStamp builds a StrictFileStamp from explicit stat tuple fields.
func NewStrictFileStamp(dev, ino uint64, size, mtimeSec, mtimeNsec, ctimeSec, ctimeNsec int64) StrictFileStamp {
	return StrictFileStamp{
		dev:       dev,
		ino:       ino,
		size:      size,
		mtimeSec:  mtimeSec,
		mtimeNsec: mtimeNsec,
		ctimeSec:  ctimeSec,
		ctimeNsec: ctimeNsec,
	}
}

// Dev returns the device identifier from stat.
func (s StrictFileStamp) Dev() uint64 { return s.dev }

// Ino returns the inode number from stat.
func (s StrictFileStamp) Ino() uint64 { return s.ino }

// Size returns the file size in bytes from stat.
func (s StrictFileStamp) Size() int64 { return s.size }

// MtimeSec returns the whole seconds component of modification time.
func (s StrictFileStamp) MtimeSec() int64 { return s.mtimeSec }

// MtimeNsec returns the sub-second nanoseconds component of modification time.
func (s StrictFileStamp) MtimeNsec() int64 { return s.mtimeNsec }

// CtimeSec returns the whole seconds component of status-change time.
func (s StrictFileStamp) CtimeSec() int64 { return s.ctimeSec }

// CtimeNsec returns the sub-second nanoseconds component of status-change time.
func (s StrictFileStamp) CtimeNsec() int64 { return s.ctimeNsec }

// FileDigestCache provides optional persistent memoization for file SHA-256
// content digests keyed by (clean path, StrictFileStamp). Implementations must
// be safe for concurrent calls from parallel hashing workers.
type FileDigestCache interface {
	// PrefetchDir preloads cached entries strictly under dir in a single batch.
	PrefetchDir(dir string)
	// PrefetchPaths preloads cached entries for the provided file paths in a batch.
	PrefetchPaths(paths []string)
	// LookupDigest returns a cached SHA-256 digest when the persisted entry matches stamp.
	LookupDigest(path string, stamp StrictFileStamp) (Hash256, bool)
	// StoreDigest records sum for path under stamp after pre/post stat verification.
	StoreDigest(path string, stamp StrictFileStamp, sum Hash256)
}

// HashOptions configures optional persistent digest caching and cache bypass.
type HashOptions struct {
	Cache   FileDigestCache
	NoCache bool
}

type strictContentKey struct {
	dev       uint64
	ino       uint64
	size      int64
	mtimeSec  int64
	mtimeNsec int64
	ctimeSec  int64
	ctimeNsec int64
}

// Cap the in-memory digest cache above one toolchain (~15.5k files) plus
// dependency packages (~119k files with Mathlib) so checks stay warm without
// thrashing, while keeping worst-case map memory under ~50 MiB (vs ~380 MiB at 2.5M).
const (
	maxStrictContentCacheEntries = 262_144
	coarseCtimeMargin            = 25 * time.Millisecond
)

func isCtimeSafeToCache(k strictContentKey, now time.Time) bool {
	return now.Sub(time.Unix(k.ctimeSec, k.ctimeNsec)) >= coarseCtimeMargin
}

var (
	strictContentMu    sync.Mutex
	strictContentCache = make(map[strictContentKey]Hash256, 1024)
)

func putStrictContentCache(k strictContentKey, sum Hash256) {
	putStrictContentCacheWithCap(k, sum, maxStrictContentCacheEntries)
}

func putStrictContentCacheWithCap(k strictContentKey, sum Hash256, maxEntries int) {
	if maxEntries <= 0 {
		return
	}
	strictContentMu.Lock()
	if _, exists := strictContentCache[k]; !exists {
		if len(strictContentCache) >= maxEntries {
			// Copy retained entries into a fresh map instead of deleting in place
			// so Go SwissMap sub-tables do not retain inflated heap capacity.
			evict := maxEntries / 4
			if evict < 1 {
				evict = 1
			}
			keep := maxEntries - evict
			next := make(map[strictContentKey]Hash256, keep+1)
			if keep > 0 {
				for oldKey, oldSum := range strictContentCache {
					next[oldKey] = oldSum
					if len(next) >= keep {
						break
					}
				}
			}
			strictContentCache = next
		}
		strictContentCache[k] = sum
	}
	strictContentMu.Unlock()
}

func sha256FileWithBuf(path string, buf []byte) (Hash256, error) {
	sum, _, _, err := sha256FileWithBufAndStat(path, buf)
	return sum, err
}

func sha256FileWithBufAndStat(path string, buf []byte) (Hash256, strictContentKey, bool, error) {
	var zero Hash256
	f, err := os.Open(path)
	if err != nil {
		return zero, strictContentKey{}, false, err
	}
	defer func() { _ = f.Close() }()
	h := sha256.New()
	if _, err := io.CopyBuffer(h, f, buf); err != nil {
		return zero, strictContentKey{}, false, err
	}
	copy(zero[:], h.Sum(nil))
	fdInfo, fdErr := f.Stat()
	if fdErr != nil {
		return zero, strictContentKey{}, false, nil
	}
	fdKey, ok := strictKeyFromStat(fdInfo)
	return zero, fdKey, ok, nil
}

// hashAndCacheFile hashes path from disk and memoizes sum in both the in-memory
// cache and opts.Cache only if the opened descriptor stat and post-read os.Stat
// both match the pre-read stamp k (TOCTOU-safe against concurrent modifications).
func hashAndCacheFile(path string, info fs.FileInfo, buf []byte, opts HashOptions) (Hash256, error) {
	if buf == nil {
		buf = make([]byte, 128*1024)
	}
	if opts.NoCache {
		return sha256FileWithBuf(path, buf)
	}
	k, ok := strictKeyFromStat(info)
	if !ok {
		return sha256FileWithBuf(path, buf)
	}
	sum, fdKey, fdOK, err := sha256FileWithBufAndStat(path, buf)
	if err != nil {
		return sum, err
	}
	if fdOK && fdKey == k {
		if postInfo, sErr := os.Stat(path); sErr == nil {
			if postKey, postOK := strictKeyFromStat(postInfo); postOK && postKey == k && isCtimeSafeToCache(postKey, time.Now()) {
				putStrictContentCache(k, sum)
				if opts.Cache != nil {
					opts.Cache.StoreDigest(filepath.Clean(path), StrictFileStamp(k), sum)
				}
			}
		}
	}
	return sum, nil
}

// StrictHashFile computes the SHA-256 digest of path directly from file contents.
func StrictHashFile(path string) (Hash256, error) {
	return sha256FileWithBuf(path, make([]byte, 128*1024))
}

// StrictHashFileWithOptions hashes path by content, reusing the in-memory and
// optional persistent FileDigestCache when opts.NoCache is false and info yields
// a full StrictFileStamp. When opts.NoCache is true, disk bytes are always read
// fresh and neither cache is queried or populated.
func StrictHashFileWithOptions(path string, info fs.FileInfo, opts HashOptions) (Hash256, error) {
	return strictHashFileWithBuf(path, info, nil, opts)
}

func strictHashFileWithBuf(path string, info fs.FileInfo, buf []byte, opts HashOptions) (Hash256, error) {
	if opts.NoCache {
		if buf == nil {
			buf = make([]byte, 128*1024)
		}
		return sha256FileWithBuf(path, buf)
	}
	if k, ok := strictKeyFromStat(info); ok {
		strictContentMu.Lock()
		sum, hit := strictContentCache[k]
		strictContentMu.Unlock()
		if hit {
			return sum, nil
		}
		if opts.Cache != nil {
			if cached, cHit := opts.Cache.LookupDigest(filepath.Clean(path), StrictFileStamp(k)); cHit {
				putStrictContentCache(k, cached)
				return cached, nil
			}
		}
		return hashAndCacheFile(path, info, buf, opts)
	}
	if buf == nil {
		buf = make([]byte, 128*1024)
	}
	return sha256FileWithBuf(path, buf)
}

// WriteStatStampOrContentWithOptions writes either a SHA-256 content hash (when strict is true,
// using opts for persistent digest caching or cache bypass) or a stat stamp to w. Under strict
// mode, read errors fail loudly rather than falling back to stat metadata.
func WriteStatStampOrContentWithOptions(w io.Writer, path string, info fs.FileInfo, strict bool, opts HashOptions) error {
	if !strict {
		WriteStatStamp(w, info)
		return nil
	}
	sum, err := StrictHashFileWithOptions(path, info, opts)
	if err != nil {
		return fmt.Errorf("strict hash %s: %w", path, err)
	}
	WriteFramed(w, []byte("LF_FILE_SHA256"))
	WriteFramed(w, sum[:])
	return nil
}

// TreeFileEntry describes a regular file discovered while walking a directory tree.
type TreeFileEntry struct {
	Rel  string
	Path string
	Info fs.FileInfo
}

// CollectDirTree collects sorted regular files under root. Directory traversal or stat errors are
// returned rather than silently skipped so fail-closed hashes never omit unreadable entries.
// Optional skip may return fs.SkipDir for directories or true for individual entries.
func CollectDirTree(root string, skip func(rel string, d fs.DirEntry) (bool, error)) ([]TreeFileEntry, error) {
	type pendingEntry struct {
		rel  string
		path string
	}
	var cands []pendingEntry
	err := filepath.WalkDir(root, func(path string, d fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		if d == nil {
			return fmt.Errorf("nil DirEntry walking %s", path)
		}
		rel, err := filepath.Rel(root, path)
		if err != nil {
			return err
		}
		relSlash := filepath.ToSlash(rel)
		if skip != nil {
			s, sErr := skip(relSlash, d)
			if sErr != nil {
				return sErr
			}
			if s {
				return nil
			}
		}
		if d.IsDir() {
			return nil
		}
		cands = append(cands, pendingEntry{rel: relSlash, path: path})
		return nil
	})
	if err != nil {
		return nil, err
	}
	if len(cands) == 0 {
		return nil, nil
	}
	infos := make([]fs.FileInfo, len(cands))
	if len(cands) < 64 {
		for i, c := range cands {
			info, sErr := os.Stat(c.path)
			if sErr != nil {
				return nil, fmt.Errorf("stat %s: %w", c.path, sErr)
			}
			infos[i] = info
		}
	} else {
		workers := runtime.NumCPU()
		if workers > 8 {
			workers = 8
		}
		if workers < 1 {
			workers = 1
		}
		statErrs := make([]error, workers)
		var next atomic.Int64
		var wg sync.WaitGroup
		wg.Add(workers)
		for w := 0; w < workers; w++ {
			go func(w int) {
				defer wg.Done()
				for {
					start := int(next.Add(64) - 64)
					if start >= len(cands) {
						return
					}
					end := start + 64
					if end > len(cands) {
						end = len(cands)
					}
					for i := start; i < end; i++ {
						info, sErr := os.Stat(cands[i].path)
						if sErr != nil {
							statErrs[w] = fmt.Errorf("stat %s: %w", cands[i].path, sErr)
							return
						}
						infos[i] = info
					}
				}
			}(w)
		}
		wg.Wait()
		for _, sErr := range statErrs {
			if sErr != nil {
				return nil, sErr
			}
		}
	}
	entries := make([]TreeFileEntry, 0, len(cands))
	for i, c := range cands {
		if infos[i].IsDir() {
			continue
		}
		entries = append(entries, TreeFileEntry{
			Rel:  c.rel,
			Path: c.path,
			Info: infos[i],
		})
	}
	sort.Slice(entries, func(i, j int) bool { return entries[i].Rel < entries[j].Rel })
	return entries, nil
}

// WriteTreeFileHashesWithOptions deterministically hashes entries into w, computing strict
// SHA-256 content hashes in parallel when strict is true (using opts for persistent digest
// caching or cache bypass) and failing on any read error.
func WriteTreeFileHashesWithOptions(w io.Writer, entries []TreeFileEntry, strict bool, opts HashOptions) error {
	sorted := entries
	if !sort.SliceIsSorted(sorted, func(i, j int) bool { return sorted[i].Rel < sorted[j].Rel }) {
		sorted = append([]TreeFileEntry(nil), entries...)
		sort.Slice(sorted, func(i, j int) bool { return sorted[i].Rel < sorted[j].Rel })
	}
	WriteUint64(w, uint64(len(sorted)))
	if !strict {
		for _, e := range sorted {
			WriteFramed(w, []byte(e.Rel))
			WriteStatStamp(w, e.Info)
		}
		return nil
	}

	WriteFramed(w, []byte("LF_STRICT_TREE_V1"))
	results := make([]Hash256, len(sorted))
	uncached := make([]int, 0, len(sorted))
	if opts.NoCache {
		for i := range sorted {
			uncached = append(uncached, i)
		}
	} else {
		type memoEntry struct {
			key strictContentKey
			sum Hash256
		}
		keys := make([]strictContentKey, len(sorted))
		hasKey := make([]bool, len(sorted))
		inMemHit := make([]bool, len(sorted))
		strictContentMu.Lock()
		for i, e := range sorted {
			if k, ok := strictKeyFromStat(e.Info); ok {
				keys[i] = k
				hasKey[i] = true
				if sum, hit := strictContentCache[k]; hit {
					results[i] = sum
					inMemHit[i] = true
				}
			}
		}
		strictContentMu.Unlock()

		var promote []memoEntry
		for i, e := range sorted {
			if inMemHit[i] {
				continue
			}
			if hasKey[i] && opts.Cache != nil {
				if cached, cHit := opts.Cache.LookupDigest(filepath.Clean(e.Path), StrictFileStamp(keys[i])); cHit {
					results[i] = cached
					promote = append(promote, memoEntry{key: keys[i], sum: cached})
					continue
				}
			}
			uncached = append(uncached, i)
		}
		for _, p := range promote {
			putStrictContentCache(p.key, p.sum)
		}
	}

	if len(uncached) > 0 {
		workers := runtime.NumCPU()
		if workers > 16 {
			workers = 16
		}
		if workers < 1 || len(uncached) < 32 {
			workers = 1
		}
		if workers > len(uncached) {
			workers = len(uncached)
		}
		errs := make([]error, len(uncached))
		var next atomic.Int64
		var wg sync.WaitGroup
		wg.Add(workers)
		for worker := 0; worker < workers; worker++ {
			go func() {
				defer wg.Done()
				buf := make([]byte, 128*1024)
				for {
					pos := int(next.Add(1) - 1)
					if pos >= len(uncached) {
						return
					}
					idx := uncached[pos]
					e := sorted[idx]
					sum, err := hashAndCacheFile(e.Path, e.Info, buf, opts)
					if err != nil {
						errs[pos] = fmt.Errorf("strict hash %s: %w", e.Path, err)
						continue
					}
					results[idx] = sum
				}
			}()
		}
		wg.Wait()
		for _, err := range errs {
			if err != nil {
				return err
			}
		}
	}

	for i, e := range sorted {
		WriteFramed(w, []byte(e.Rel))
		WriteFramed(w, []byte{1})
		WriteFramed(w, results[i][:])
	}
	return nil
}
