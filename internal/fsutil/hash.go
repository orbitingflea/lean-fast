package fsutil

import (
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"fmt"
	"hash"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
)

// Hash256 is a fixed 32-byte SHA-256 digest used across CAS, toolchain, and external asset keys.
type Hash256 [32]byte

// Hex returns the lowercase 64-character hex encoding of the digest.
func (h Hash256) Hex() string { return hex.EncodeToString(h[:]) }

// IsZero reports whether the digest is all zero bytes.
func (h Hash256) IsZero() bool { return h == (Hash256{}) }

var frameScratchPool = sync.Pool{New: func() any { return new([512]byte) }}

// WriteUint64 appends a big-endian uint64 to w.
func WriteUint64(w io.Writer, v uint64) {
	bp := frameScratchPool.Get().(*[512]byte)
	binary.BigEndian.PutUint64(bp[:8], v)
	_, _ = w.Write(bp[:8])
	frameScratchPool.Put(bp)
}

// WriteFramed writes a length-prefixed byte slice to w to prevent domain collisions.
func WriteFramed(w io.Writer, b []byte) {
	bp := frameScratchPool.Get().(*[512]byte)
	binary.BigEndian.PutUint64(bp[:8], uint64(len(b)))
	n := copy(bp[8:], b)
	_, _ = w.Write(bp[:8+n])
	for b = b[n:]; len(b) > 0; b = b[n:] {
		n = copy(bp[:], b)
		_, _ = w.Write(bp[:n])
	}
	frameScratchPool.Put(bp)
}

// WriteStatStamp appends size and nanosecond mtime metadata to w.
func WriteStatStamp(w io.Writer, st fs.FileInfo) {
	bp := frameScratchPool.Get().(*[512]byte)
	binary.BigEndian.PutUint64(bp[0:8], uint64(st.Size()))
	binary.BigEndian.PutUint64(bp[8:16], uint64(st.ModTime().UnixNano()))
	_, _ = w.Write(bp[:16])
	frameScratchPool.Put(bp)
}

// FramedSHA256 buffers framed SHA-256 writes into a pooled scratch buffer so hot
// digest paths avoid per-field heap allocations and tiny interface Write calls.
type FramedSHA256 struct {
	h   hash.Hash
	buf [4096]byte
	n   int
}

var framedSHA256Pool = sync.Pool{New: func() any { return &FramedSHA256{h: sha256.New()} }}

// AcquireFramedSHA256 returns a reset FramedSHA256 from the pool; pair with Release.
func AcquireFramedSHA256() *FramedSHA256 {
	fw := framedSHA256Pool.Get().(*FramedSHA256)
	fw.h.Reset()
	fw.n = 0
	return fw
}

// Release returns fw to the pool for reuse.
func (fw *FramedSHA256) Release() { fw.n = 0; framedSHA256Pool.Put(fw) }

func (fw *FramedSHA256) ensure(need int) {
	if len(fw.buf)-fw.n < need {
		_, _ = fw.h.Write(fw.buf[:fw.n])
		fw.n = 0
	}
}

func (fw *FramedSHA256) WriteRawByte(b byte) { fw.ensure(1); fw.buf[fw.n] = b; fw.n++ }

func (fw *FramedSHA256) WriteFramed(b []byte) {
	fw.ensure(8)
	binary.BigEndian.PutUint64(fw.buf[fw.n:], uint64(len(b)))
	fw.n += 8
	for len(b) > 0 {
		fw.ensure(1)
		n := copy(fw.buf[fw.n:], b)
		fw.n += n
		b = b[n:]
	}
}

func (fw *FramedSHA256) WriteFramedString(s string) {
	if need := 8 + len(s); need <= len(fw.buf)-fw.n {
		binary.BigEndian.PutUint64(fw.buf[fw.n:], uint64(len(s)))
		copy(fw.buf[fw.n+8:], s)
		fw.n += need
		return
	}
	fw.ensure(8)
	binary.BigEndian.PutUint64(fw.buf[fw.n:], uint64(len(s)))
	fw.n += 8
	for len(s) > 0 {
		fw.ensure(1)
		n := copy(fw.buf[fw.n:], s)
		fw.n += n
		s = s[n:]
	}
}
func (fw *FramedSHA256) WriteFramedInt(v int) {
	var tmp [20]byte
	fw.WriteFramed(strconv.AppendInt(tmp[:0], int64(v), 10))
}
func (fw *FramedSHA256) WriteFramedByte(b byte) {
	fw.ensure(9)
	binary.BigEndian.PutUint64(fw.buf[fw.n:], 1)
	fw.buf[fw.n+8] = b
	fw.n += 9
}
func (fw *FramedSHA256) WriteFramedBool(b bool) {
	if b {
		fw.WriteFramedByte(1)
	} else {
		fw.WriteFramedByte(0)
	}
}
func (fw *FramedSHA256) WriteStatStamp(st fs.FileInfo) {
	fw.ensure(16)
	binary.BigEndian.PutUint64(fw.buf[fw.n:], uint64(st.Size()))
	binary.BigEndian.PutUint64(fw.buf[fw.n+8:], uint64(st.ModTime().UnixNano()))
	fw.n += 16
}
func (fw *FramedSHA256) SumHex() string {
	if fw.n > 0 {
		_, _ = fw.h.Write(fw.buf[:fw.n])
		fw.n = 0
	}
	hex.Encode(fw.buf[32:96], fw.h.Sum(fw.buf[:0]))
	return string(fw.buf[32:96])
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

// Cap the in-memory digest cache above one toolchain (~15.5k files) plus
// dependency packages (~119k files with Mathlib) so checks stay warm without
// thrashing, while keeping worst-case map memory under ~50 MiB (vs ~380 MiB at 2.5M).
const maxStrictContentCacheEntries = 262_144

var (
	strictContentMu    sync.Mutex
	strictContentCache = make(map[StrictFileStamp]Hash256, 1024)
)

func putStrictContentCache(k StrictFileStamp, sum Hash256) {
	putStrictContentCacheWithCap(k, sum, maxStrictContentCacheEntries)
}

func putStrictContentCacheWithCap(k StrictFileStamp, sum Hash256, maxEntries int) {
	strictContentMu.Lock()
	if _, exists := strictContentCache[k]; !exists {
		if len(strictContentCache) >= maxEntries {
			// Copy retained entries into a fresh map instead of deleting in place
			// so Go SwissMap sub-tables do not retain inflated heap capacity.
			keep := maxEntries - maxEntries/4
			next := make(map[StrictFileStamp]Hash256, keep+1)
			for oldKey, oldSum := range strictContentCache {
				next[oldKey] = oldSum
				if len(next) >= keep {
					break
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

func sha256FileWithBufAndStat(path string, buf []byte) (Hash256, StrictFileStamp, bool, error) {
	var zero Hash256
	f, err := os.Open(path)
	if err != nil {
		return zero, StrictFileStamp{}, false, err
	}
	defer func() { _ = f.Close() }()
	h := sha256.New()
	if _, err := io.CopyBuffer(h, f, buf); err != nil {
		return zero, StrictFileStamp{}, false, err
	}
	copy(zero[:], h.Sum(nil))
	fdInfo, fdErr := f.Stat()
	if fdErr != nil {
		return zero, StrictFileStamp{}, false, nil
	}
	fdKey, ok := StrictStampFromStat(fdInfo)
	return zero, fdKey, ok, nil
}

const (
	strictHashParallelThreshold = 32
	strictHashMaxWorkers        = 16
	strictHashBufSize           = 128 * 1024
)

// FileToHash identifies a regular file and its pre-stat metadata for batch content hashing.
type FileToHash struct {
	Path string
	Info fs.FileInfo
}

// hashAndCacheFile hashes path from disk and memoizes sum in both the in-memory
// cache and opts.Cache only if the opened descriptor stat and post-read os.Stat
// both match the pre-read stamp k (TOCTOU-safe against concurrent modifications).
func hashAndCacheFile(path string, info fs.FileInfo, buf []byte, opts HashOptions) (Hash256, error) {
	if buf == nil {
		buf = make([]byte, strictHashBufSize)
	}
	if opts.NoCache {
		return sha256FileWithBuf(path, buf)
	}
	k, ok := StrictStampFromStat(info)
	if !ok {
		return sha256FileWithBuf(path, buf)
	}
	sum, fdKey, fdOK, err := sha256FileWithBufAndStat(path, buf)
	if err != nil {
		return sum, err
	}
	if fdOK && fdKey == k {
		if postInfo, sErr := os.Stat(path); sErr == nil {
			if postKey, postOK := StrictStampFromStat(postInfo); postOK && postKey == k {
				putStrictContentCache(k, sum)
				if opts.Cache != nil {
					opts.Cache.StoreDigest(filepath.Clean(path), k, sum)
				}
			}
		}
	}
	return sum, nil
}

// StrictHashFile computes the SHA-256 digest of path directly from file contents.
func StrictHashFile(path string) (Hash256, error) {
	return sha256FileWithBuf(path, make([]byte, strictHashBufSize))
}

// StrictHashFilesWithOptions hashes files by content in index order, reusing in-memory and
// persistent caches unless opts.NoCache is true and hashing uncached batches at or above
// the parallel threshold across a bounded worker pool; returns the first error in index order.
func StrictHashFilesWithOptions(files []FileToHash, opts HashOptions) ([]Hash256, error) {
	return strictHashBatch(len(files), func(i int) (string, fs.FileInfo) {
		return files[i].Path, files[i].Info
	}, opts)
}

func strictHashWorkerCount(uncachedCount int) int {
	if uncachedCount >= strictHashParallelThreshold {
		return min(runtime.NumCPU(), strictHashMaxWorkers)
	}
	return 1
}

func strictHashUncached(
	uncached []int,
	at func(int) (string, fs.FileInfo),
	opts HashOptions,
	results []Hash256,
	workers int,
) error {
	if len(uncached) == 0 {
		return nil
	}
	workers = min(workers, len(uncached))
	if workers <= 1 {
		buf := make([]byte, strictHashBufSize)
		for _, idx := range uncached {
			path, info := at(idx)
			sum, err := hashAndCacheFile(path, info, buf, opts)
			if err != nil {
				return fmt.Errorf("strict hash %s: %w", path, err)
			}
			results[idx] = sum
		}
		return nil
	}
	errs := make([]error, len(uncached))
	var next atomic.Int64
	var wg sync.WaitGroup
	wg.Add(workers)
	for worker := 0; worker < workers; worker++ {
		go func() {
			defer wg.Done()
			buf := make([]byte, strictHashBufSize)
			for {
				pos := int(next.Add(1) - 1)
				if pos >= len(uncached) {
					return
				}
				idx := uncached[pos]
				path, info := at(idx)
				sum, err := hashAndCacheFile(path, info, buf, opts)
				if err != nil {
					errs[pos] = fmt.Errorf("strict hash %s: %w", path, err)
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
	return nil
}

func strictHashBatch(n int, at func(int) (string, fs.FileInfo), opts HashOptions) ([]Hash256, error) {
	if n == 0 {
		return nil, nil
	}
	results := make([]Hash256, n)
	uncached := make([]int, 0, n)
	if opts.NoCache {
		for i := 0; i < n; i++ {
			uncached = append(uncached, i)
		}
	} else {
		keys := make([]StrictFileStamp, n)
		hasKey := make([]bool, n)
		inMemHit := make([]bool, n)
		strictContentMu.Lock()
		for i := 0; i < n; i++ {
			_, info := at(i)
			if k, ok := StrictStampFromStat(info); ok {
				keys[i] = k
				hasKey[i] = true
				if sum, hit := strictContentCache[k]; hit {
					results[i] = sum
					inMemHit[i] = true
				}
			}
		}
		strictContentMu.Unlock()

		for i := 0; i < n; i++ {
			if inMemHit[i] {
				continue
			}
			if hasKey[i] && opts.Cache != nil {
				path, _ := at(i)
				if cached, cHit := opts.Cache.LookupDigest(filepath.Clean(path), keys[i]); cHit {
					results[i] = cached
					putStrictContentCache(keys[i], cached)
					continue
				}
			}
			uncached = append(uncached, i)
		}
	}

	if err := strictHashUncached(uncached, at, opts, results, strictHashWorkerCount(len(uncached))); err != nil {
		return nil, err
	}
	return results, nil
}

// StrictHashFileWithOptions hashes path by content, reusing the in-memory and
// optional persistent FileDigestCache when opts.NoCache is false and info yields
// a full StrictFileStamp. When opts.NoCache is true, disk bytes are always read
// fresh and neither cache is queried or populated.
func StrictHashFileWithOptions(path string, info fs.FileInfo, opts HashOptions) (Hash256, error) {
	if !opts.NoCache {
		if k, ok := StrictStampFromStat(info); ok {
			strictContentMu.Lock()
			sum, hit := strictContentCache[k]
			strictContentMu.Unlock()
			if hit {
				return sum, nil
			}
			if opts.Cache != nil {
				if cached, cHit := opts.Cache.LookupDigest(filepath.Clean(path), k); cHit {
					putStrictContentCache(k, cached)
					return cached, nil
				}
			}
		}
	}
	return hashAndCacheFile(path, info, nil, opts)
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
	cleanRoot := filepath.Clean(root)
	var rootPrefix string
	if cleanRoot != "." {
		if strings.HasSuffix(cleanRoot, string(filepath.Separator)) {
			rootPrefix = cleanRoot
		} else {
			rootPrefix = cleanRoot + string(filepath.Separator)
		}
	}
	err := filepath.WalkDir(root, func(path string, d fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		var rel string
		if path == root {
			rel = "."
		} else if rootPrefix != "" {
			if trimmed, ok := strings.CutPrefix(path, rootPrefix); ok && trimmed != "" {
				rel = trimmed
			}
		}
		if rel == "" {
			var relErr error
			rel, relErr = filepath.Rel(root, path)
			if relErr != nil {
				return relErr
			}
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
	workers := min(runtime.NumCPU(), 8, (len(cands)+63)/64)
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
				end := min(start+64, len(cands))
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
	WriteUint64(w, uint64(len(entries)))
	if !strict {
		for _, e := range entries {
			WriteFramed(w, []byte(e.Rel))
			WriteStatStamp(w, e.Info)
		}
		return nil
	}

	WriteFramed(w, []byte("LF_STRICT_TREE_V1"))
	results, err := strictHashBatch(len(entries), func(i int) (string, fs.FileInfo) {
		return entries[i].Path, entries[i].Info
	}, opts)
	if err != nil {
		return err
	}

	for i, e := range entries {
		WriteFramed(w, []byte(e.Rel))
		WriteFramed(w, []byte{1})
		WriteFramed(w, results[i][:])
	}
	return nil
}
