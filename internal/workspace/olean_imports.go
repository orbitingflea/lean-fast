package workspace

import (
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/leanlex"
)

const (
	oleanMagicPrefix            = "olean"
	oleanV2HeaderSize           = 96 // 5 magic + 1 ver + 1 flags + 33 lean ver + 40 git hash + 8 baseAddr + 8 rootPtr
	oleanVersion2               = 2
	oleanTagArray               = 246
	oleanTagString              = 249
	oleanMaxImports             = 65536
	oleanMaxNameDepth           = 64
	oleanMaxStringBytes         = 4096
	maxOleanImportsCacheEntries = 65_536
	oleanPageSize               = 32 * 1024 // 32 KiB per cached page
	oleanPageCacheSlots         = 8         // 256 KiB bounded page cache per open reader
	oleanMaxNameCacheEntries    = 16_384
	maxSeedDigestVariants       = 16
)

var oleanMagicBytes = []byte(oleanMagicPrefix)

type oleanImportsCacheEntry struct {
	imports   []string
	isOleanV2 bool
}

var (
	oleanImportsMu          sync.Mutex
	oleanImportsCache       = make(map[fsutil.StrictFileStamp]oleanImportsCacheEntry, 1024)
	oleanHeaderDecodeCount  atomic.Uint64
	extDigestComputeCounter atomic.Uint64
)

func putOleanImportsCache(stamp fsutil.StrictFileStamp, entry oleanImportsCacheEntry) {
	oleanImportsMu.Lock()
	if _, exists := oleanImportsCache[stamp]; !exists {
		if len(oleanImportsCache) >= maxOleanImportsCacheEntries {
			// Allocate a fresh map retaining ~75% of entries so Go maps do not hold dead heap slack.
			keep := maxOleanImportsCacheEntries - (maxOleanImportsCacheEntries / 4)
			next := make(map[fsutil.StrictFileStamp]oleanImportsCacheEntry, keep+1)
			for k, v := range oleanImportsCache {
				next[k] = v
				if len(next) >= keep {
					break
				}
			}
			oleanImportsCache = next
		}
		oleanImportsCache[stamp] = entry
	}
	oleanImportsMu.Unlock()
}

// OleanImportsCache provides optional persistent memoization for decoded
// Lean 4 `.olean` v2 import headers keyed by (clean path, StrictFileStamp).
// Implementations must be safe for concurrent calls from parallel wave workers.
type OleanImportsCache interface {
	LookupOleanImports(path string, stamp fsutil.StrictFileStamp) (imports []string, isV2 bool, hit bool)
	StoreOleanImports(path string, stamp fsutil.StrictFileStamp, imports []string, isV2 bool)
}

func readOleanImportsWithCache(path string, st os.FileInfo, cache OleanImportsCache, noCache bool) ([]string, bool, error) {
	if noCache {
		oleanHeaderDecodeCount.Add(1)
		return readOleanImports(path)
	}
	if stamp, ok := fsutil.StrictStampFromStat(st); ok {
		oleanImportsMu.Lock()
		entry, hit := oleanImportsCache[stamp]
		oleanImportsMu.Unlock()
		if hit {
			return entry.imports, entry.isOleanV2, nil
		}
		cleanPath := filepath.Clean(path)
		if cache != nil {
			if imps, isV2, cHit := cache.LookupOleanImports(cleanPath, stamp); cHit {
				putOleanImportsCache(stamp, oleanImportsCacheEntry{imports: imps, isOleanV2: isV2})
				return imps, isV2, nil
			}
		}
		oleanHeaderDecodeCount.Add(1)
		imps, isV2, fdStat, err := readOleanImportsWithStat(path)
		if err != nil {
			return nil, false, err
		}
		// Only cache decoded headers when both the open fd stat after reading and
		// a post-read os.Stat(path) match the pre-read StrictFileStamp (TOCTOU safe).
		if fdStamp, fdOK := fsutil.StrictStampFromStat(fdStat); fdOK && fdStamp == stamp {
			if postSt, sErr := os.Stat(path); sErr == nil {
				if postStamp, postOK := fsutil.StrictStampFromStat(postSt); postOK && postStamp == stamp {
					putOleanImportsCache(stamp, oleanImportsCacheEntry{imports: imps, isOleanV2: isV2})
					if cache != nil {
						cache.StoreOleanImports(cleanPath, stamp, imps, isV2)
					}
				}
			}
		}
		return imps, isV2, nil
	}
	oleanHeaderDecodeCount.Add(1)
	return readOleanImports(path)
}

var (
	errUnsupportedOlean = errors.New("unsupported or corrupt olean header")
)

// readOleanImports reads direct module imports from a Lean 4 `.olean` (v2) file
// using bounded random-access reads (without loading the full file into memory).
//
// Return values:
//   - (imports, true, nil): file is a valid Lean 4 `.olean` v2 and imports were decoded.
//   - (nil, false, nil): file does not carry the `olean` magic header (e.g. a synthetic stub).
//   - (nil, false, err): file starts with `olean` magic but cannot be decoded safely, or I/O failed.
func readOleanImports(path string) ([]string, bool, error) {
	imps, isV2, _, err := readOleanImportsWithStat(path)
	return imps, isV2, err
}

func readOleanImportsWithStat(path string) ([]string, bool, os.FileInfo, error) {
	f, err := os.Open(path)
	if err != nil {
		return nil, false, nil, err
	}
	defer func() { _ = f.Close() }()

	st, err := f.Stat()
	if err != nil {
		return nil, false, nil, err
	}
	fileSize := st.Size()
	if fileSize < int64(len(oleanMagicPrefix)) {
		postSt, _ := f.Stat()
		return nil, false, postSt, nil
	}

	pr := acquireOleanPagedReader(f, fileSize)
	defer pr.release()

	magic, err := pr.sliceAt(0, len(oleanMagicPrefix))
	if err != nil {
		return nil, false, nil, err
	}
	if !bytes.Equal(magic, oleanMagicBytes) {
		postSt, _ := f.Stat()
		return nil, false, postSt, nil
	}
	if fileSize < oleanV2HeaderSize {
		return nil, false, nil, fmt.Errorf("%w: %s too short (%d bytes)", errUnsupportedOlean, path, fileSize)
	}

	hdr, err := pr.sliceAt(0, oleanV2HeaderSize)
	if err != nil {
		return nil, false, nil, err
	}
	if hdr[5] != oleanVersion2 {
		return nil, false, nil, fmt.Errorf("%w: %s has version %d (expected %d)", errUnsupportedOlean, path, hdr[5], oleanVersion2)
	}
	baseAddr := binary.LittleEndian.Uint64(hdr[80:88])
	rootPtr := binary.LittleEndian.Uint64(hdr[88:96])

	r := oleanRegionReader{
		pr:       pr,
		baseAddr: baseAddr,
		fileSize: uint64(fileSize),
	}
	imports, err := r.decodeModuleImports(rootPtr)
	if err != nil {
		return nil, false, nil, fmt.Errorf("%w: %s: %v", errUnsupportedOlean, path, err)
	}
	postSt, _ := f.Stat()
	return imports, true, postSt, nil
}

type oleanPageSlot struct {
	pageIdx int64
	valid   int
	data    []byte
}

type oleanCachedName struct {
	name     string
	segCount int
}

// oleanPagedReader wraps an io.ReaderAt with a small fixed-slot page cache
// (at most oleanPageCacheSlots * oleanPageSize bytes) so `.olean` object graph
// traversal avoids thousands of tiny pread64 syscalls without loading whole files
// or relying on mmap.
type oleanPagedReader struct {
	ra        io.ReaderAt
	fileSize  int64
	slots     [oleanPageCacheSlots]oleanPageSlot
	nextSlot  int
	strBuf    []byte
	nameCache map[uint64]oleanCachedName
}

var oleanPagedReaderPool = sync.Pool{
	New: func() any {
		return &oleanPagedReader{}
	},
}

func acquireOleanPagedReader(ra io.ReaderAt, fileSize int64) *oleanPagedReader {
	pr := oleanPagedReaderPool.Get().(*oleanPagedReader)
	pr.ra = ra
	pr.fileSize = fileSize
	pr.nextSlot = 0
	for i := range pr.slots {
		pr.slots[i].pageIdx = -1
		pr.slots[i].valid = 0
	}
	if pr.nameCache != nil {
		clear(pr.nameCache)
	}
	return pr
}

func (pr *oleanPagedReader) release() {
	pr.ra = nil
	pr.fileSize = 0
	for i := range pr.slots {
		pr.slots[i].pageIdx = -1
		pr.slots[i].valid = 0
	}
	if len(pr.nameCache) > 2048 {
		pr.nameCache = nil
	} else if pr.nameCache != nil {
		clear(pr.nameCache)
	}
	if cap(pr.strBuf) > oleanMaxStringBytes {
		pr.strBuf = nil
	}
	oleanPagedReaderPool.Put(pr)
}

func (pr *oleanPagedReader) loadPage(pageIdx int64) (*oleanPageSlot, error) {
	for i := range pr.slots {
		if pr.slots[i].pageIdx == pageIdx {
			return &pr.slots[i], nil
		}
	}
	slot := &pr.slots[pr.nextSlot]
	pr.nextSlot = (pr.nextSlot + 1) % oleanPageCacheSlots

	pageStart := pageIdx * oleanPageSize
	want := oleanPageSize
	if rem := pr.fileSize - pageStart; rem < int64(want) {
		want = int(rem)
	}
	if want <= 0 {
		slot.pageIdx = -1
		slot.valid = 0
		return nil, io.ErrUnexpectedEOF
	}
	if len(slot.data) < oleanPageSize {
		slot.data = make([]byte, oleanPageSize)
	}
	n, err := pr.ra.ReadAt(slot.data[:want], pageStart)
	if err != nil && err != io.EOF {
		slot.pageIdx = -1
		slot.valid = 0
		return nil, err
	}
	if n == 0 {
		slot.pageIdx = -1
		slot.valid = 0
		return nil, io.ErrUnexpectedEOF
	}
	slot.pageIdx = pageIdx
	slot.valid = n
	return slot, nil
}

// sliceAt returns a temporary view of length bytes starting at off.
// When the span lies within a single cached page, it returns a direct slice into
// the page buffer with zero copies; across page boundaries it copies into dstBuf.
// Callers must copy or consume the returned slice before the next read.
func (pr *oleanPagedReader) sliceAt(off int64, length int) ([]byte, error) {
	if length == 0 {
		return nil, nil
	}
	if off < 0 || off > pr.fileSize || int64(length) > pr.fileSize-off {
		return nil, io.ErrUnexpectedEOF
	}
	pageIdx := off / oleanPageSize
	pageOff := int(off % oleanPageSize)
	if pageOff+length <= oleanPageSize {
		slot, err := pr.loadPage(pageIdx)
		if err != nil {
			return nil, err
		}
		if pageOff+length > slot.valid {
			return nil, io.ErrUnexpectedEOF
		}
		return slot.data[pageOff : pageOff+length], nil
	}
	if cap(pr.strBuf) < length {
		pr.strBuf = make([]byte, length)
	}
	dst := pr.strBuf[:length]
	if err := pr.readFullAt(off, dst); err != nil {
		return nil, err
	}
	return dst, nil
}

func (pr *oleanPagedReader) readFullAt(off int64, dst []byte) error {
	if len(dst) == 0 {
		return nil
	}
	if off < 0 || off > pr.fileSize || int64(len(dst)) > pr.fileSize-off {
		return io.ErrUnexpectedEOF
	}
	// Bypass the small page cache for large contiguous reads (e.g., giant import pointer arrays).
	if len(dst) >= oleanPageSize {
		n, err := pr.ra.ReadAt(dst, off)
		if err != nil && !(err == io.EOF && n == len(dst)) {
			return err
		}
		if n != len(dst) {
			return io.ErrUnexpectedEOF
		}
		return nil
	}
	written := 0
	for written < len(dst) {
		curOff := off + int64(written)
		pageIdx := curOff / oleanPageSize
		pageOff := int(curOff % oleanPageSize)
		slot, err := pr.loadPage(pageIdx)
		if err != nil {
			return err
		}
		avail := slot.valid - pageOff
		if avail <= 0 {
			return io.ErrUnexpectedEOF
		}
		need := len(dst) - written
		take := avail
		if take > need {
			take = need
		}
		copy(dst[written:written+take], slot.data[pageOff:pageOff+take])
		written += take
		if take < need && pageOff+take < oleanPageSize {
			// Underlying file ended before the end of this page (truncated mid-read).
			return io.ErrUnexpectedEOF
		}
	}
	return nil
}

type oleanRegionReader struct {
	pr       *oleanPagedReader
	baseAddr uint64
	fileSize uint64
}

func (r *oleanRegionReader) ptrOffset(ptr uint64, need uint64) (int64, error) {
	if ptr&1 != 0 {
		return 0, errors.New("unexpected scalar pointer")
	}
	if ptr < r.baseAddr {
		return 0, fmt.Errorf("pointer 0x%x below base 0x%x", ptr, r.baseAddr)
	}
	off := ptr - r.baseAddr
	if off > r.fileSize || need > r.fileSize-off {
		return 0, fmt.Errorf("pointer offset %d (+%d) out of range (size %d)", off, need, r.fileSize)
	}
	return int64(off), nil
}

func (r *oleanRegionReader) readBytesAt(ptr uint64, buf []byte) error {
	off, err := r.ptrOffset(ptr, uint64(len(buf)))
	if err != nil {
		return err
	}
	return r.pr.readFullAt(off, buf)
}

func (r *oleanRegionReader) readObjHeader(ptr uint64) (numObjs uint8, tag uint8, err error) {
	off, err := r.ptrOffset(ptr, 8)
	if err != nil {
		return 0, 0, err
	}
	buf, err := r.pr.sliceAt(off, 8)
	if err != nil {
		return 0, 0, err
	}
	return buf[6], buf[7], nil
}

func (r *oleanRegionReader) readU64At(ptr uint64, delta uint64) (uint64, error) {
	if ptr > ^uint64(0)-delta {
		return 0, errors.New("pointer arithmetic overflow")
	}
	off, err := r.ptrOffset(ptr+delta, 8)
	if err != nil {
		return 0, err
	}
	buf, err := r.pr.sliceAt(off, 8)
	if err != nil {
		return 0, err
	}
	return binary.LittleEndian.Uint64(buf), nil
}

func (r *oleanRegionReader) readString(ptr uint64) (string, error) {
	_, tag, err := r.readObjHeader(ptr)
	if err != nil {
		return "", err
	}
	if tag != oleanTagString {
		return "", fmt.Errorf("expected string tag %d, got %d", oleanTagString, tag)
	}
	// lean_string_object: 8-byte header + size (u64) + capacity (u64) + length (u64) + NUL-terminated UTF-8 bytes.
	sz, err := r.readU64At(ptr, 8)
	if err != nil {
		return "", err
	}
	if sz == 0 || sz > oleanMaxStringBytes {
		return "", fmt.Errorf("invalid string size %d", sz)
	}
	strLen := sz - 1
	if strLen == 0 {
		return "", nil
	}
	if ptr > ^uint64(0)-32 {
		return "", errors.New("string payload pointer overflow")
	}
	off, err := r.ptrOffset(ptr+32, strLen)
	if err != nil {
		return "", err
	}
	raw, err := r.pr.sliceAt(off, int(strLen))
	if err != nil {
		return "", err
	}
	return string(raw), nil
}

func formatLeanSegment(seg string) string {
	for i := 0; i < len(seg); i++ {
		c := seg[i]
		if c >= 0x80 {
			return leanlex.FormatModuleSegments([]string{seg})
		}
		if c == '.' || c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\v' || c == '\f' {
			return "«" + seg + "»"
		}
	}
	return seg
}

func (r *oleanRegionReader) readNameStr(ptr uint64, depth int) (string, int, error) {
	if depth > oleanMaxNameDepth {
		return "", 0, errors.New("name depth exceeds limit")
	}
	if ptr&1 != 0 {
		if ptr>>1 == 0 {
			return "", 0, nil // Name.anonymous
		}
		return "", 0, fmt.Errorf("unexpected scalar name value %d", ptr>>1)
	}
	if cached, ok := r.pr.nameCache[ptr]; ok && depth+cached.segCount <= oleanMaxNameDepth {
		return cached.name, cached.segCount, nil
	}
	numObjs, tag, err := r.readObjHeader(ptr)
	if err != nil {
		return "", 0, err
	}
	var name string
	var segCount int
	switch tag {
	case 1: // Name.str (pre : Name) (s : String)
		if numObjs < 2 {
			return "", 0, fmt.Errorf("Name.str expects >=2 obj fields, got %d", numObjs)
		}
		pre, err := r.readU64At(ptr, 8)
		if err != nil {
			return "", 0, err
		}
		strPtr, err := r.readU64At(ptr, 16)
		if err != nil {
			return "", 0, err
		}
		preName, preCount, err := r.readNameStr(pre, depth+1)
		if err != nil {
			return "", 0, err
		}
		part, err := r.readString(strPtr)
		if err != nil {
			return "", 0, err
		}
		seg := formatLeanSegment(part)
		if preCount == 0 {
			name = seg
		} else {
			name = preName + "." + seg
		}
		segCount = preCount + 1
	case 2: // Name.num (pre : Name) (i : Nat)
		if numObjs < 2 {
			return "", 0, fmt.Errorf("Name.num expects >=2 obj fields, got %d", numObjs)
		}
		pre, err := r.readU64At(ptr, 8)
		if err != nil {
			return "", 0, err
		}
		numPtr, err := r.readU64At(ptr, 16)
		if err != nil {
			return "", 0, err
		}
		if numPtr&1 == 0 {
			return "", 0, errors.New("non-scalar Name.num component unsupported")
		}
		preName, preCount, err := r.readNameStr(pre, depth+1)
		if err != nil {
			return "", 0, err
		}
		seg := strconv.FormatUint(numPtr>>1, 10)
		if preCount == 0 {
			name = seg
		} else {
			name = preName + "." + seg
		}
		segCount = preCount + 1
	default:
		return "", 0, fmt.Errorf("unexpected Name tag %d", tag)
	}
	if r.pr.nameCache == nil {
		r.pr.nameCache = make(map[uint64]oleanCachedName, 64)
	}
	if len(r.pr.nameCache) < oleanMaxNameCacheEntries {
		r.pr.nameCache[ptr] = oleanCachedName{name: name, segCount: segCount}
	}
	return name, segCount, nil
}

func (r *oleanRegionReader) decodeModuleImports(rootPtr uint64) ([]string, error) {
	numObjs, tag, err := r.readObjHeader(rootPtr)
	if err != nil {
		return nil, err
	}
	// ModuleData is a single-constructor struct (tag 0) whose first object field is `imports : Array Import`.
	if tag != 0 || numObjs < 1 {
		return nil, fmt.Errorf("unexpected ModuleData header tag=%d numObjs=%d", tag, numObjs)
	}
	arrPtr, err := r.readU64At(rootPtr, 8)
	if err != nil {
		return nil, err
	}
	_, arrTag, err := r.readObjHeader(arrPtr)
	if err != nil {
		return nil, err
	}
	if arrTag != oleanTagArray {
		return nil, fmt.Errorf("expected imports array tag %d, got %d", oleanTagArray, arrTag)
	}
	sz, err := r.readU64At(arrPtr, 8)
	if err != nil {
		return nil, err
	}
	if sz > oleanMaxImports {
		return nil, fmt.Errorf("import array size %d exceeds limit %d", sz, oleanMaxImports)
	}
	if sz == 0 {
		return nil, nil
	}
	if arrPtr > ^uint64(0)-24 {
		return nil, errors.New("import array data pointer overflow")
	}
	rawPtrs := make([]byte, sz*8)
	if err := r.readBytesAt(arrPtr+24, rawPtrs); err != nil {
		return nil, err
	}
	out := make([]string, 0, sz)
	seen := make(map[string]struct{}, sz)
	for i := uint64(0); i < sz; i++ {
		impPtr := binary.LittleEndian.Uint64(rawPtrs[i*8 : (i+1)*8])
		impObjs, impTag, err := r.readObjHeader(impPtr)
		if err != nil {
			return nil, err
		}
		if impTag != 0 || impObjs < 1 {
			return nil, fmt.Errorf("unexpected Import header tag=%d numObjs=%d", impTag, impObjs)
		}
		modNamePtr, err := r.readU64At(impPtr, 8)
		if err != nil {
			return nil, err
		}
		modName, segCount, err := r.readNameStr(modNamePtr, 0)
		if err != nil {
			return nil, err
		}
		if segCount == 0 {
			continue
		}
		if _, dup := seen[modName]; !dup {
			seen[modName] = struct{}{}
			out = append(out, modName)
		}
	}
	return out, nil
}

type externalPartHash struct {
	suffix string
	sum    Hash256
}

type externalModuleRecord struct {
	status       uint8 // 0=missing, 1=sysroot, 2=external pkg
	searchDir    string
	parts        []externalPartHash
	imports      []string
	fallbackFull bool
}

type cachedSeedDigest struct {
	digest       Hash256
	skipped      []string
	visited      map[string]struct{}
	visitedRoots map[string]bool
}

func moduleFirstSegment(mod string) string {
	// Fast path: no UTF-8 lead byte 0xC2 (used by guillemet '«', U+00AB).
	if strings.IndexByte(mod, 0xc2) < 0 {
		if idx := strings.IndexByte(mod, '.'); idx >= 0 {
			return mod[:idx]
		}
		return mod
	}
	segs := leanlex.SplitModuleSegments(mod)
	if len(segs) == 0 {
		return ""
	}
	return segs[0]
}

func (e *cachedSeedDigest) matches(localMods map[string]bool) bool {
	for _, m := range e.skipped {
		if !localMods[m] {
			return false
		}
	}
	if len(localMods) == 0 {
		return true
	}
	if len(localMods) <= len(e.visited) {
		lastMissRoot := ""
		for m, ok := range localMods {
			if !ok {
				continue
			}
			// Fast prefix check when the previous local module's top-level root missed visitedRoots.
			if lastMissRoot != "" && len(m) > len(lastMissRoot) && m[len(lastMissRoot)] == '.' && m[:len(lastMissRoot)] == lastMissRoot {
				continue
			}
			root := moduleFirstSegment(m)
			if !e.visitedRoots[root] {
				if strings.IndexByte(root, 0xc2) < 0 {
					lastMissRoot = root
				}
				continue
			}
			if _, hit := e.visited[m]; hit {
				return false
			}
		}
	} else {
		for m := range e.visited {
			if localMods[m] {
				return false
			}
		}
	}
	return true
}

type externalImportCache struct {
	pkgDirs       []string
	pkgDirsDigest Hash256
	sysLibDir     string
	digestCache   fsutil.FileDigestCache
	oleanCache    OleanImportsCache
	noCache       bool

	// Immutable top-level directory indexes populated once in newExternalImportCache.
	rootDirPkgIdx   map[string][]int
	rootOleanPkgIdx map[string][]int
	unindexedPkgIdx []int
	sysRootDirs     map[string]bool
	sysRootOleans   map[string]bool
	sysUnindexed    bool
	srcRootsBy      map[string][]string

	// Lazily populated directory filename cache (protects parallel wave locates).
	dirEntsMu sync.RWMutex
	dirEnts   map[string]map[string]struct{}

	mods          map[string]externalModuleRecord
	natLibs       map[string][]externalPartHash
	fullTree      map[string]Hash256
	nativeErr     map[string]error
	digestBySeeds map[Hash256][]cachedSeedDigest
}

func computeSourceRoots(searchDir string) []string {
	var roots []string
	// Standard Lake layout: `<pkg>/.lake/build/lib/lean` -> package root is 4 parents up.
	if filepath.Base(searchDir) == "lean" &&
		filepath.Base(filepath.Dir(searchDir)) == "lib" &&
		filepath.Base(filepath.Dir(filepath.Dir(searchDir))) == "build" &&
		filepath.Base(filepath.Dir(filepath.Dir(filepath.Dir(searchDir)))) == ".lake" {
		pkgRoot := filepath.Dir(filepath.Dir(filepath.Dir(filepath.Dir(searchDir))))
		roots = append(roots, pkgRoot, filepath.Join(pkgRoot, "src"))
	}
	return roots
}

func newExternalImportCache(
	tc Toolchain,
	pkgDirs []ReadOnlySearchDir,
	digestCache fsutil.FileDigestCache,
	oleanCache OleanImportsCache,
	noCache bool,
) *externalImportCache {
	cleanDirs := make([]string, 0, len(pkgDirs))
	seen := make(map[string]bool, len(pkgDirs))
	for _, d := range pkgDirs {
		c := filepath.Clean(string(d))
		if c == "" || seen[c] {
			continue
		}
		seen[c] = true
		cleanDirs = append(cleanDirs, c)
	}
	if noCache {
		digestCache = nil
		oleanCache = nil
	}

	hPkg := sha256.New()
	fsutil.WriteUint64(hPkg, uint64(len(cleanDirs)))
	for _, d := range cleanDirs {
		fsutil.WriteFramed(hPkg, []byte(d))
	}
	var pkgDirsDigest Hash256
	copy(pkgDirsDigest[:], hPkg.Sum(nil))

	rootDirPkgIdx := make(map[string][]int, len(cleanDirs)*2)
	rootOleanPkgIdx := make(map[string][]int, len(cleanDirs)*2)
	var unindexedPkgIdx []int
	dirEnts := make(map[string]map[string]struct{}, len(cleanDirs)*2)
	srcRootsBy := make(map[string][]string, len(cleanDirs))

	for i, sd := range cleanDirs {
		srcRootsBy[sd] = computeSourceRoots(sd)
		ents, err := os.ReadDir(sd)
		if err != nil {
			if !errors.Is(err, os.ErrNotExist) {
				unindexedPkgIdx = append(unindexedPkgIdx, i)
			}
			continue
		}
		names := make(map[string]struct{}, len(ents))
		for _, ent := range ents {
			name := ent.Name()
			names[name] = struct{}{}
			isDir := ent.IsDir()
			isSymlink := ent.Type()&os.ModeSymlink != 0
			if isDir || isSymlink {
				rootDirPkgIdx[name] = append(rootDirPkgIdx[name], i)
			}
			if !isDir && strings.HasSuffix(name, ".olean") {
				stem := strings.TrimSuffix(name, ".olean")
				rootOleanPkgIdx[stem] = append(rootOleanPkgIdx[stem], i)
			}
		}
		dirEnts[sd] = names
	}

	sysLibDir := filepath.Clean(string(tc.Sysroot.LibLeanDir()))
	var sysRootDirs map[string]bool
	var sysRootOleans map[string]bool
	sysUnindexed := false
	if sysLibDir != "" {
		ents, err := os.ReadDir(sysLibDir)
		if err != nil {
			if !errors.Is(err, os.ErrNotExist) {
				sysUnindexed = true
			}
		} else {
			sysRootDirs = make(map[string]bool, len(ents))
			sysRootOleans = make(map[string]bool, len(ents))
			for _, ent := range ents {
				name := ent.Name()
				isDir := ent.IsDir()
				isSymlink := ent.Type()&os.ModeSymlink != 0
				if isDir || isSymlink {
					sysRootDirs[name] = true
				}
				if !isDir && strings.HasSuffix(name, ".olean") {
					sysRootOleans[strings.TrimSuffix(name, ".olean")] = true
				}
			}
		}
	}

	return &externalImportCache{
		pkgDirs:         cleanDirs,
		pkgDirsDigest:   pkgDirsDigest,
		sysLibDir:       sysLibDir,
		digestCache:     digestCache,
		oleanCache:      oleanCache,
		noCache:         noCache,
		rootDirPkgIdx:   rootDirPkgIdx,
		rootOleanPkgIdx: rootOleanPkgIdx,
		unindexedPkgIdx: unindexedPkgIdx,
		sysRootDirs:     sysRootDirs,
		sysRootOleans:   sysRootOleans,
		sysUnindexed:    sysUnindexed,
		srcRootsBy:      srcRootsBy,
		dirEnts:         dirEnts,
		mods:            make(map[string]externalModuleRecord),
		natLibs:         make(map[string][]externalPartHash),
		fullTree:        make(map[string]Hash256),
		nativeErr:       make(map[string]error),
		digestBySeeds:   make(map[Hash256][]cachedSeedDigest),
	}
}

func (c *externalImportCache) hashOpts() fsutil.HashOptions {
	if c.noCache {
		return fsutil.HashOptions{NoCache: true}
	}
	return fsutil.HashOptions{Cache: c.digestCache}
}

func (c *externalImportCache) candidateSourceRoots(searchDir string) []string {
	if cached, ok := c.srcRootsBy[searchDir]; ok {
		return cached
	}
	return computeSourceRoots(searchDir)
}

func (c *externalImportCache) dirEntrySet(dir string) (map[string]struct{}, bool) {
	c.dirEntsMu.RLock()
	names, ok := c.dirEnts[dir]
	c.dirEntsMu.RUnlock()
	if ok {
		return names, names != nil
	}
	ents, err := os.ReadDir(dir)
	var loaded map[string]struct{}
	if err == nil {
		loaded = make(map[string]struct{}, len(ents))
		for _, ent := range ents {
			loaded[ent.Name()] = struct{}{}
		}
	}
	c.dirEntsMu.Lock()
	if existing, exists := c.dirEnts[dir]; exists {
		c.dirEntsMu.Unlock()
		return existing, existing != nil
	}
	c.dirEnts[dir] = loaded
	c.dirEntsMu.Unlock()
	return loaded, loaded != nil
}

func (c *externalImportCache) scanSiblingLeanImports(searchDir, mod string) ([]string, bool) {
	segs := leanlex.SplitModuleSegments(mod)
	if !hasSafeModuleSegments(segs) {
		return nil, false
	}
	for _, root := range c.candidateSourceRoots(searchDir) {
		p := filepath.Join(append([]string{root}, segs...)...) + ".lean"
		raw, err := os.ReadFile(p)
		if err != nil {
			continue
		}
		hdr, hErr := leanlex.ScanHeader(raw)
		if hErr != nil {
			continue
		}
		out := make([]string, 0, len(hdr.Imports)+1)
		if !hdr.Prelude {
			out = append(out, "Init")
		}
		for _, imp := range hdr.Imports {
			if imp.Module != "" {
				out = append(out, imp.Module)
			}
		}
		return out, true
	}
	return nil, false
}

var externalArtifactSuffixes = []string{
	".olean",
	".olean.server",
	".olean.private",
	".ir.sig",
	".ir",
}

func hasSafeModuleSegments(segs []string) bool {
	if len(segs) == 0 {
		return false
	}
	for _, seg := range segs {
		if seg == "" || seg == "." || seg == ".." || strings.ContainsAny(seg, "/\\\x00") {
			return false
		}
	}
	return true
}

type locatedExternalPart struct {
	suffix string
	path   string
	info   os.FileInfo
}

type locatedExternalModule struct {
	status    uint8 // 0=missing, 1=sysroot, 2=external pkg
	searchDir string
	baseOlean string
	baseInfo  os.FileInfo
	parts     []locatedExternalPart
}

func (c *externalImportCache) locateInPkgDir(mod, sd string, segs []string) (locatedExternalModule, bool, error) {
	stem := filepath.Join(append([]string{sd}, segs...)...)
	baseOlean := stem + ".olean"
	st, err := os.Stat(baseOlean)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return locatedExternalModule{}, false, nil
		}
		return locatedExternalModule{}, false, fmt.Errorf("stat external module %s (%s): %w", mod, baseOlean, err)
	}
	if st.IsDir() {
		return locatedExternalModule{}, false, nil
	}

	parts := make([]locatedExternalPart, 0, len(externalArtifactSuffixes))
	parts = append(parts, locatedExternalPart{suffix: ".olean", path: baseOlean, info: st})
	dirNames, hasDirNames := c.dirEntrySet(filepath.Dir(baseOlean))
	baseStem := segs[len(segs)-1]
	for _, sfx := range externalArtifactSuffixes[1:] {
		if hasDirNames {
			if _, exists := dirNames[baseStem+sfx]; !exists {
				continue
			}
		}
		p := stem + sfx
		fi, serr := os.Stat(p)
		if serr != nil {
			if errors.Is(serr, os.ErrNotExist) {
				continue
			}
			return locatedExternalModule{}, false, fmt.Errorf("stat external artifact %s: %w", p, serr)
		}
		if fi.IsDir() {
			continue
		}
		parts = append(parts, locatedExternalPart{suffix: sfx, path: p, info: fi})
	}
	return locatedExternalModule{
		status:    2,
		searchDir: sd,
		baseOlean: baseOlean,
		baseInfo:  st,
		parts:     parts,
	}, true, nil
}

func (c *externalImportCache) locateModule(mod string) (locatedExternalModule, error) {
	segs := leanlex.SplitModuleSegments(mod)
	if !hasSafeModuleSegments(segs) {
		return locatedExternalModule{status: 0}, nil
	}

	// First match in package search path order wins (matching Lean LEAN_PATH semantics).
	// Use top-level directory index to skip non-matching pkgDirs in O(1) without ENOENT storms.
	var matched []int
	if len(segs) == 1 {
		matched = c.rootOleanPkgIdx[segs[0]]
	} else {
		matched = c.rootDirPkgIdx[segs[0]]
	}
	if len(c.unindexedPkgIdx) == 0 {
		for _, idx := range matched {
			loc, found, err := c.locateInPkgDir(mod, c.pkgDirs[idx], segs)
			if err != nil {
				return locatedExternalModule{}, err
			}
			if found {
				return loc, nil
			}
		}
	} else {
		// Merge sorted matched and unindexedPkgIdx in exact pkgDirs priority order.
		mi, ui := 0, 0
		for mi < len(matched) || ui < len(c.unindexedPkgIdx) {
			var idx int
			switch {
			case ui >= len(c.unindexedPkgIdx):
				idx = matched[mi]
				mi++
			case mi >= len(matched):
				idx = c.unindexedPkgIdx[ui]
				ui++
			case matched[mi] < c.unindexedPkgIdx[ui]:
				idx = matched[mi]
				mi++
			case c.unindexedPkgIdx[ui] < matched[mi]:
				idx = c.unindexedPkgIdx[ui]
				ui++
			default:
				idx = matched[mi]
				mi++
				ui++
			}
			loc, found, err := c.locateInPkgDir(mod, c.pkgDirs[idx], segs)
			if err != nil {
				return locatedExternalModule{}, err
			}
			if found {
				return loc, nil
			}
		}
	}

	if c.sysLibDir != "" {
		checkSys := c.sysUnindexed
		if !checkSys {
			if len(segs) == 1 {
				checkSys = c.sysRootOleans[segs[0]]
			} else {
				checkSys = c.sysRootDirs[segs[0]]
			}
		}
		if checkSys {
			sysOlean := filepath.Join(append([]string{c.sysLibDir}, segs...)...) + ".olean"
			if st, err := os.Stat(sysOlean); err == nil && !st.IsDir() {
				return locatedExternalModule{status: 1}, nil
			}
		}
	}

	return locatedExternalModule{status: 0}, nil
}

func (c *externalImportCache) resolveLocatedModulePure(mod string, loc locatedExternalModule) (externalModuleRecord, error) {
	if loc.status != 2 {
		return externalModuleRecord{status: loc.status}, nil
	}
	hashOpts := c.hashOpts()
	parts := make([]externalPartHash, 0, len(loc.parts))
	for _, lp := range loc.parts {
		sum, herr := fsutil.StrictHashFileWithOptions(lp.path, lp.info, hashOpts)
		if herr != nil {
			return externalModuleRecord{}, fmt.Errorf("strict hash %s: %w", lp.path, herr)
		}
		parts = append(parts, externalPartHash{suffix: lp.suffix, sum: sum})
	}

	imps, isOleanV2, oErr := readOleanImportsWithCache(loc.baseOlean, loc.baseInfo, c.oleanCache, c.noCache)
	rec := externalModuleRecord{
		status:    2,
		searchDir: loc.searchDir,
		parts:     parts,
	}
	switch {
	case oErr == nil && isOleanV2:
		rec.imports = imps
	case oErr == nil && !isOleanV2:
		// Synthetic non-olean stub (e.g. unit test placeholder): consult sibling `.lean`
		// header if present, otherwise treat as a leaf hashed strictly by content.
		if srcImps, ok := c.scanSiblingLeanImports(loc.searchDir, mod); ok {
			rec.imports = srcImps
		}
	default:
		// Real `olean` header that could not be decoded (corrupt or newer format):
		// try sibling `.lean` source first, otherwise fail closed on that package dir.
		if srcImps, ok := c.scanSiblingLeanImports(loc.searchDir, mod); ok {
			rec.imports = srcImps
		} else {
			rec.fallbackFull = true
		}
	}
	return rec, nil
}

func (c *externalImportCache) nativeLibHashes(searchDir string) ([]externalPartHash, error) {
	if cached, ok := c.natLibs[searchDir]; ok {
		return cached, nil
	}
	if prevErr, ok := c.nativeErr[searchDir]; ok {
		return nil, prevErr
	}
	parentLib := filepath.Dir(searchDir)
	if filepath.Base(searchDir) != "lean" || filepath.Base(parentLib) != "lib" {
		c.natLibs[searchDir] = nil
		return nil, nil
	}
	ents, err := os.ReadDir(parentLib)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			c.natLibs[searchDir] = nil
			return nil, nil
		}
		c.nativeErr[searchDir] = err
		return nil, err
	}
	sort.Slice(ents, func(i, j int) bool { return ents[i].Name() < ents[j].Name() })
	type natFile struct {
		name string
		path string
		info os.FileInfo
	}
	var libs []natFile
	for _, ent := range ents {
		if ent.IsDir() {
			continue
		}
		name := ent.Name()
		if !isNativeLibFileName(name) {
			continue
		}
		p := filepath.Join(parentLib, name)
		st, sErr := os.Stat(p)
		if sErr != nil {
			c.nativeErr[searchDir] = sErr
			return nil, sErr
		}
		if st.IsDir() {
			continue
		}
		libs = append(libs, natFile{name: name, path: p, info: st})
	}
	if !c.noCache && c.digestCache != nil && len(libs) > 0 {
		paths := make([]string, len(libs))
		for i, lf := range libs {
			paths[i] = lf.path
		}
		c.digestCache.PrefetchPaths(paths)
	}
	hashOpts := c.hashOpts()
	var out []externalPartHash
	for _, lf := range libs {
		sum, hErr := fsutil.StrictHashFileWithOptions(lf.path, lf.info, hashOpts)
		if hErr != nil {
			c.nativeErr[searchDir] = hErr
			return nil, hErr
		}
		out = append(out, externalPartHash{suffix: lf.name, sum: sum})
	}
	c.natLibs[searchDir] = out
	return out, nil
}

func (c *externalImportCache) fallbackDirTreeHash(searchDir string) (Hash256, error) {
	if sum, ok := c.fullTree[searchDir]; ok {
		return sum, nil
	}
	sum, err := computePkgSearchTreeHashWithOptions(searchDir, c.hashOpts())
	if err != nil {
		return Hash256{}, err
	}
	c.fullTree[searchDir] = sum
	return sum, nil
}

func (c *externalImportCache) seedCacheKey(tc Toolchain, seeds []string, localMods map[string]bool) Hash256 {
	sortedSeeds := make([]string, 0, len(seeds))
	seen := make(map[string]struct{}, len(seeds))
	for _, s := range seeds {
		if s == "" || localMods[s] {
			continue
		}
		if _, dup := seen[s]; dup {
			continue
		}
		seen[s] = struct{}{}
		sortedSeeds = append(sortedSeeds, s)
	}
	sort.Strings(sortedSeeds)

	h := sha256.New()
	fsutil.WriteFramed(h, []byte("ext_imports_v2"))
	fsutil.WriteFramed(h, tc.Digest[:])
	fsutil.WriteFramed(h, c.pkgDirsDigest[:])
	fsutil.WriteUint64(h, uint64(len(sortedSeeds)))
	for _, s := range sortedSeeds {
		fsutil.WriteFramed(h, []byte(s))
	}
	var key Hash256
	copy(key[:], h.Sum(nil))
	return key
}

// computeDigest hashes the transitive external module closure starting from seedModules,
// excluding any module listed in localMods (which are hashed via their local export digests).
// Identical closures are memoized within a single PlanCheck call; non-shadowing localMods
// entries share cache entries while any shadowing local module is verified exactly against
// each cached closure's visited and skipped module sets.
func (c *externalImportCache) computeDigest(tc Toolchain, seedModules []string, localMods map[string]bool) (Hash256, error) {
	cacheKey := c.seedCacheKey(tc, seedModules, localMods)
	if entries := c.digestBySeeds[cacheKey]; len(entries) > 0 {
		for i := range entries {
			if entries[i].matches(localMods) {
				return entries[i].digest, nil
			}
		}
	}
	extDigestComputeCounter.Add(1)
	out, entry, err := c.computeDigestUncached(tc, seedModules, localMods)
	if err != nil {
		return Hash256{}, err
	}
	entries := c.digestBySeeds[cacheKey]
	if len(entries) < maxSeedDigestVariants {
		c.digestBySeeds[cacheKey] = append(entries, entry)
	}
	return out, nil
}

func waveWorkerCount(n int, capWorkers int) int {
	if n <= 1 {
		return 1
	}
	w := runtime.GOMAXPROCS(0)
	if w < 1 {
		w = 1
	}
	if w > capWorkers {
		w = capWorkers
	}
	if w > n {
		w = n
	}
	return w
}

func (c *externalImportCache) computeDigestUncached(
	tc Toolchain,
	seedModules []string,
	localMods map[string]bool,
) (Hash256, cachedSeedDigest, error) {
	visited := make(map[string]externalModuleRecord)
	queue := make([]string, 0, len(seedModules))
	queued := make(map[string]bool, len(seedModules))
	var skipped []string
	var skippedSeen map[string]bool
	enqueue := func(m string, fromSeed bool) {
		if m == "" || queued[m] {
			return
		}
		if localMods[m] {
			if !fromSeed {
				if skippedSeen == nil {
					skippedSeen = make(map[string]bool)
				}
				if !skippedSeen[m] {
					skippedSeen[m] = true
					skipped = append(skipped, m)
				}
			}
			return
		}
		queued[m] = true
		queue = append(queue, m)
	}
	for _, s := range seedModules {
		enqueue(s, true)
	}

	usedDirs := make(map[string]bool)
	fallbackDirs := make(map[string]bool)
	recordVisited := func(mod string, rec externalModuleRecord) {
		visited[mod] = rec
		if rec.status != 2 {
			return
		}
		usedDirs[rec.searchDir] = true
		if rec.fallbackFull {
			// Unknown transitive imports may span other package dirs; fail closed on all search dirs.
			for _, pd := range c.pkgDirs {
				fallbackDirs[pd] = true
			}
		}
		for _, imp := range rec.imports {
			enqueue(imp, false)
		}
	}
	type pendingWaveMod struct {
		mod string
		loc locatedExternalModule
	}
	for len(queue) > 0 {
		wave := queue
		queue = nil
		var uncached []string
		for _, mod := range wave {
			if rec, cached := c.mods[mod]; cached {
				recordVisited(mod, rec)
				continue
			}
			uncached = append(uncached, mod)
		}
		if len(uncached) == 0 {
			continue
		}

		// Phase 1: locate all uncached modules in this wave (parallelized for large waves).
		located := make([]locatedExternalModule, len(uncached))
		locErrs := make([]error, len(uncached))
		locWorkers := 1
		if len(uncached) >= 8 {
			locWorkers = waveWorkerCount(len(uncached), 8)
		}
		if locWorkers <= 1 {
			for i, mod := range uncached {
				loc, err := c.locateModule(mod)
				if err != nil {
					return Hash256{}, cachedSeedDigest{}, err
				}
				located[i] = loc
			}
		} else {
			var cursor atomic.Int64
			var failed atomic.Bool
			var wg sync.WaitGroup
			wg.Add(locWorkers)
			for w := 0; w < locWorkers; w++ {
				go func() {
					defer wg.Done()
					for {
						if failed.Load() {
							return
						}
						idx := int(cursor.Add(1) - 1)
						if idx >= len(uncached) {
							return
						}
						loc, err := c.locateModule(uncached[idx])
						if err != nil {
							locErrs[idx] = err
							failed.Store(true)
							return
						}
						located[idx] = loc
					}
				}()
			}
			wg.Wait()
			for i := range uncached {
				if locErrs[i] != nil {
					return Hash256{}, cachedSeedDigest{}, locErrs[i]
				}
			}
		}

		pending := make([]pendingWaveMod, len(uncached))
		var prefetchPaths []string
		needPrefetch := !c.noCache && c.digestCache != nil
		for i, mod := range uncached {
			loc := located[i]
			pending[i] = pendingWaveMod{mod: mod, loc: loc}
			if needPrefetch && loc.status == 2 {
				for _, lp := range loc.parts {
					prefetchPaths = append(prefetchPaths, lp.path)
				}
			}
		}
		if len(prefetchPaths) > 0 {
			c.digestCache.PrefetchPaths(prefetchPaths)
		}

		// Phase 2: resolve (hash artifacts + decode `.olean` imports) in parallel across wave.
		resolved := make([]externalModuleRecord, len(pending))
		resErrs := make([]error, len(pending))
		var extIndices []int
		for i, pm := range pending {
			if pm.loc.status != 2 {
				resolved[i] = externalModuleRecord{status: pm.loc.status}
			} else {
				extIndices = append(extIndices, i)
			}
		}
		resWorkers := waveWorkerCount(len(extIndices), 16)
		if resWorkers <= 1 {
			for _, idx := range extIndices {
				pm := pending[idx]
				rec, err := c.resolveLocatedModulePure(pm.mod, pm.loc)
				if err != nil {
					resErrs[idx] = err
					break
				}
				resolved[idx] = rec
			}
		} else {
			var cursor atomic.Int64
			var failed atomic.Bool
			var wg sync.WaitGroup
			wg.Add(resWorkers)
			for w := 0; w < resWorkers; w++ {
				go func() {
					defer wg.Done()
					for {
						if failed.Load() {
							return
						}
						pos := int(cursor.Add(1) - 1)
						if pos >= len(extIndices) {
							return
						}
						idx := extIndices[pos]
						pm := pending[idx]
						rec, err := c.resolveLocatedModulePure(pm.mod, pm.loc)
						if err != nil {
							resErrs[idx] = err
							failed.Store(true)
							return
						}
						resolved[idx] = rec
					}
				}()
			}
			wg.Wait()
		}

		for i, pm := range pending {
			if resErrs[i] != nil {
				return Hash256{}, cachedSeedDigest{}, resErrs[i]
			}
			c.mods[pm.mod] = resolved[i]
			recordVisited(pm.mod, resolved[i])
		}
	}

	names := make([]string, 0, len(visited))
	visitedSet := make(map[string]struct{}, len(visited))
	visitedRoots := make(map[string]bool, 8)
	for m := range visited {
		names = append(names, m)
		visitedSet[m] = struct{}{}
		visitedRoots[moduleFirstSegment(m)] = true
	}
	sort.Strings(names)

	h := sha256.New()
	fsutil.WriteFramed(h, []byte("LFEXTMOD1"))
	fsutil.WriteFramed(h, tc.Digest[:])
	fsutil.WriteUint64(h, uint64(len(names)))
	for _, m := range names {
		rec := visited[m]
		fsutil.WriteFramed(h, []byte(m))
		_, _ = h.Write([]byte{rec.status})
		if rec.status == 2 {
			fsutil.WriteUint64(h, uint64(len(rec.parts)))
			for _, p := range rec.parts {
				fsutil.WriteFramed(h, []byte(p.suffix))
				fsutil.WriteFramed(h, p.sum[:])
			}
		}
	}

	// Include adjacent native shared libraries for every package search dir actually touched
	// (sorted by content/filename independent of absolute checkout path for cross-worktree sharing).
	var natEntries []externalPartHash
	for sd := range usedDirs {
		libs, err := c.nativeLibHashes(sd)
		if err != nil {
			return Hash256{}, cachedSeedDigest{}, err
		}
		natEntries = append(natEntries, libs...)
	}
	sort.Slice(natEntries, func(i, j int) bool {
		if natEntries[i].suffix != natEntries[j].suffix {
			return natEntries[i].suffix < natEntries[j].suffix
		}
		return bytes.Compare(natEntries[i].sum[:], natEntries[j].sum[:]) < 0
	})
	fsutil.WriteUint64(h, uint64(len(natEntries)))
	for _, nl := range natEntries {
		fsutil.WriteFramed(h, []byte(nl.suffix))
		fsutil.WriteFramed(h, nl.sum[:])
	}

	// Fail closed for any touched package whose `.olean` header could not be decoded.
	var fbSums []Hash256
	for sd := range fallbackDirs {
		sum, err := c.fallbackDirTreeHash(sd)
		if err != nil {
			return Hash256{}, cachedSeedDigest{}, err
		}
		fbSums = append(fbSums, sum)
	}
	sort.Slice(fbSums, func(i, j int) bool {
		return bytes.Compare(fbSums[i][:], fbSums[j][:]) < 0
	})
	fsutil.WriteUint64(h, uint64(len(fbSums)))
	for _, s := range fbSums {
		fsutil.WriteFramed(h, s[:])
	}

	var out Hash256
	copy(out[:], h.Sum(nil))
	entry := cachedSeedDigest{
		digest:       out,
		skipped:      skipped,
		visited:      visitedSet,
		visitedRoots: visitedRoots,
	}
	return out, entry, nil
}

// ComputeModuleExternalEnvDigestWithCache computes the strict per-module
// external import digest covering only the external `.olean*`/`.ir*` modules
// transitively imported by seedModules across pkgDirs, using optional persistent
// digest and `.olean` import caches. When noCache is true, caches (including
// in-memory maps) are bypassed.
func ComputeModuleExternalEnvDigestWithCache(
	tc Toolchain,
	pkgDirs []ReadOnlySearchDir,
	seedModules []string,
	localMods map[string]bool,
	digestCache fsutil.FileDigestCache,
	oleanCache OleanImportsCache,
	noCache bool,
) (Hash256, error) {
	cache := newExternalImportCache(tc, pkgDirs, digestCache, oleanCache, noCache)
	return cache.computeDigest(tc, seedModules, localMods)
}

func collectExternalSeedsForModule(pm *PlannedModule, nodes map[string]*PlannedModule, modLocal map[string]bool) []string {
	var seeds []string
	needInit := false
	seen := make(map[string]struct{}, 16)
	hasLocal := len(modLocal) > 0
	addHdr := func(hdr ParsedHeader) {
		if !hdr.Prelude && !needInit {
			needInit = true
			seeds = append(seeds, "Init")
		}
		for _, imp := range hdr.Imports {
			m := imp.Module
			if m == "" {
				continue
			}
			if m == "Init" {
				if !needInit && (!hasLocal || !modLocal[m]) {
					needInit = true
					seeds = append(seeds, "Init")
				}
				continue
			}
			if hasLocal && modLocal[m] {
				continue
			}
			if _, ok := seen[m]; ok {
				continue
			}
			seen[m] = struct{}{}
			seeds = append(seeds, m)
		}
	}
	addHdr(pm.Header)
	for _, td := range pm.TransitiveDeps {
		if dep, ok := nodes[td]; ok {
			addHdr(dep.Header)
		}
	}
	return seeds
}
