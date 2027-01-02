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
	"slices"
	"sort"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/leanlex"
)

const (
	oleanMagicPrefix            = "olean"
	oleanFixedHeaderSize        = 88                                             // 5 magic + 1 ver + 1 flags + 33 lean ver + 40 git hash + 8 baseAddr
	oleanV2HeaderSize           = oleanFixedHeaderSize + 8                       // 96: fixed header + rootPtr
	oleanV4DataOffset           = oleanFixedHeaderSize + 8                       // 96: fixed header + data_size
	oleanV4ObjectsOffset        = oleanV4DataOffset + 8                          // 104: data offset + rootPtr
	oleanV4EmptyTrailerSize     = 8                                              // 4 num_closure_offsets + 4 num_libs (both 0)
	oleanV4MinFileSize          = oleanV4ObjectsOffset + oleanV4EmptyTrailerSize // 112
	oleanVersion2               = 2
	oleanVersion4               = 4
	oleanVersion5               = 5
	oleanTagArray               = 246
	oleanTagString              = 249
	oleanMaxImports             = 65536
	oleanMaxNameDepth           = 64
	oleanMaxStringBytes         = 4096
	oleanPageSize               = 32 * 1024
	oleanMaxPages               = 4
	maxOleanImportsCacheEntries = 65_536
)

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
// Lean 4 `.olean` (v2/v4/v5) import headers keyed by (clean path, StrictFileStamp).
// The boolean field/parameter reports whether binary `.olean` imports were
// decoded (true) versus a non-`.olean` file such as a synthetic stub (false).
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

// readOleanImports reads direct module imports from a Lean 4 `.olean` (v2 or
// empty-trailer v4/v5) file using bounded random-access reads (without loading the
// full file into memory).
//
// Return values:
//   - (imports, true, nil): file is a valid supported Lean 4 `.olean` and imports were decoded.
//   - (nil, false, nil): file does not carry the `olean` magic header (e.g. a synthetic stub).
//   - (nil, false, err): file starts with `olean` magic but cannot be decoded safely, or I/O failed.
func readOleanImports(path string) ([]string, bool, error) {
	imps, isOlean, _, err := readOleanImportsWithStat(path)
	return imps, isOlean, err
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

	page0 := make([]byte, min(fileSize, int64(oleanPageSize)))
	n, readErr := f.ReadAt(page0, 0)
	if readErr != nil && !errors.Is(readErr, io.EOF) {
		return nil, false, nil, readErr
	}
	if n < len(oleanMagicPrefix) {
		if readErr == nil || errors.Is(readErr, io.EOF) {
			readErr = io.ErrUnexpectedEOF
		}
		return nil, false, nil, readErr
	}
	if !bytes.Equal(page0[:len(oleanMagicPrefix)], []byte(oleanMagicPrefix)) {
		postSt, _ := f.Stat()
		return nil, false, postSt, nil
	}
	if fileSize < int64(len(oleanMagicPrefix)+1) {
		return nil, false, nil, fmt.Errorf("%w: %s too short (%d bytes)", errUnsupportedOlean, path, fileSize)
	}
	if n < len(oleanMagicPrefix)+1 {
		if readErr == nil || errors.Is(readErr, io.EOF) {
			readErr = io.ErrUnexpectedEOF
		}
		return nil, false, nil, readErr
	}

	var (
		baseAddr     uint64
		rootPtr      uint64
		dataStart    uint64
		dataEnd      uint64
		hasV4Trailer bool
	)
	switch page0[5] {
	case oleanVersion2:
		if fileSize < oleanV2HeaderSize {
			return nil, false, nil, fmt.Errorf("%w: %s too short (%d bytes)", errUnsupportedOlean, path, fileSize)
		}
		if n < oleanV2HeaderSize {
			if readErr == nil || errors.Is(readErr, io.EOF) {
				readErr = io.ErrUnexpectedEOF
			}
			return nil, false, nil, readErr
		}
		baseAddr = binary.LittleEndian.Uint64(page0[80:88])
		rootPtr = binary.LittleEndian.Uint64(page0[88:96])
		dataStart = oleanV2HeaderSize
		dataEnd = uint64(fileSize)

	case oleanVersion4, oleanVersion5:
		if fileSize < oleanV4MinFileSize {
			return nil, false, nil, fmt.Errorf("%w: %s too short for v%d (%d bytes)", errUnsupportedOlean, path, page0[5], fileSize)
		}
		if n < oleanV4MinFileSize {
			if readErr == nil || errors.Is(readErr, io.EOF) {
				readErr = io.ErrUnexpectedEOF
			}
			return nil, false, nil, readErr
		}
		baseAddr = binary.LittleEndian.Uint64(page0[80:88])
		dataSize := binary.LittleEndian.Uint64(page0[88:96])
		expectedDataSize := uint64(fileSize) - oleanV4DataOffset - oleanV4EmptyTrailerSize
		if dataSize != expectedDataSize {
			return nil, false, nil, fmt.Errorf("%w: %s v%d data_size %d does not match empty-trailer layout (expected %d)", errUnsupportedOlean, path, page0[5], dataSize, expectedDataSize)
		}
		rootPtr = binary.LittleEndian.Uint64(page0[96:104])
		dataStart = oleanV4ObjectsOffset
		dataEnd = oleanV4DataOffset + dataSize
		hasV4Trailer = true

	default:
		return nil, false, nil, fmt.Errorf("%w: %s has version %d (expected %d, %d, or %d)", errUnsupportedOlean, path, page0[5], oleanVersion2, oleanVersion4, oleanVersion5)
	}

	r := oleanRegionReader{
		ra:        f,
		baseAddr:  baseAddr,
		fileSize:  uint64(fileSize),
		dataStart: dataStart,
		dataEnd:   dataEnd,
		clock:     1,
	}
	r.pages[0] = oleanPage{off: 0, data: page0[:n], used: 1}
	if hasV4Trailer {
		var trailer [oleanV4EmptyTrailerSize]byte
		if err := r.readAtOffset(int64(dataEnd), trailer[:]); err != nil {
			return nil, false, nil, err
		}
		numClosures := binary.LittleEndian.Uint32(trailer[0:4])
		numLibs := binary.LittleEndian.Uint32(trailer[4:8])
		if numClosures != 0 || numLibs != 0 {
			return nil, false, nil, fmt.Errorf("%w: %s has unsupported v%d trailer (closures=%d libs=%d)", errUnsupportedOlean, path, page0[5], numClosures, numLibs)
		}
	}
	imports, err := r.decodeModuleImports(rootPtr)
	if err != nil {
		return nil, false, nil, fmt.Errorf("%w: %s: %v", errUnsupportedOlean, path, err)
	}
	postSt, _ := f.Stat()
	return imports, true, postSt, nil
}

type oleanPage struct {
	off  int64
	data []byte
	used uint64
}

type oleanNameEntry struct {
	formatted string
	height    uint8
}

type oleanRegionReader struct {
	ra        io.ReaderAt
	baseAddr  uint64
	fileSize  uint64
	dataStart uint64
	dataEnd   uint64
	pages     [oleanMaxPages]oleanPage
	clock     uint64
	nameMemo  map[uint64]oleanNameEntry
}

func (r *oleanRegionReader) ptrOffset(ptr uint64, need uint64) (int64, error) {
	if ptr&1 != 0 {
		return 0, errors.New("unexpected scalar pointer")
	}
	if ptr < r.baseAddr {
		return 0, fmt.Errorf("pointer 0x%x below base 0x%x", ptr, r.baseAddr)
	}
	off := ptr - r.baseAddr
	dataEnd := r.dataEnd
	if dataEnd == 0 {
		dataEnd = r.fileSize
	}
	if off < r.dataStart || off >= dataEnd || need > dataEnd-off {
		return 0, fmt.Errorf("pointer offset %d (+%d) out of range [%d, %d)", off, need, r.dataStart, dataEnd)
	}
	return int64(off), nil
}

func (r *oleanRegionReader) loadPage(pageOff int64) (*oleanPage, error) {
	evict := 0
	for i := range r.pages {
		p := &r.pages[i]
		if len(p.data) > 0 && p.off == pageOff {
			r.clock++
			p.used = r.clock
			return p, nil
		}
		if len(p.data) == 0 {
			evict = i
		} else if len(r.pages[evict].data) > 0 && p.used < r.pages[evict].used {
			evict = i
		}
	}
	rem := int64(r.fileSize) - pageOff
	if rem <= 0 {
		return nil, io.ErrUnexpectedEOF
	}
	want := int(min(rem, int64(oleanPageSize)))
	p := &r.pages[evict]
	buf := p.data
	p.data = buf[:0]
	if cap(buf) < want {
		buf = make([]byte, want)
	} else {
		buf = buf[:want]
	}
	n, err := r.ra.ReadAt(buf, pageOff)
	if err != nil && !errors.Is(err, io.EOF) {
		return nil, err
	}
	if n == 0 {
		return nil, io.ErrUnexpectedEOF
	}
	r.clock++
	p.off = pageOff
	p.data = buf[:n]
	p.used = r.clock
	return p, nil
}

func (r *oleanRegionReader) readAtOffset(off int64, dst []byte) error {
	for len(dst) > 0 {
		pageOff := off &^ (oleanPageSize - 1)
		p, err := r.loadPage(pageOff)
		if err != nil {
			return err
		}
		rel := int(off - pageOff)
		if rel >= len(p.data) {
			return io.ErrUnexpectedEOF
		}
		n := copy(dst, p.data[rel:])
		dst = dst[n:]
		off += int64(n)
	}
	return nil
}

func (r *oleanRegionReader) readObjHeader(ptr uint64) (numObjs uint8, tag uint8, err error) {
	hdr, err := r.readU64At(ptr, 0)
	if err != nil {
		return 0, 0, err
	}
	return uint8(hdr >> 48), uint8(hdr >> 56), nil
}

func (r *oleanRegionReader) readU64At(ptr uint64, delta uint64) (uint64, error) {
	if ptr > ^uint64(0)-delta {
		return 0, errors.New("pointer arithmetic overflow")
	}
	off, err := r.ptrOffset(ptr+delta, 8)
	if err != nil {
		return 0, err
	}
	var buf [8]byte
	if err := r.readAtOffset(off, buf[:]); err != nil {
		return 0, err
	}
	return binary.LittleEndian.Uint64(buf[:]), nil
}

// readStringBytes returns the UTF-8 payload of a lean_string_object. The returned
// slice may alias a cached page buffer and must be consumed before any further reader calls.
func (r *oleanRegionReader) readStringBytes(ptr uint64) ([]byte, error) {
	_, tag, err := r.readObjHeader(ptr)
	if err != nil {
		return nil, err
	}
	if tag != oleanTagString {
		return nil, fmt.Errorf("expected string tag %d, got %d", oleanTagString, tag)
	}
	// lean_string_object: 8-byte header + size (u64) + capacity (u64) + length (u64) + NUL-terminated UTF-8 bytes.
	sz, err := r.readU64At(ptr, 8)
	if err != nil {
		return nil, err
	}
	if sz == 0 || sz > oleanMaxStringBytes {
		return nil, fmt.Errorf("invalid string size %d", sz)
	}
	n := sz - 1
	if n == 0 {
		return nil, nil
	}
	if ptr > ^uint64(0)-32 {
		return nil, errors.New("string payload pointer overflow")
	}
	off, err := r.ptrOffset(ptr+32, n)
	if err != nil {
		return nil, err
	}
	pageOff := off &^ (oleanPageSize - 1)
	if rel := int(off - pageOff); rel+int(n) <= oleanPageSize {
		p, err := r.loadPage(pageOff)
		if err != nil {
			return nil, err
		}
		if rel+int(n) > len(p.data) {
			return nil, io.ErrUnexpectedEOF
		}
		return p.data[rel : rel+int(n)], nil
	}
	raw := make([]byte, n)
	if err := r.readAtOffset(off, raw); err != nil {
		return nil, err
	}
	return raw, nil
}

func joinNameSegment(prefix oleanNameEntry, part []byte) oleanNameEntry {
	needsFmt := false
	for _, b := range part {
		if b == '.' || b <= ' ' || b >= 0x80 {
			needsFmt = true
			break
		}
	}
	if prefix.height == 0 {
		s := string(part)
		if needsFmt {
			s = leanlex.FormatModuleSegments([]string{s})
		}
		return oleanNameEntry{formatted: s, height: 1}
	}
	var b strings.Builder
	b.Grow(len(prefix.formatted) + 1 + len(part))
	b.WriteString(prefix.formatted)
	b.WriteByte('.')
	if needsFmt {
		b.WriteString(leanlex.FormatModuleSegments([]string{string(part)}))
	} else {
		b.Write(part)
	}
	return oleanNameEntry{formatted: b.String(), height: prefix.height + 1}
}

func (r *oleanRegionReader) readName(ptr uint64, depth int) (oleanNameEntry, error) {
	if depth > oleanMaxNameDepth {
		return oleanNameEntry{}, errors.New("name depth exceeds limit")
	}
	if ptr&1 != 0 {
		if ptr>>1 == 0 {
			return oleanNameEntry{}, nil // Name.anonymous
		}
		return oleanNameEntry{}, fmt.Errorf("unexpected scalar name value %d", ptr>>1)
	}
	if entry, ok := r.nameMemo[ptr]; ok {
		if depth+int(entry.height) > oleanMaxNameDepth {
			return oleanNameEntry{}, errors.New("name depth exceeds limit")
		}
		return entry, nil
	}
	numObjs, tag, err := r.readObjHeader(ptr)
	if err != nil {
		return oleanNameEntry{}, err
	}
	var entry oleanNameEntry
	switch tag {
	case 1, 2: // Name.str (pre : Name) (s : String) | Name.num (pre : Name) (i : Nat)
		if numObjs < 2 {
			kind := "Name.str"
			if tag == 2 {
				kind = "Name.num"
			}
			return oleanNameEntry{}, fmt.Errorf("%s expects >=2 obj fields, got %d", kind, numObjs)
		}
		pre, err := r.readU64At(ptr, 8)
		if err != nil {
			return oleanNameEntry{}, err
		}
		arg, err := r.readU64At(ptr, 16)
		if err != nil {
			return oleanNameEntry{}, err
		}
		if tag == 2 && arg&1 == 0 {
			return oleanNameEntry{}, errors.New("non-scalar Name.num component unsupported")
		}
		prefix, err := r.readName(pre, depth+1)
		if err != nil {
			return oleanNameEntry{}, err
		}
		var part []byte
		var numBuf [20]byte
		if tag == 1 {
			part, err = r.readStringBytes(arg)
			if err != nil {
				return oleanNameEntry{}, err
			}
		} else {
			part = strconv.AppendUint(numBuf[:0], arg>>1, 10)
		}
		entry = joinNameSegment(prefix, part)
	default:
		return oleanNameEntry{}, fmt.Errorf("unexpected Name tag %d", tag)
	}
	if r.nameMemo == nil {
		r.nameMemo = make(map[uint64]oleanNameEntry, 32)
	}
	r.nameMemo[ptr] = entry
	return entry, nil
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
	rawOff, err := r.ptrOffset(arrPtr+24, sz*8)
	if err != nil {
		return nil, err
	}
	var stackPtrs [64 * 8]byte
	var rawPtrs []byte
	if sz <= 64 {
		rawPtrs = stackPtrs[:sz*8]
	} else {
		rawPtrs = make([]byte, sz*8)
	}
	if err := r.readAtOffset(rawOff, rawPtrs); err != nil {
		return nil, err
	}
	r.nameMemo = make(map[uint64]oleanNameEntry, min(int(sz)*2, 1024))
	out := make([]string, 0, sz)
	seen := make(map[string]bool, sz)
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
		name, err := r.readName(modNamePtr, 0)
		if err != nil {
			return nil, err
		}
		if name.height == 0 {
			continue
		}
		if !seen[name.formatted] {
			seen[name.formatted] = true
			out = append(out, name.formatted)
		}
	}
	return out, nil
}

type externalPartHash struct {
	suffix string
	sum    Hash256
}

type externalModuleNode struct {
	id           int
	name         string
	status       uint8 // 0=missing, 1=sysroot, 2=external pkg
	searchDirIdx int   // index into c.pkgDirs, or -1 if status != 2
	imports      []string
	deps         []*externalModuleNode
	depsResolved bool
	frame        []byte
	maxMTime     time.Time
	fallbackFull bool
}

func encodeExternalModuleFrame(mod string, status uint8, parts []locatedExternalPart, sums []Hash256) []byte {
	size := 8 + len(mod) + 1
	if status == 2 {
		size += 8
		for _, lp := range parts {
			size += 8 + len(lp.suffix) + 8 + len(Hash256{})
		}
	}
	buf := make([]byte, 0, size)
	buf = binary.BigEndian.AppendUint64(buf, uint64(len(mod)))
	buf = append(buf, mod...)
	buf = append(buf, status)
	if status == 2 {
		buf = binary.BigEndian.AppendUint64(buf, uint64(len(parts)))
		for i, lp := range parts {
			buf = binary.BigEndian.AppendUint64(buf, uint64(len(lp.suffix)))
			buf = append(buf, lp.suffix...)
			buf = binary.BigEndian.AppendUint64(buf, uint64(len(sums[i])))
			buf = append(buf, sums[i][:]...)
		}
	}
	return buf
}

type externalNatLibsRecord struct {
	parts    []externalPartHash
	maxMTime time.Time
}

type externalFullTreeRecord struct {
	sum      Hash256
	maxMTime time.Time
}

type externalDigestResult struct {
	sum      Hash256
	maxMTime time.Time
}

type externalImportCache struct {
	pkgDirs         []string
	pkgDirRoots     []map[string]struct{}
	pkgDirRootsInit bool
	sysLibDir       string
	digestCache   fsutil.FileDigestCache
	oleanCache    OleanImportsCache
	noCache       bool
	skipPartMTime bool
	mods          map[string]*externalModuleNode
	byID          []*externalModuleNode
	ordered       []*externalModuleNode
	orderedSorted int
	visitBits     []uint64
	visitedNodes  []*externalModuleNode
	dfsStack      []*externalModuleNode
	natLibs       map[string]externalNatLibsRecord
	fullTree      map[string]externalFullTreeRecord
	digestBySeeds map[Hash256]externalDigestResult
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
	return &externalImportCache{
		pkgDirs:       cleanDirs,
		sysLibDir:     filepath.Clean(string(tc.Sysroot.LibLeanDir())),
		digestCache:   digestCache,
		oleanCache:    oleanCache,
		noCache:       noCache,
		mods:          make(map[string]*externalModuleNode),
		natLibs:       make(map[string]externalNatLibsRecord),
		fullTree:      make(map[string]externalFullTreeRecord),
		digestBySeeds: make(map[Hash256]externalDigestResult),
	}
}

func (c *externalImportCache) hashOpts() fsutil.HashOptions {
	if c.noCache {
		return fsutil.HashOptions{NoCache: true}
	}
	return fsutil.HashOptions{Cache: c.digestCache}
}

func candidateSourceRoots(searchDir string) []string {
	if filepath.Base(searchDir) == "lean" &&
		filepath.Base(filepath.Dir(searchDir)) == "lib" &&
		filepath.Base(filepath.Dir(filepath.Dir(searchDir))) == "build" &&
		filepath.Base(filepath.Dir(filepath.Dir(filepath.Dir(searchDir)))) == ".lake" {
		pkgRoot := filepath.Dir(filepath.Dir(filepath.Dir(filepath.Dir(searchDir))))
		return []string{pkgRoot, filepath.Join(pkgRoot, "src")}
	}
	return nil
}

func (c *externalImportCache) scanSiblingLeanImports(searchDir, mod string) ([]string, bool) {
	segs := leanlex.SplitModuleSegments(mod)
	if !hasSafeModuleSegments(segs) {
		return nil, false
	}
	for _, root := range candidateSourceRoots(searchDir) {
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
	status       uint8 // 0=missing, 1=sysroot, 2=external pkg
	searchDir    string
	searchDirIdx int // index into c.pkgDirs, or -1 if status != 2
	baseOlean    string
	baseInfo     os.FileInfo
	parts        []locatedExternalPart
}

func (c *externalImportCache) ensurePkgDirRoots() {
	if c.pkgDirRootsInit {
		return
	}
	c.pkgDirRootsInit = true
	if len(c.pkgDirs) <= 1 || c.noCache || runtime.GOOS != "linux" {
		return
	}
	roots := make([]map[string]struct{}, len(c.pkgDirs))
	for idx, sd := range c.pkgDirs {
		if _, pErr := os.Stat(filepath.Join(sd, ".lean-fast-root-probe")); pErr != nil && !errors.Is(pErr, os.ErrNotExist) {
			continue
		}
		f, err := os.Open(sd)
		if err != nil {
			continue
		}
		names, rErr := f.Readdirnames(-1)
		_ = f.Close()
		if rErr != nil {
			continue
		}
		m := make(map[string]struct{}, len(names))
		for _, n := range names {
			m[n] = struct{}{}
		}
		roots[idx] = m
	}
	c.pkgDirRoots = roots
}

func (c *externalImportCache) locateModule(mod string) (locatedExternalModule, error) {
	c.ensurePkgDirRoots()
	segs := leanlex.SplitModuleSegments(mod)
	if !hasSafeModuleSegments(segs) {
		return locatedExternalModule{status: 0, searchDirIdx: -1}, nil
	}
	relStem := filepath.Join(segs...)
	rootKey := segs[0]
	if len(segs) == 1 {
		rootKey += ".olean"
	}

	for idx, sd := range c.pkgDirs {
		if idx < len(c.pkgDirRoots) && c.pkgDirRoots[idx] != nil {
			if _, ok := c.pkgDirRoots[idx][rootKey]; !ok {
				continue
			}
		}
		stem := filepath.Join(sd, relStem)
		baseOlean := stem + ".olean"
		st, err := os.Stat(baseOlean)
		if err != nil {
			if errors.Is(err, os.ErrNotExist) {
				continue
			}
			return locatedExternalModule{}, fmt.Errorf("stat external module %s (%s): %w", mod, baseOlean, err)
		}
		if st.IsDir() {
			continue
		}

		parts := make([]locatedExternalPart, 0, len(externalArtifactSuffixes))
		for _, sfx := range externalArtifactSuffixes {
			p := stem + sfx
			var fi os.FileInfo
			if sfx == ".olean" {
				fi = st
			} else {
				var serr error
				fi, serr = os.Stat(p)
				if serr != nil {
					if errors.Is(serr, os.ErrNotExist) {
						continue
					}
					return locatedExternalModule{}, fmt.Errorf("stat external artifact %s: %w", p, serr)
				}
				if fi.IsDir() {
					continue
				}
			}
			parts = append(parts, locatedExternalPart{suffix: sfx, path: p, info: fi})
		}
		return locatedExternalModule{
			status:       2,
			searchDir:    sd,
			searchDirIdx: idx,
			baseOlean:    baseOlean,
			baseInfo:     st,
			parts:        parts,
		}, nil
	}

	if c.sysLibDir != "" {
		sysOlean := filepath.Join(c.sysLibDir, relStem) + ".olean"
		if st, err := os.Stat(sysOlean); err == nil && !st.IsDir() {
			return locatedExternalModule{status: 1, searchDirIdx: -1}, nil
		}
	}

	return locatedExternalModule{status: 0, searchDirIdx: -1}, nil
}

func (c *externalImportCache) decodeLocatedModuleImports(mod string, loc locatedExternalModule) ([]string, bool) {
	imps, isOleanV2, oErr := readOleanImportsWithCache(loc.baseOlean, loc.baseInfo, c.oleanCache, c.noCache)
	switch {
	case oErr == nil && isOleanV2:
		return imps, false
	case oErr == nil && !isOleanV2:
		if srcImps, ok := c.scanSiblingLeanImports(loc.searchDir, mod); ok {
			return srcImps, false
		}
		return nil, false
	default:
		srcImps, _ := c.scanSiblingLeanImports(loc.searchDir, mod)
		return srcImps, true
	}
}

func (c *externalImportCache) nativeLibHashes(searchDir string) ([]externalPartHash, time.Time, error) {
	if cached, ok := c.natLibs[searchDir]; ok {
		return cached.parts, cached.maxMTime, nil
	}
	parentLib := filepath.Dir(searchDir)
	if filepath.Base(searchDir) != "lean" || filepath.Base(parentLib) != "lib" {
		c.natLibs[searchDir] = externalNatLibsRecord{}
		return nil, time.Time{}, nil
	}
	ents, err := os.ReadDir(parentLib)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			c.natLibs[searchDir] = externalNatLibsRecord{}
			return nil, time.Time{}, nil
		}
		return nil, time.Time{}, err
	}
	sort.Slice(ents, func(i, j int) bool { return ents[i].Name() < ents[j].Name() })
	type natFile struct {
		name string
		path string
		info os.FileInfo
	}
	var libs []natFile
	var maxMTime time.Time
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
			return nil, time.Time{}, sErr
		}
		if st.IsDir() {
			continue
		}
		mt := st.ModTime()
		if !c.skipPartMTime {
			mt = donorPartFreshMTime(p, st)
		}
		if mt.After(maxMTime) {
			maxMTime = mt
		}
		libs = append(libs, natFile{name: name, path: p, info: st})
	}
	if len(libs) == 0 {
		c.natLibs[searchDir] = externalNatLibsRecord{}
		return nil, time.Time{}, nil
	}
	if !c.noCache && c.digestCache != nil {
		paths := make([]string, len(libs))
		for i, lf := range libs {
			paths[i] = lf.path
		}
		c.digestCache.PrefetchPaths(paths)
	}
	files := make([]fsutil.FileToHash, len(libs))
	for i, lf := range libs {
		files[i] = fsutil.FileToHash{Path: lf.path, Info: lf.info}
	}
	sums, err := fsutil.StrictHashFilesWithOptions(files, c.hashOpts())
	if err != nil {
		return nil, time.Time{}, err
	}
	out := make([]externalPartHash, len(libs))
	for i, lf := range libs {
		out[i] = externalPartHash{suffix: lf.name, sum: sums[i]}
	}
	c.natLibs[searchDir] = externalNatLibsRecord{parts: out, maxMTime: maxMTime}
	return out, maxMTime, nil
}

func (c *externalImportCache) fallbackDirTreeHash(searchDir string) (Hash256, time.Time, error) {
	if cached, ok := c.fullTree[searchDir]; ok {
		return cached.sum, cached.maxMTime, nil
	}
	sum, maxMTime, err := computePkgSearchTreeHashAndMTime(searchDir, c.hashOpts())
	if err != nil {
		return Hash256{}, time.Time{}, err
	}
	c.fullTree[searchDir] = externalFullTreeRecord{sum: sum, maxMTime: maxMTime}
	return sum, maxMTime, nil
}

func (c *externalImportCache) seedCacheKey(tc Toolchain, seeds []string, localMods map[string]bool) (Hash256, bool) {
	sortedSeeds := make([]string, 0, len(seeds))
	for _, s := range seeds {
		if s == "" {
			continue
		}
		if localMods[s] {
			return Hash256{}, false
		}
		sortedSeeds = append(sortedSeeds, s)
	}
	slices.Sort(sortedSeeds)
	sortedSeeds = slices.Compact(sortedSeeds)

	h := sha256.New()
	fsutil.WriteFramed(h, []byte("ext_imports_v1"))
	fsutil.WriteFramed(h, tc.Digest[:])
	fsutil.WriteUint64(h, uint64(len(sortedSeeds)))
	for _, s := range sortedSeeds {
		fsutil.WriteFramed(h, []byte(s))
	}
	var key Hash256
	copy(key[:], h.Sum(nil))
	return key, true
}

func (c *externalImportCache) hasLocalCollision(localMods map[string]bool) bool {
	if len(localMods) == 0 || len(c.mods) == 0 {
		return false
	}
	if len(localMods) <= len(c.mods) {
		for m, isLocal := range localMods {
			if isLocal {
				if _, resolved := c.mods[m]; resolved {
					return true
				}
			}
		}
		return false
	}
	for m := range c.mods {
		if localMods[m] {
			return true
		}
	}
	return false
}

// computeDigest hashes the transitive external module closure starting from seedModules,
// excluding any module listed in localMods (which are hashed via their local export digests).
// Identical unrestricted closures are memoized within a single PlanCheck call.
func (c *externalImportCache) computeDigest(tc Toolchain, seedModules []string, localMods map[string]bool) (Hash256, error) {
	sum, _, err := c.computeDigestWithMTime(tc, seedModules, localMods)
	return sum, err
}

func (c *externalImportCache) ensureOrderedSorted() {
	if c.orderedSorted >= len(c.ordered) {
		return
	}
	if c.orderedSorted == 0 {
		slices.SortFunc(c.ordered, func(a, b *externalModuleNode) int {
			return strings.Compare(a.name, b.name)
		})
		c.orderedSorted = len(c.ordered)
		return
	}
	tail := c.ordered[c.orderedSorted:]
	slices.SortFunc(tail, func(a, b *externalModuleNode) int {
		return strings.Compare(a.name, b.name)
	})
	newNodes := append([]*externalModuleNode(nil), tail...)
	i, j, k := c.orderedSorted-1, len(newNodes)-1, len(c.ordered)-1
	for j >= 0 {
		if i >= 0 && c.ordered[i].name > newNodes[j].name {
			c.ordered[k] = c.ordered[i]
			i--
		} else {
			c.ordered[k] = newNodes[j]
			j--
		}
		k--
	}
	c.orderedSorted = len(c.ordered)
}

func (c *externalImportCache) computeDigestWithMTime(tc Toolchain, seedModules []string, localMods map[string]bool) (Hash256, time.Time, error) {
	out, maxMTime, _, err := c.computeDigestWithMTimeChecked(tc, seedModules, localMods, c.hasLocalCollision(localMods))
	return out, maxMTime, err
}

func (c *externalImportCache) computeDigestWithMTimeChecked(
	tc Toolchain,
	seedModules []string,
	localMods map[string]bool,
	localCollision bool,
) (Hash256, time.Time, bool, error) {
	cacheKey, cacheable := c.seedCacheKey(tc, seedModules, localMods)
	if cacheable && !localCollision {
		if res, hit := c.digestBySeeds[cacheKey]; hit {
			return res.sum, res.maxMTime, false, nil
		}
	}
	extDigestComputeCounter.Add(1)
	out, maxMTime, stoppedByLocal, err := c.computeDigestUncached(tc, seedModules, localMods, localCollision)
	if err != nil {
		return Hash256{}, time.Time{}, stoppedByLocal, err
	}
	if cacheable && !stoppedByLocal {
		c.digestBySeeds[cacheKey] = externalDigestResult{sum: out, maxMTime: maxMTime}
	}
	return out, maxMTime, stoppedByLocal, nil
}

func (c *externalImportCache) computeDigestUncached(
	tc Toolchain,
	seedModules []string,
	localMods map[string]bool,
	localCollision bool,
) (Hash256, time.Time, bool, error) {
	needWords := (len(c.mods) + 63) / 64
	if cap(c.visitBits) < needWords {
		c.visitBits = make([]uint64, needWords)
	} else if len(c.visitBits) < needWords {
		oldLen := len(c.visitBits)
		c.visitBits = c.visitBits[:needWords]
		clear(c.visitBits[oldLen:])
	}
	visited := c.visitBits
	visitedNodes := c.visitedNodes[:0]
	defer func() {
		if len(visitedNodes) < len(c.visitBits) {
			for _, n := range visitedNodes {
				c.visitBits[n.id>>6] = 0
			}
		} else {
			clear(c.visitBits)
		}
		c.visitedNodes = visitedNodes[:0]
	}()

	var usedDirsBuf [16]bool
	var usedDirs []bool
	if len(c.pkgDirs) <= len(usedDirsBuf) {
		usedDirs = usedDirsBuf[:len(c.pkgDirs)]
	} else {
		usedDirs = make([]bool, len(c.pkgDirs))
	}
	hasFallback := false

	var queue []string
	var queued map[string]bool
	stoppedByLocal := false

	markVisited := func(n *externalModuleNode) bool {
		word := n.id >> 6
		mask := uint64(1) << (uint(n.id) & 63)
		if visited[word]&mask != 0 {
			return false
		}
		visited[word] |= mask
		visitedNodes = append(visitedNodes, n)
		return true
	}

	visitCached := func(start *externalModuleNode) {
		if !markVisited(start) {
			return
		}
		stack := append(c.dfsStack[:0], start)
		for len(stack) > 0 {
			n := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			if n.status != 2 {
				continue
			}
			usedDirs[n.searchDirIdx] = true
			if n.fallbackFull {
				hasFallback = true
			}
			if !n.depsResolved {
				allResolved := true
				var deps []*externalModuleNode
				if len(n.imports) > 0 {
					deps = make([]*externalModuleNode, 0, len(n.imports))
				}
				for _, imp := range n.imports {
					if imp == "" {
						continue
					}
					if localMods[imp] {
						stoppedByLocal = true
						if allResolved {
							if dep := c.mods[imp]; dep != nil {
								deps = append(deps, dep)
							} else {
								allResolved = false
								deps = nil
							}
						}
						continue
					}
					if dep := c.mods[imp]; dep != nil {
						if allResolved {
							deps = append(deps, dep)
						}
						if markVisited(dep) {
							stack = append(stack, dep)
						}
						continue
					}
					allResolved = false
					deps = nil
					if !queued[imp] {
						if queued == nil {
							queued = make(map[string]bool)
						}
						queued[imp] = true
						queue = append(queue, imp)
					}
				}
				if allResolved {
					n.deps = deps
					n.depsResolved = true
				}
				continue
			}
			if localCollision {
				for _, dep := range n.deps {
					if localMods[dep.name] {
						stoppedByLocal = true
						continue
					}
					if markVisited(dep) {
						stack = append(stack, dep)
					}
				}
			} else {
				for _, dep := range n.deps {
					if markVisited(dep) {
						stack = append(stack, dep)
					}
				}
			}
		}
		c.dfsStack = stack[:0]
	}

	enqueue := func(m string) {
		if m == "" {
			return
		}
		if localMods[m] {
			stoppedByLocal = true
			return
		}
		if n := c.mods[m]; n != nil {
			visitCached(n)
			return
		}
		if queued[m] {
			return
		}
		if queued == nil {
			queued = make(map[string]bool)
		}
		queued[m] = true
		queue = append(queue, m)
	}

	// Queue uncached seeds into wave 0 before expanding cached seeds so wave-0 seed
	// errors precede wave-1 errors from previously hidden dependencies of cached seeds.
	var cachedSeedsBuf [64]*externalModuleNode
	cachedSeeds := cachedSeedsBuf[:0]
	for _, s := range seedModules {
		if s == "" {
			continue
		}
		if localMods[s] {
			stoppedByLocal = true
			continue
		}
		if n := c.mods[s]; n != nil {
			cachedSeeds = append(cachedSeeds, n)
			continue
		}
		if !queued[s] {
			if queued == nil {
				queued = make(map[string]bool)
			}
			queued[s] = true
			queue = append(queue, s)
		}
	}
	if len(queue) == 0 {
		for _, n := range cachedSeeds {
			visitCached(n)
		}
		cachedSeeds = nil
	}

	recordEdges := func(status uint8, searchDirIdx int, imports []string, fallbackFull bool) {
		if status != 2 {
			return
		}
		usedDirs[searchDirIdx] = true
		if fallbackFull {
			hasFallback = true
		}
		for _, imp := range imports {
			enqueue(imp)
		}
	}
	type pendingModule struct {
		mod          string
		loc          locatedExternalModule
		imports      []string
		fallbackFull bool
		partStart    int
	}
	var pending []pendingModule
	var filesToHash []fsutil.FileToHash
	needPrefetch := !c.noCache && c.digestCache != nil
	for len(queue) > 0 {
		wave := queue
		queue = nil
		for _, n := range cachedSeeds {
			visitCached(n)
		}
		cachedSeeds = nil
		var waveLocs []pendingModule
		var prefetchPaths []string
		for _, mod := range wave {
			loc, err := c.locateModule(mod)
			if err != nil {
				return Hash256{}, time.Time{}, false, err
			}
			waveLocs = append(waveLocs, pendingModule{mod: mod, loc: loc})
			if needPrefetch && loc.status == 2 {
				for _, lp := range loc.parts {
					prefetchPaths = append(prefetchPaths, lp.path)
				}
			}
		}
		if len(prefetchPaths) > 0 {
			c.digestCache.PrefetchPaths(prefetchPaths)
		}
		for _, pm := range waveLocs {
			if pm.loc.status == 2 {
				pm.imports, pm.fallbackFull = c.decodeLocatedModuleImports(pm.mod, pm.loc)
				pm.partStart = len(filesToHash)
				for _, lp := range pm.loc.parts {
					filesToHash = append(filesToHash, fsutil.FileToHash{Path: lp.path, Info: lp.info})
				}
			}
			pending = append(pending, pm)
			recordEdges(pm.loc.status, pm.loc.searchDirIdx, pm.imports, pm.fallbackFull)
		}
	}

	if len(pending) > 0 {
		sums, err := fsutil.StrictHashFilesWithOptions(filesToHash, c.hashOpts())
		if err != nil {
			return Hash256{}, time.Time{}, false, err
		}
		totalWords := (len(c.mods) + len(pending) + 63) / 64
		if cap(visited) < totalWords {
			grown := make([]uint64, totalWords)
			copy(grown, visited)
			visited = grown
		} else if len(visited) < totalWords {
			oldLen := len(visited)
			visited = visited[:totalWords]
			clear(visited[oldLen:])
		}
		c.visitBits = visited

		nodeSlab := make([]externalModuleNode, len(pending))
		for i, pm := range pending {
			var partSums []Hash256
			var recMaxMTime time.Time
			if pm.loc.status == 2 {
				partSums = sums[pm.partStart : pm.partStart+len(pm.loc.parts)]
				for _, lp := range pm.loc.parts {
					if !c.skipPartMTime && lp.info != nil {
						if mt := donorPartFreshMTime(lp.path, lp.info); mt.After(recMaxMTime) {
							recMaxMTime = mt
						}
					}
				}
			}
			id := len(c.mods)
			n := &nodeSlab[i]
			*n = externalModuleNode{
				id:           id,
				name:         pm.mod,
				status:       pm.loc.status,
				searchDirIdx: pm.loc.searchDirIdx,
				imports:      pm.imports,
				depsResolved: pm.loc.status != 2 || len(pm.imports) == 0,
				frame:        encodeExternalModuleFrame(pm.mod, pm.loc.status, pm.loc.parts, partSums),
				maxMTime:     recMaxMTime,
				fallbackFull: pm.fallbackFull,
			}
			c.mods[pm.mod] = n
			c.byID = append(c.byID, n)
			c.ordered = append(c.ordered, n)
			visited[id>>6] |= uint64(1) << (uint(id) & 63)
			visitedNodes = append(visitedNodes, n)
		}
	}

	var maxMTime time.Time
	h := sha256.New()
	fsutil.WriteFramed(h, []byte("LFEXTMOD1"))
	fsutil.WriteFramed(h, tc.Digest[:])
	fsutil.WriteUint64(h, uint64(len(visitedNodes)))
	if len(visitedNodes) == 1 {
		n := visitedNodes[0]
		if n.status == 2 && n.maxMTime.After(maxMTime) {
			maxMTime = n.maxMTime
		}
		_, _ = h.Write(n.frame)
	} else if len(visitedNodes)*8 < len(c.ordered) {
		slices.SortFunc(visitedNodes, func(a, b *externalModuleNode) int {
			return strings.Compare(a.name, b.name)
		})
		for _, n := range visitedNodes {
			if n.status == 2 && n.maxMTime.After(maxMTime) {
				maxMTime = n.maxMTime
			}
			_, _ = h.Write(n.frame)
		}
	} else if len(visitedNodes) > 0 {
		c.ensureOrderedSorted()
		for _, n := range c.ordered {
			if visited[n.id>>6]&(uint64(1)<<(uint(n.id)&63)) == 0 {
				continue
			}
			if n.status == 2 && n.maxMTime.After(maxMTime) {
				maxMTime = n.maxMTime
			}
			_, _ = h.Write(n.frame)
		}
	}

	// Include adjacent native shared libraries for every package search dir actually touched
	// (sorted by content/filename independent of absolute checkout path for cross-worktree sharing).
	var natEntries []externalPartHash
	for idx, used := range usedDirs {
		if !used {
			continue
		}
		libs, natMTime, err := c.nativeLibHashes(c.pkgDirs[idx])
		if err != nil {
			return Hash256{}, time.Time{}, false, err
		}
		if natMTime.After(maxMTime) {
			maxMTime = natMTime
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
	if hasFallback {
		fbSums = make([]Hash256, 0, len(c.pkgDirs))
		for _, sd := range c.pkgDirs {
			sum, fbMTime, err := c.fallbackDirTreeHash(sd)
			if err != nil {
				return Hash256{}, time.Time{}, false, err
			}
			if fbMTime.After(maxMTime) {
				maxMTime = fbMTime
			}
			fbSums = append(fbSums, sum)
		}
		sort.Slice(fbSums, func(i, j int) bool {
			return bytes.Compare(fbSums[i][:], fbSums[j][:]) < 0
		})
	}
	fsutil.WriteUint64(h, uint64(len(fbSums)))
	for _, s := range fbSums {
		fsutil.WriteFramed(h, s[:])
	}

	var out Hash256
	h.Sum(out[:0])
	return out, maxMTime, stoppedByLocal, nil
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
	seen := make(map[string]bool)
	addHdr := func(hdr ParsedHeader) {
		if !hdr.Prelude && !seen["Init"] {
			seen["Init"] = true
			seeds = append(seeds, "Init")
		}
		for _, imp := range hdr.Imports {
			if imp.Module == "" {
				continue
			}
			if modLocal[imp.Module] {
				continue
			}
			if !seen[imp.Module] {
				seen[imp.Module] = true
				seeds = append(seeds, imp.Module)
			}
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

type seedDAGNode struct {
	direct               []int
	children             []int
	hasInit              bool
	hasNodeSeed          bool
	digestDone           bool
	digestStoppedByLocal bool
	digestVal            Hash256
	digestMTime          time.Time
}

type seedSetDAG struct {
	nodes         []seedDAGNode
	seedNameToID  map[string]int
	seedIDToName  []string
	seedIsNode    []bool
	initID        int
	byStruct      map[Hash256]int
	bySeedHash    map[Hash256]int
	nodeStamp     []int
	seedStamp     []int
	stamp         int
	dfsStack      []int
	seedsBuf      []int
	seedNamesBuf  []string
	structHashBuf []byte
	seedHashBuf   []byte
	dfsNodeVisits int
}

func newSeedSetDAG() *seedSetDAG {
	return &seedSetDAG{
		nodes:        []seedDAGNode{{}},
		seedNameToID: make(map[string]int, 16),
		seedIDToName: []string{""},
		seedIsNode:   []bool{false},
		byStruct:     make(map[Hash256]int, 16),
		bySeedHash:   make(map[Hash256]int, 16),
		nodeStamp:    []int{0},
		seedStamp:    []int{0},
	}
}

func (d *seedSetDAG) internSeedName(name string, isNode bool) int {
	if id, ok := d.seedNameToID[name]; ok {
		return id
	}
	id := len(d.seedIDToName)
	d.seedNameToID[name] = id
	d.seedIDToName = append(d.seedIDToName, name)
	d.seedIsNode = append(d.seedIsNode, isNode)
	d.seedStamp = append(d.seedStamp, 0)
	if name == "Init" {
		d.initID = id
	}
	return id
}

func (d *seedSetDAG) directAllInNode(direct []int, node *seedDAGNode) bool {
	if len(direct) == 0 {
		return true
	}
	if len(direct) == 1 && direct[0] == d.initID && node.hasInit {
		return true
	}
	for _, id := range direct {
		if id == d.initID && node.hasInit {
			continue
		}
		if _, ok := slices.BinarySearch(node.direct, id); !ok {
			return false
		}
	}
	return true
}

func (d *seedSetDAG) hashStruct(direct, children []int) Hash256 {
	need := (2 + len(direct) + len(children)) * 8
	if cap(d.structHashBuf) < need {
		d.structHashBuf = make([]byte, need)
	}
	buf := d.structHashBuf[:need]
	off := 0
	binary.LittleEndian.PutUint64(buf[off:], uint64(len(direct)))
	off += 8
	for _, id := range direct {
		binary.LittleEndian.PutUint64(buf[off:], uint64(id))
		off += 8
	}
	binary.LittleEndian.PutUint64(buf[off:], uint64(len(children)))
	off += 8
	for _, cid := range children {
		binary.LittleEndian.PutUint64(buf[off:], uint64(cid))
		off += 8
	}
	return sha256.Sum256(buf)
}

func (d *seedSetDAG) hashSeeds(seeds []int) Hash256 {
	need := (1 + len(seeds)) * 8
	if cap(d.seedHashBuf) < need {
		d.seedHashBuf = make([]byte, need)
	}
	buf := d.seedHashBuf[:need]
	binary.LittleEndian.PutUint64(buf[0:], uint64(len(seeds)))
	off := 8
	for _, id := range seeds {
		binary.LittleEndian.PutUint64(buf[off:], uint64(id))
		off += 8
	}
	return sha256.Sum256(buf)
}

func (d *seedSetDAG) collectSeeds(direct, children []int) []int {
	d.stamp++
	step := d.stamp
	seeds := d.seedsBuf[:0]
	for _, sid := range direct {
		if d.seedStamp[sid] != step {
			d.seedStamp[sid] = step
			seeds = append(seeds, sid)
		}
	}
	stack := d.dfsStack[:0]
	for _, cid := range children {
		if d.nodeStamp[cid] != step {
			d.nodeStamp[cid] = step
			stack = append(stack, cid)
		}
	}
	for len(stack) > 0 {
		nid := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		d.dfsNodeVisits++
		nd := &d.nodes[nid]
		for _, sid := range nd.direct {
			if d.seedStamp[sid] != step {
				d.seedStamp[sid] = step
				seeds = append(seeds, sid)
			}
		}
		for _, cid := range nd.children {
			if d.nodeStamp[cid] != step {
				d.nodeStamp[cid] = step
				stack = append(stack, cid)
			}
		}
	}
	d.dfsStack = stack[:0]
	slices.Sort(seeds)
	d.seedsBuf = seeds
	return seeds
}

func (d *seedSetDAG) intern(direct, children []int) (int, bool) {
	if len(direct) > 1 {
		slices.Sort(direct)
		direct = slices.Compact(direct)
	}
	if len(children) > 1 {
		slices.Sort(children)
		children = slices.Compact(children)
	}
	if len(children) == 0 {
		if len(direct) == 0 {
			return 0, false
		}
		seedHash := d.hashSeeds(direct)
		if rep, ok := d.bySeedHash[seedHash]; ok {
			return rep, false
		}
		directCopy := make([]int, len(direct))
		copy(directCopy, direct)
		hasInit := false
		if d.initID != 0 {
			_, hasInit = slices.BinarySearch(directCopy, d.initID)
		}
		hasNode := false
		for _, sid := range directCopy {
			if d.seedIsNode[sid] {
				hasNode = true
				break
			}
		}
		rep := len(d.nodes)
		d.nodes = append(d.nodes, seedDAGNode{
			direct:      directCopy,
			hasInit:     hasInit,
			hasNodeSeed: hasNode,
		})
		d.nodeStamp = append(d.nodeStamp, 0)
		d.bySeedHash[seedHash] = rep
		d.seedsBuf = append(d.seedsBuf[:0], directCopy...)
		return rep, true
	}

	if len(children) == 1 && d.directAllInNode(direct, &d.nodes[children[0]]) {
		return children[0], false
	}

	structHash := d.hashStruct(direct, children)
	if rep, ok := d.byStruct[structHash]; ok {
		return rep, false
	}

	seeds := d.collectSeeds(direct, children)
	if len(seeds) == 0 {
		d.byStruct[structHash] = 0
		return 0, false
	}
	seedHash := d.hashSeeds(seeds)
	if rep, ok := d.bySeedHash[seedHash]; ok {
		d.byStruct[structHash] = rep
		return rep, false
	}

	var directCopy []int
	if len(direct) > 0 {
		directCopy = make([]int, len(direct))
		copy(directCopy, direct)
	}
	childrenCopy := make([]int, len(children))
	copy(childrenCopy, children)
	hasInit := d.initID != 0 && d.seedStamp[d.initID] == d.stamp
	hasNode := false
	for _, sid := range directCopy {
		if d.seedIsNode[sid] {
			hasNode = true
			break
		}
	}
	if !hasNode {
		for _, cid := range childrenCopy {
			if d.nodes[cid].hasNodeSeed {
				hasNode = true
				break
			}
		}
	}
	rep := len(d.nodes)
	d.nodes = append(d.nodes, seedDAGNode{
		direct:      directCopy,
		children:    childrenCopy,
		hasInit:     hasInit,
		hasNodeSeed: hasNode,
	})
	d.nodeStamp = append(d.nodeStamp, 0)
	d.byStruct[structHash] = rep
	d.bySeedHash[seedHash] = rep
	return rep, true
}

func (d *seedSetDAG) seedNamesFor(rep int, fresh bool) []string {
	if rep == 0 {
		return nil
	}
	var seeds []int
	if fresh {
		seeds = d.seedsBuf
	} else {
		nd := &d.nodes[rep]
		if len(nd.children) == 0 {
			seeds = nd.direct
		} else {
			seeds = d.collectSeeds(nd.direct, nd.children)
		}
	}
	names := d.seedNamesBuf[:0]
	for _, sid := range seeds {
		names = append(names, d.seedIDToName[sid])
	}
	d.seedNamesBuf = names
	return names
}

func (d *seedSetDAG) storedEntries() int {
	total := 0
	for i := range d.nodes {
		total += len(d.nodes[i].direct) + len(d.nodes[i].children)
	}
	return total
}

func buildModLocalMap(transDeps []string) map[string]bool {
	if len(transDeps) == 0 {
		return nil
	}
	modLocal := make(map[string]bool, len(transDeps))
	for _, td := range transDeps {
		modLocal[td] = true
	}
	return modLocal
}

// computePlanExternalDigests computes ExternalEnvDigest and optional max external mtime
// for every module in levelNames in O(V + E) when headers match LocalDeps and no local
// module name collides with an external module, falling back to exact per-module modLocal otherwise.
func (c *externalImportCache) computePlanExternalDigests(
	tc Toolchain,
	nodes map[string]*PlannedModule,
	levelNames [][]string,
) (map[string]time.Time, error) {
	n := len(nodes)
	if n == 0 {
		return nil, nil
	}
	var extMaxMTime map[string]time.Time
	recordMTime := func(mod string, mt time.Time) {
		if mt.IsZero() {
			return
		}
		if extMaxMTime == nil {
			extMaxMTime = make(map[string]time.Time, n)
		}
		extMaxMTime[mod] = mt
	}

	idByMod := make(map[string]int, n)
	nodeByID := make([]*PlannedModule, 0, n)
	for _, names := range levelNames {
		for _, mod := range names {
			pm, ok := nodes[mod]
			if !ok {
				continue
			}
			idByMod[mod] = len(nodeByID)
			nodeByID = append(nodeByID, pm)
		}
	}

	// Verify O(V+E) inductive invariant: every header import present in nodes is in LocalDeps.
	inductiveOK := len(nodeByID) == n
	if inductiveOK {
		localStamp := make([]int, len(nodeByID))
		for uid, pm := range nodeByID {
			step := uid + 1
			for _, d := range pm.LocalDeps {
				did, ok := idByMod[d]
				if !ok || did >= uid {
					inductiveOK = false
					break
				}
				localStamp[did] = step
			}
			if !inductiveOK {
				break
			}
			for _, imp := range pm.Header.Imports {
				if imp.Module == "" {
					continue
				}
				if vid, isNode := idByMod[imp.Module]; isNode && localStamp[vid] != step {
					inductiveOK = false
					break
				}
			}
			if !inductiveOK {
				break
			}
		}
	}

	if !inductiveOK {
		for _, names := range levelNames {
			for _, mod := range names {
				pm := nodes[mod]
				modLocal := buildModLocalMap(pm.TransitiveDeps)
				seeds := collectExternalSeedsForModule(pm, nodes, modLocal)
				extDig, extMTime, err := c.computeDigestWithMTime(tc, seeds, modLocal)
				if err != nil {
					return nil, fmt.Errorf("%s: external import hash: %w", pm.AbsFile, err)
				}
				pm.ExternalEnvDigest = extDig
				recordMTime(mod, extMTime)
			}
		}
		return extMaxMTime, nil
	}

	allNodesLocal := make(map[string]bool, n)
	for mod := range nodes {
		allNodesLocal[mod] = true
	}

	dag := newSeedSetDAG()
	seedSetID := make([]int, len(nodeByID))
	var directBuf []int
	var childBuf []int

	checkedModCount := 0
	nodesCollided := false
	hasAnyNodeCollision := func() bool {
		if nodesCollided {
			return true
		}
		for ; checkedModCount < len(c.byID); checkedModCount++ {
			if _, ok := nodes[c.byID[checkedModCount].name]; ok {
				nodesCollided = true
				break
			}
		}
		return nodesCollided
	}

	for _, names := range levelNames {
		for _, mod := range names {
			uid := idByMod[mod]
			pm := nodeByID[uid]

			directBuf = directBuf[:0]
			if !pm.Header.Prelude {
				_, initIsNode := idByMod["Init"]
				directBuf = append(directBuf, dag.internSeedName("Init", initIsNode))
			}
			for _, imp := range pm.Header.Imports {
				if imp.Module == "" {
					continue
				}
				if _, isNode := idByMod[imp.Module]; isNode {
					continue
				}
				directBuf = append(directBuf, dag.internSeedName(imp.Module, false))
			}

			childBuf = childBuf[:0]
			for _, d := range pm.LocalDeps {
				did, ok := idByMod[d]
				if !ok {
					continue
				}
				csid := seedSetID[did]
				if csid != 0 {
					childBuf = append(childBuf, csid)
				}
			}

			sid, fresh := dag.intern(directBuf, childBuf)
			seedSetID[uid] = sid

			nd := &dag.nodes[sid]
			var (
				extDig   Hash256
				extMTime time.Time
				err      error
				usedFast bool
			)
			if !nd.hasNodeSeed && !nd.digestStoppedByLocal {
				if nd.digestDone {
					extDig = nd.digestVal
					extMTime = nd.digestMTime
					usedFast = true
				} else {
					seedNames := dag.seedNamesFor(sid, fresh)
					var stoppedByLocal bool
					extDig, extMTime, stoppedByLocal, err = c.computeDigestWithMTimeChecked(tc, seedNames, allNodesLocal, hasAnyNodeCollision())
					if err == nil && !stoppedByLocal {
						nd.digestDone = true
						nd.digestVal = extDig
						nd.digestMTime = extMTime
						usedFast = true
					} else if err == nil && stoppedByLocal {
						nd.digestStoppedByLocal = true
					}
				}
			}
			if !usedFast {
				modLocal := buildModLocalMap(pm.TransitiveDeps)
				seeds := collectExternalSeedsForModule(pm, nodes, modLocal)
				extDig, extMTime, err = c.computeDigestWithMTime(tc, seeds, modLocal)
				if err != nil {
					return nil, fmt.Errorf("%s: external import hash: %w", pm.AbsFile, err)
				}
			}
			pm.ExternalEnvDigest = extDig
			recordMTime(mod, extMTime)
		}
	}
	return extMaxMTime, nil
}
