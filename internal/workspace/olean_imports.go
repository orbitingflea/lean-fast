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
// Lean 4 `.olean` v2 import headers keyed by (clean path, StrictFileStamp).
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

	var magic [5]byte
	if _, err := f.ReadAt(magic[:], 0); err != nil {
		return nil, false, nil, err
	}
	if !bytes.Equal(magic[:], []byte(oleanMagicPrefix)) {
		postSt, _ := f.Stat()
		return nil, false, postSt, nil
	}
	if fileSize < oleanV2HeaderSize {
		return nil, false, nil, fmt.Errorf("%w: %s too short (%d bytes)", errUnsupportedOlean, path, fileSize)
	}

	var hdr [oleanV2HeaderSize]byte
	if _, err := f.ReadAt(hdr[:], 0); err != nil {
		return nil, false, nil, err
	}
	if hdr[5] != oleanVersion2 {
		return nil, false, nil, fmt.Errorf("%w: %s has version %d (expected %d)", errUnsupportedOlean, path, hdr[5], oleanVersion2)
	}
	baseAddr := binary.LittleEndian.Uint64(hdr[80:88])
	rootPtr := binary.LittleEndian.Uint64(hdr[88:96])

	r := oleanRegionReader{
		ra:       f,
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

type oleanRegionReader struct {
	ra       io.ReaderAt
	baseAddr uint64
	fileSize uint64
}

func (r oleanRegionReader) ptrOffset(ptr uint64, need uint64) (int64, error) {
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

func (r oleanRegionReader) readBytesAt(ptr uint64, buf []byte) error {
	off, err := r.ptrOffset(ptr, uint64(len(buf)))
	if err != nil {
		return err
	}
	n, err := r.ra.ReadAt(buf, off)
	if err != nil && !(err == io.EOF && n == len(buf)) {
		return err
	}
	if n != len(buf) {
		return io.ErrUnexpectedEOF
	}
	return nil
}

func (r oleanRegionReader) readObjHeader(ptr uint64) (numObjs uint8, tag uint8, err error) {
	var buf [8]byte
	if err := r.readBytesAt(ptr, buf[:]); err != nil {
		return 0, 0, err
	}
	return buf[6], buf[7], nil
}

func (r oleanRegionReader) readU64At(ptr uint64, delta uint64) (uint64, error) {
	if ptr > ^uint64(0)-delta {
		return 0, errors.New("pointer arithmetic overflow")
	}
	var buf [8]byte
	if err := r.readBytesAt(ptr+delta, buf[:]); err != nil {
		return 0, err
	}
	return binary.LittleEndian.Uint64(buf[:]), nil
}

func (r oleanRegionReader) readString(ptr uint64) (string, error) {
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
	raw := make([]byte, sz-1)
	if len(raw) == 0 {
		return "", nil
	}
	if ptr > ^uint64(0)-32 {
		return "", errors.New("string payload pointer overflow")
	}
	if err := r.readBytesAt(ptr+32, raw); err != nil {
		return "", err
	}
	return string(raw), nil
}

func (r oleanRegionReader) readName(ptr uint64, depth int) ([]string, error) {
	if depth > oleanMaxNameDepth {
		return nil, errors.New("name depth exceeds limit")
	}
	if ptr&1 != 0 {
		if ptr>>1 == 0 {
			return nil, nil // Name.anonymous
		}
		return nil, fmt.Errorf("unexpected scalar name value %d", ptr>>1)
	}
	numObjs, tag, err := r.readObjHeader(ptr)
	if err != nil {
		return nil, err
	}
	switch tag {
	case 1: // Name.str (pre : Name) (s : String)
		if numObjs < 2 {
			return nil, fmt.Errorf("Name.str expects >=2 obj fields, got %d", numObjs)
		}
		pre, err := r.readU64At(ptr, 8)
		if err != nil {
			return nil, err
		}
		strPtr, err := r.readU64At(ptr, 16)
		if err != nil {
			return nil, err
		}
		prefix, err := r.readName(pre, depth+1)
		if err != nil {
			return nil, err
		}
		part, err := r.readString(strPtr)
		if err != nil {
			return nil, err
		}
		return append(prefix, part), nil
	case 2: // Name.num (pre : Name) (i : Nat)
		if numObjs < 2 {
			return nil, fmt.Errorf("Name.num expects >=2 obj fields, got %d", numObjs)
		}
		pre, err := r.readU64At(ptr, 8)
		if err != nil {
			return nil, err
		}
		numPtr, err := r.readU64At(ptr, 16)
		if err != nil {
			return nil, err
		}
		if numPtr&1 == 0 {
			return nil, errors.New("non-scalar Name.num component unsupported")
		}
		prefix, err := r.readName(pre, depth+1)
		if err != nil {
			return nil, err
		}
		return append(prefix, strconv.FormatUint(numPtr>>1, 10)), nil
	default:
		return nil, fmt.Errorf("unexpected Name tag %d", tag)
	}
}

func (r oleanRegionReader) decodeModuleImports(rootPtr uint64) ([]string, error) {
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
		segs, err := r.readName(modNamePtr, 0)
		if err != nil {
			return nil, err
		}
		if len(segs) == 0 {
			continue
		}
		modName := leanlex.FormatModuleSegments(segs)
		if !seen[modName] {
			seen[modName] = true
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

type externalImportCache struct {
	pkgDirs       []string
	sysLibDir     string
	digestCache   fsutil.FileDigestCache
	oleanCache    OleanImportsCache
	noCache       bool
	mods          map[string]externalModuleRecord
	natLibs       map[string][]externalPartHash
	fullTree      map[string]Hash256
	nativeErr     map[string]error
	srcRootsBy    map[string][]string
	digestBySeeds map[Hash256]Hash256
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
		mods:          make(map[string]externalModuleRecord),
		natLibs:       make(map[string][]externalPartHash),
		fullTree:      make(map[string]Hash256),
		nativeErr:     make(map[string]error),
		srcRootsBy:    make(map[string][]string),
		digestBySeeds: make(map[Hash256]Hash256),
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
	var roots []string
	// Standard Lake layout: `<pkg>/.lake/build/lib/lean` -> package root is 4 parents up.
	if filepath.Base(searchDir) == "lean" &&
		filepath.Base(filepath.Dir(searchDir)) == "lib" &&
		filepath.Base(filepath.Dir(filepath.Dir(searchDir))) == "build" &&
		filepath.Base(filepath.Dir(filepath.Dir(filepath.Dir(searchDir)))) == ".lake" {
		pkgRoot := filepath.Dir(filepath.Dir(filepath.Dir(filepath.Dir(searchDir))))
		roots = append(roots, pkgRoot, filepath.Join(pkgRoot, "src"))
	}
	c.srcRootsBy[searchDir] = roots
	return roots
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

func (c *externalImportCache) locateModule(mod string) (locatedExternalModule, error) {
	segs := leanlex.SplitModuleSegments(mod)
	if !hasSafeModuleSegments(segs) {
		return locatedExternalModule{status: 0}, nil
	}

	// First match in package search path order wins (matching Lean LEAN_PATH semantics).
	for _, sd := range c.pkgDirs {
		stem := filepath.Join(append([]string{sd}, segs...)...)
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
			status:    2,
			searchDir: sd,
			baseOlean: baseOlean,
			baseInfo:  st,
			parts:     parts,
		}, nil
	}

	if c.sysLibDir != "" {
		sysOlean := filepath.Join(append([]string{c.sysLibDir}, segs...)...) + ".olean"
		if st, err := os.Stat(sysOlean); err == nil && !st.IsDir() {
			return locatedExternalModule{status: 1}, nil
		}
	}

	return locatedExternalModule{status: 0}, nil
}

func (c *externalImportCache) resolveLocatedModule(mod string, loc locatedExternalModule) (externalModuleRecord, error) {
	if loc.status != 2 {
		rec := externalModuleRecord{status: loc.status}
		c.mods[mod] = rec
		return rec, nil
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
	c.mods[mod] = rec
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
	seen := make(map[string]bool, len(seeds))
	for _, s := range seeds {
		if s == "" || localMods[s] || seen[s] {
			continue
		}
		seen[s] = true
		sortedSeeds = append(sortedSeeds, s)
	}
	sort.Strings(sortedSeeds)

	sortedLocal := make([]string, 0, len(localMods))
	for m, ok := range localMods {
		if ok {
			sortedLocal = append(sortedLocal, m)
		}
	}
	sort.Strings(sortedLocal)

	h := sha256.New()
	fsutil.WriteFramed(h, []byte("ext_imports_v1"))
	fsutil.WriteFramed(h, tc.Digest[:])
	fsutil.WriteUint64(h, uint64(len(c.pkgDirs)))
	for _, d := range c.pkgDirs {
		fsutil.WriteFramed(h, []byte(d))
	}
	fsutil.WriteUint64(h, uint64(len(sortedSeeds)))
	for _, s := range sortedSeeds {
		fsutil.WriteFramed(h, []byte(s))
	}
	fsutil.WriteUint64(h, uint64(len(sortedLocal)))
	for _, m := range sortedLocal {
		fsutil.WriteFramed(h, []byte(m))
	}
	var key Hash256
	copy(key[:], h.Sum(nil))
	return key
}

// computeDigest hashes the transitive external module closure starting from seedModules,
// excluding any module listed in localMods (which are hashed via their local export digests).
// Identical closures are memoized within a single PlanCheck call.
func (c *externalImportCache) computeDigest(tc Toolchain, seedModules []string, localMods map[string]bool) (Hash256, error) {
	cacheKey := c.seedCacheKey(tc, seedModules, localMods)
	if sum, hit := c.digestBySeeds[cacheKey]; hit {
		return sum, nil
	}
	extDigestComputeCounter.Add(1)
	out, err := c.computeDigestUncached(tc, seedModules, localMods)
	if err != nil {
		return Hash256{}, err
	}
	c.digestBySeeds[cacheKey] = out
	return out, nil
}

func (c *externalImportCache) computeDigestUncached(
	tc Toolchain,
	seedModules []string,
	localMods map[string]bool,
) (Hash256, error) {
	visited := make(map[string]externalModuleRecord)
	queue := make([]string, 0, len(seedModules))
	queued := make(map[string]bool, len(seedModules))
	enqueue := func(m string) {
		if m == "" || localMods[m] || queued[m] {
			return
		}
		queued[m] = true
		queue = append(queue, m)
	}
	for _, s := range seedModules {
		enqueue(s)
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
			enqueue(imp)
		}
	}
	type pendingWaveMod struct {
		mod string
		loc locatedExternalModule
	}
	for len(queue) > 0 {
		wave := queue
		queue = nil
		var pending []pendingWaveMod
		var prefetchPaths []string
		needPrefetch := !c.noCache && c.digestCache != nil
		for _, mod := range wave {
			if rec, cached := c.mods[mod]; cached {
				recordVisited(mod, rec)
				continue
			}
			loc, err := c.locateModule(mod)
			if err != nil {
				return Hash256{}, err
			}
			pending = append(pending, pendingWaveMod{mod: mod, loc: loc})
			if needPrefetch && loc.status == 2 {
				for _, lp := range loc.parts {
					prefetchPaths = append(prefetchPaths, lp.path)
				}
			}
		}
		if len(prefetchPaths) > 0 {
			c.digestCache.PrefetchPaths(prefetchPaths)
		}
		for _, pm := range pending {
			rec, err := c.resolveLocatedModule(pm.mod, pm.loc)
			if err != nil {
				return Hash256{}, err
			}
			recordVisited(pm.mod, rec)
		}
	}

	names := make([]string, 0, len(visited))
	for m := range visited {
		names = append(names, m)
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
			return Hash256{}, err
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
			return Hash256{}, err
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
	return out, nil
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
