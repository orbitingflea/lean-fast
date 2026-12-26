package check

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/store"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
	"github.com/orbitingflea/lean-fast/internal/workspace"
)

const (
	digestStampVersion           = 2
	toolchainSummaryStampVersion = 4
	toolchainSummaryKeyPrefix    = "toolchain_summary:"
)

type toolchainSummaryPayload struct {
	V           int    `json:"v"`
	StampSHA256 string `json:"stamp_sha256"`
}

func toolchainSummaryRowKey(realSys string) string {
	return toolchainSummaryKeyPrefix + filepath.Clean(realSys)
}

func encodeToolchainSummaryJSON(stampHash fsutil.Hash256) string {
	return `{"v":4,"stamp_sha256":"` + stampHash.Hex() + `"}`
}

func decodeToolchainSummaryJSON(raw string) (fsutil.Hash256, bool) {
	trimmed := strings.TrimSpace(raw)
	if len(trimmed) == 0 || trimmed[0] != '{' {
		return fsutil.Hash256{}, false
	}
	var p toolchainSummaryPayload
	if err := json.Unmarshal([]byte(trimmed), &p); err != nil {
		return fsutil.Hash256{}, false
	}
	if p.V != toolchainSummaryStampVersion || len(p.StampSHA256) != sha256.Size*2 {
		return fsutil.Hash256{}, false
	}
	b, err := hex.DecodeString(p.StampSHA256)
	if err != nil || len(b) != sha256.Size {
		return fsutil.Hash256{}, false
	}
	var sum fsutil.Hash256
	copy(sum[:], b)
	return sum, true
}

// digestStampPayload stores the extra StrictFileStamp fields (dev, full sec/nsec
// mtime and ctime) plus optional decoded `.olean` v2 imports inside the existing
// schema_version = 1 `file_stamps.imports_json` column without changing SQL schema.
type digestStampPayload struct {
	V        int      `json:"v"`
	Dev      uint64   `json:"dev"`
	MtimeSec int64    `json:"mtime_s"`
	MtimeNS  int64    `json:"mtime_ns"`
	CtimeSec int64    `json:"ctime_s"`
	CtimeNS  int64    `json:"ctime_ns"`
	HasOlean bool     `json:"has_olean,omitempty"`
	IsV2     bool     `json:"is_v2,omitempty"`
	Imports  []string `json:"imports,omitempty"`
}

// rawDigestStampPayload uses pointer fields for required stat metadata so
// truncated/partial JSON (e.g. `{"v":2}`) is rejected rather than defaulting to zero.
type rawDigestStampPayload struct {
	V        *int     `json:"v"`
	Dev      *uint64  `json:"dev"`
	MtimeSec *int64   `json:"mtime_s"`
	MtimeNS  *int64   `json:"mtime_ns"`
	CtimeSec *int64   `json:"ctime_s"`
	CtimeNS  *int64   `json:"ctime_ns"`
	HasOlean bool     `json:"has_olean,omitempty"`
	IsV2     bool     `json:"is_v2,omitempty"`
	Imports  []string `json:"imports,omitempty"`
}

func stampMtimeUnixNano(s fsutil.StrictFileStamp) int64 {
	return time.Unix(s.MtimeSec(), s.MtimeNsec()).UnixNano()
}

func dirPrefixWithSep(dir string) string {
	clean := filepath.Clean(dir)
	sep := string(filepath.Separator)
	if !strings.HasSuffix(clean, sep) {
		return clean + sep
	}
	return clean
}

func validSubsecNsec(ns int64) bool {
	return ns >= 0 && ns < 1_000_000_000
}

func encodeDigestStampJSON(e cachedStampEntry) (string, bool) {
	s := e.stamp
	if !e.hasOlean {
		// Emit exact canonical JSON directly for the ~15k digest-only toolchain rows
		// to avoid reflection overhead during cold batch flush.
		var buf [160]byte
		b := buf[:0]
		b = append(b, `{"v":2,"dev":`...)
		b = strconv.AppendUint(b, s.Dev(), 10)
		b = append(b, `,"mtime_s":`...)
		b = strconv.AppendInt(b, s.MtimeSec(), 10)
		b = append(b, `,"mtime_ns":`...)
		b = strconv.AppendInt(b, s.MtimeNsec(), 10)
		b = append(b, `,"ctime_s":`...)
		b = strconv.AppendInt(b, s.CtimeSec(), 10)
		b = append(b, `,"ctime_ns":`...)
		b = strconv.AppendInt(b, s.CtimeNsec(), 10)
		b = append(b, '}')
		return string(b), true
	}
	raw, err := json.Marshal(digestStampPayload{
		V:        digestStampVersion,
		Dev:      s.Dev(),
		MtimeSec: s.MtimeSec(),
		MtimeNS:  s.MtimeNsec(),
		CtimeSec: s.CtimeSec(),
		CtimeNS:  s.CtimeNsec(),
		HasOlean: true,
		IsV2:     e.isV2,
		Imports:  e.imports,
	})
	if err != nil {
		return "", false
	}
	return string(raw), true
}

func parseCanonUintField(s, label string) (uint64, string, bool) {
	if !strings.HasPrefix(s, label) {
		return 0, "", false
	}
	rest := s[len(label):]
	end := 0
	for end < len(rest) && rest[end] >= '0' && rest[end] <= '9' {
		end++
	}
	if end == 0 || (end > 1 && rest[0] == '0') {
		return 0, "", false
	}
	v, err := strconv.ParseUint(rest[:end], 10, 64)
	if err != nil {
		return 0, "", false
	}
	return v, rest[end:], true
}

func parseCanonIntField(s, label string) (int64, string, bool) {
	if !strings.HasPrefix(s, label) {
		return 0, "", false
	}
	rest := s[len(label):]
	end := 0
	if end < len(rest) && rest[end] == '-' {
		end++
	}
	digits := end
	for end < len(rest) && rest[end] >= '0' && rest[end] <= '9' {
		end++
	}
	if end == digits || (end-digits > 1 && rest[digits] == '0') || (digits == 1 && rest[digits] == '0') {
		return 0, "", false
	}
	v, err := strconv.ParseInt(rest[:end], 10, 64)
	if err != nil {
		return 0, "", false
	}
	return v, rest[end:], true
}

func parseCanonImportsArray(s string) ([]string, string, bool) {
	if len(s) == 0 {
		return nil, "", false
	}
	if s[0] == ']' {
		return []string{}, s[1:], true
	}
	if s[0] != '"' {
		return nil, "", false
	}
	imports := make([]string, 0, strings.Count(s, ",")+1)
	for {
		if len(s) == 0 || s[0] != '"' {
			return nil, "", false
		}
		s = s[1:]
		end := -1
		for i := 0; i < len(s); i++ {
			b := s[i]
			if b == '"' {
				end = i
				break
			}
			if b < 0x20 || b >= 0x7f || b == '\\' {
				return nil, "", false
			}
		}
		if end < 0 {
			return nil, "", false
		}
		imports = append(imports, s[:end])
		s = s[end+1:]
		if len(s) == 0 {
			return nil, "", false
		}
		if s[0] == ']' {
			return imports, s[1:], true
		}
		if s[0] != ',' {
			return nil, "", false
		}
		s = s[1:]
	}
}

// parseSimpleDigestStampJSON is a reflection-free fast path for canonical v:2
// JSON emitted by encodeDigestStampJSON (both digest-only rows and ASCII
// has_olean rows). Escaped, non-ASCII, whitespace-formatted, or reordered JSON
// falls back to json.Unmarshal.
func parseSimpleDigestStampJSON(raw string) (digestStampPayload, bool) {
	var p digestStampPayload
	rest := raw
	if !strings.HasPrefix(rest, `{"v":2,`) {
		return p, false
	}
	rest = rest[len(`{"v":2,`):]
	var ok bool
	if p.Dev, rest, ok = parseCanonUintField(rest, `"dev":`); !ok {
		return digestStampPayload{}, false
	}
	if p.MtimeSec, rest, ok = parseCanonIntField(rest, `,"mtime_s":`); !ok {
		return digestStampPayload{}, false
	}
	if p.MtimeNS, rest, ok = parseCanonIntField(rest, `,"mtime_ns":`); !ok || !validSubsecNsec(p.MtimeNS) {
		return digestStampPayload{}, false
	}
	if p.CtimeSec, rest, ok = parseCanonIntField(rest, `,"ctime_s":`); !ok {
		return digestStampPayload{}, false
	}
	if p.CtimeNS, rest, ok = parseCanonIntField(rest, `,"ctime_ns":`); !ok || !validSubsecNsec(p.CtimeNS) {
		return digestStampPayload{}, false
	}
	if tail, ok := strings.CutPrefix(rest, `,"has_olean":true`); ok {
		p.HasOlean = true
		rest = tail
		if tail, ok := strings.CutPrefix(rest, `,"is_v2":true`); ok {
			p.IsV2 = true
			rest = tail
		}
		if tail, ok := strings.CutPrefix(rest, `,"imports":[`); ok {
			imports, after, ok := parseCanonImportsArray(tail)
			if !ok {
				return digestStampPayload{}, false
			}
			p.Imports = imports
			rest = after
		}
	}
	if rest != "}" {
		return digestStampPayload{}, false
	}
	p.V = digestStampVersion
	return p, true
}

func decodeDigestStampJSON(raw string) (digestStampPayload, bool) {
	if p, ok := parseSimpleDigestStampJSON(raw); ok {
		return p, true
	}
	trimmed := strings.TrimSpace(raw)
	if len(trimmed) == 0 || trimmed[0] != '{' {
		return digestStampPayload{}, false
	}
	var p rawDigestStampPayload
	if err := json.Unmarshal([]byte(trimmed), &p); err != nil {
		return digestStampPayload{}, false
	}
	if p.V == nil || *p.V != digestStampVersion {
		return digestStampPayload{}, false
	}
	if p.Dev == nil || p.MtimeSec == nil || p.MtimeNS == nil || p.CtimeSec == nil || p.CtimeNS == nil {
		return digestStampPayload{}, false
	}
	if !validSubsecNsec(*p.MtimeNS) || !validSubsecNsec(*p.CtimeNS) {
		return digestStampPayload{}, false
	}
	return digestStampPayload{
		V:        *p.V,
		Dev:      *p.Dev,
		MtimeSec: *p.MtimeSec,
		MtimeNS:  *p.MtimeNS,
		CtimeSec: *p.CtimeSec,
		CtimeNS:  *p.CtimeNS,
		HasOlean: p.HasOlean,
		IsV2:     p.IsV2,
		Imports:  p.Imports,
	}, true
}

type cachedStampEntry struct {
	stamp     fsutil.StrictFileStamp
	hasStamp  bool
	hasDigest bool
	digest    fsutil.Hash256
	hasOlean  bool
	isV2      bool
	imports   []string
	isLeanV1  bool
	dirty     bool
}

type cachedToolchainSummary struct {
	stampHash fsutil.Hash256
	digest    fsutil.Hash256
	dirty     bool
}

// persistentStampCache adapts *store.Store's SQLite file_stamps table to both
// fsutil.FileDigestCache and workspace.OleanImportsCache for a single Check
// call. Rows are preloaded in batches and dirty misses are merged and flushed
// inside a single IMMEDIATE transaction, keeping zero SQLite queries inside
// parallel hashing loops and preserving backwards-compatible schema_version = 1.
type persistentStampCache struct {
	ctx   context.Context
	store *store.Store

	mu             sync.Mutex
	prefetchedDirs []string
	loaded         map[string]struct{}
	entries        map[string]cachedStampEntry
	summaryEntries map[string]cachedToolchainSummary

	digestHits   int
	digestMisses int
	oleanHits    int
	oleanMisses  int
	writes       int
}

var (
	_ fsutil.FileDigestCache                = (*persistentStampCache)(nil)
	_ workspace.OleanImportsCache           = (*persistentStampCache)(nil)
	_ toolchain.ToolchainDigestSummaryCache = (*persistentStampCache)(nil)
)

func newPersistentStampCache(ctx context.Context, st *store.Store) *persistentStampCache {
	if st == nil {
		return nil
	}
	if ctx == nil {
		ctx = context.Background()
	}
	return &persistentStampCache{
		ctx:            ctx,
		store:          st,
		loaded:         make(map[string]struct{}),
		entries:        make(map[string]cachedStampEntry),
		summaryEntries: make(map[string]cachedToolchainSummary),
	}
}

func (c *persistentStampCache) isCoveredLocked(cleanPath string) bool {
	if _, ok := c.entries[cleanPath]; ok {
		return true
	}
	if _, ok := c.loaded[cleanPath]; ok {
		return true
	}
	for _, pfx := range c.prefetchedDirs {
		if strings.HasPrefix(cleanPath, pfx) {
			return true
		}
	}
	return false
}

func (c *persistentStampCache) isDirPrefetchedLocked(pfx string) bool {
	for _, existing := range c.prefetchedDirs {
		if strings.HasPrefix(pfx, existing) {
			return true
		}
	}
	return false
}

type decodedStampRow struct {
	path  string
	entry cachedStampEntry
}

func decodeStampRow(row store.FileStamp, clean string) (cachedStampEntry, bool) {
	if row.SizeBytes < 0 {
		return cachedStampEntry{}, false
	}
	if meta, ok := decodeDigestStampJSON(row.ImportsJSON); ok {
		stamp := fsutil.NewStrictFileStamp(
			meta.Dev, row.Ino, row.SizeBytes,
			meta.MtimeSec, meta.MtimeNS, meta.CtimeSec, meta.CtimeNS,
		)
		if row.MtimeNS != stampMtimeUnixNano(stamp) {
			return cachedStampEntry{}, false
		}
		entry := cachedStampEntry{
			stamp:    stamp,
			hasStamp: true,
			hasOlean: meta.HasOlean,
			isV2:     meta.IsV2,
			imports:  meta.Imports,
		}
		if len(row.SHA256) == sha256.Size {
			copy(entry.digest[:], row.SHA256)
			entry.hasDigest = true
		}
		return entry, true
	}
	if strings.HasSuffix(clean, ".lean") {
		if _, ok := decodeLeanStampJSON(row.ImportsJSON); ok {
			// Preserve v:1 .lean header rows so a digest call on a shared path cannot
			// drop the cached Lean source header/import list.
			return cachedStampEntry{isLeanV1: true}, true
		}
	}
	return cachedStampEntry{}, false
}

func (c *persistentStampCache) growEntriesLocked(add int) {
	if add <= 0 {
		return
	}
	if len(c.entries) == 0 {
		c.entries = make(map[string]cachedStampEntry, add)
		return
	}
	if add > 32 && len(c.entries)*4 < add {
		grown := make(map[string]cachedStampEntry, len(c.entries)+add)
		for k, v := range c.entries {
			grown[k] = v
		}
		c.entries = grown
	}
}

func (c *persistentStampCache) commitDecodedLocked(decoded []decodedStampRow) {
	c.growEntriesLocked(len(decoded))
	for _, d := range decoded {
		if cur, exists := c.entries[d.path]; exists && cur.dirty {
			continue
		}
		c.entries[d.path] = d.entry
	}
}

// PrefetchDir loads all cached file_stamps strictly under dir in one read-only
// primary-key range scan. Repeated calls covering the same or nested directory
// are no-ops.
func (c *persistentStampCache) PrefetchDir(dir string) {
	if c == nil || c.store == nil || c.ctx.Err() != nil || dir == "" || strings.ContainsRune(dir, 0) {
		return
	}
	cleanDir := filepath.Clean(dir)
	pfx := dirPrefixWithSep(cleanDir)

	c.mu.Lock()
	covered := c.isDirPrefetchedLocked(pfx)
	c.mu.Unlock()
	if covered {
		return
	}

	var decoded []decodedStampRow
	if err := c.store.VisitFileStampsByPrefix(c.ctx, cleanDir, func(row store.FileStamp) {
		clean := filepath.Clean(row.Path)
		if entry, ok := decodeStampRow(row, clean); ok {
			decoded = append(decoded, decodedStampRow{path: clean, entry: entry})
		}
	}); err != nil {
		return
	}

	c.mu.Lock()
	defer c.mu.Unlock()
	if !c.isDirPrefetchedLocked(pfx) {
		c.prefetchedDirs = append(c.prefetchedDirs, pfx)
	}
	c.commitDecodedLocked(decoded)
}

// PrefetchPaths loads cached file_stamps rows for paths not already fetched in
// a single batched read-only snapshot transaction.
func (c *persistentStampCache) PrefetchPaths(paths []string) {
	if c == nil || c.store == nil || len(paths) == 0 || c.ctx.Err() != nil {
		return
	}
	c.mu.Lock()
	var missing []string
	if len(paths) == 1 {
		if p := paths[0]; p != "" && !strings.ContainsRune(p, 0) {
			clean := filepath.Clean(p)
			if !c.isCoveredLocked(clean) {
				missing = []string{clean}
			}
		}
	} else {
		seen := make(map[string]struct{}, len(paths))
		missing = make([]string, 0, len(paths))
		for _, p := range paths {
			if p == "" || strings.ContainsRune(p, 0) {
				continue
			}
			clean := filepath.Clean(p)
			if _, dup := seen[clean]; dup {
				continue
			}
			if c.isCoveredLocked(clean) {
				continue
			}
			seen[clean] = struct{}{}
			missing = append(missing, clean)
		}
	}
	c.mu.Unlock()

	if len(missing) == 0 {
		return
	}
	var decoded []decodedStampRow
	if err := c.store.VisitFileStamps(c.ctx, missing, func(row store.FileStamp) {
		if entry, ok := decodeStampRow(row, row.Path); ok {
			if decoded == nil {
				decoded = make([]decodedStampRow, 0, len(missing))
			}
			decoded = append(decoded, decodedStampRow{path: row.Path, entry: entry})
		}
	}); err != nil {
		return
	}

	c.mu.Lock()
	defer c.mu.Unlock()
	c.commitDecodedLocked(decoded)
	if len(decoded) < len(missing) {
		for _, p := range missing {
			if _, ok := c.entries[p]; !ok {
				c.loaded[p] = struct{}{}
			}
		}
	}
}

func (c *persistentStampCache) ensureLoaded(clean string) {
	c.mu.Lock()
	covered := c.isCoveredLocked(clean)
	c.mu.Unlock()
	if covered {
		return
	}
	c.PrefetchPaths([]string{clean})
}

func (c *persistentStampCache) LookupDigest(path string, stamp fsutil.StrictFileStamp) (fsutil.Hash256, bool) {
	if c == nil || path == "" || strings.ContainsRune(path, 0) || stamp.Size() < 0 {
		return fsutil.Hash256{}, false
	}
	clean := filepath.Clean(path)
	c.ensureLoaded(clean)

	c.mu.Lock()
	defer c.mu.Unlock()
	if entry, ok := c.entries[clean]; ok && entry.hasStamp && entry.hasDigest && entry.stamp == stamp {
		c.digestHits++
		return entry.digest, true
	}
	c.digestMisses++
	return fsutil.Hash256{}, false
}

func (c *persistentStampCache) StoreDigest(path string, stamp fsutil.StrictFileStamp, sum fsutil.Hash256) {
	if c == nil || path == "" || strings.ContainsRune(path, 0) || stamp.Size() < 0 {
		return
	}
	clean := filepath.Clean(path)
	c.ensureLoaded(clean)

	c.mu.Lock()
	defer c.mu.Unlock()
	cur, exists := c.entries[clean]
	if exists && cur.isLeanV1 {
		return
	}
	if exists && cur.hasStamp && cur.stamp == stamp {
		if cur.hasDigest && cur.digest == sum {
			return
		}
		cur.hasDigest = true
		cur.digest = sum
		cur.dirty = true
		c.entries[clean] = cur
		return
	}
	c.entries[clean] = cachedStampEntry{
		stamp:     stamp,
		hasStamp:  true,
		hasDigest: true,
		digest:    sum,
		dirty:     true,
	}
}

func (c *persistentStampCache) LookupOleanImports(path string, stamp fsutil.StrictFileStamp) ([]string, bool, bool) {
	if c == nil || path == "" || strings.ContainsRune(path, 0) || stamp.Size() < 0 {
		return nil, false, false
	}
	clean := filepath.Clean(path)
	c.ensureLoaded(clean)

	c.mu.Lock()
	defer c.mu.Unlock()
	if entry, ok := c.entries[clean]; ok && entry.hasStamp && entry.hasOlean && entry.stamp == stamp {
		c.oleanHits++
		return slices.Clone(entry.imports), entry.isV2, true
	}
	c.oleanMisses++
	return nil, false, false
}

func (c *persistentStampCache) StoreOleanImports(path string, stamp fsutil.StrictFileStamp, imports []string, isV2 bool) {
	if c == nil || path == "" || strings.ContainsRune(path, 0) || stamp.Size() < 0 {
		return
	}
	clean := filepath.Clean(path)
	c.ensureLoaded(clean)

	c.mu.Lock()
	defer c.mu.Unlock()
	cur, exists := c.entries[clean]
	if exists && cur.isLeanV1 {
		return
	}
	if exists && cur.hasStamp && cur.stamp == stamp {
		if cur.hasOlean && cur.isV2 == isV2 && slices.Equal(cur.imports, imports) {
			return
		}
		cur.hasOlean = true
		cur.isV2 = isV2
		cur.imports = slices.Clone(imports)
		cur.dirty = true
		c.entries[clean] = cur
		return
	}
	c.entries[clean] = cachedStampEntry{
		stamp:    stamp,
		hasStamp: true,
		hasOlean: true,
		isV2:     isV2,
		imports:  slices.Clone(imports),
		dirty:    true,
	}
}

func (c *persistentStampCache) ensureSummaryLoaded(key string) {
	if c == nil || c.store == nil || c.ctx.Err() != nil {
		return
	}
	c.mu.Lock()
	_, loaded := c.loaded[key]
	c.mu.Unlock()
	if loaded {
		return
	}
	rows, err := c.store.LoadFileStamps(c.ctx, []string{key})
	if err != nil {
		return
	}
	c.mu.Lock()
	defer c.mu.Unlock()
	c.loaded[key] = struct{}{}
	if cur, exists := c.summaryEntries[key]; exists && cur.dirty {
		return
	}
	row, ok := rows[key]
	if !ok || len(row.SHA256) != sha256.Size {
		return
	}
	if stampHash, decOK := decodeToolchainSummaryJSON(row.ImportsJSON); decOK {
		c.summaryEntries[key] = cachedToolchainSummary{
			stampHash: stampHash,
			digest:    fsutil.Hash256(row.SHA256),
		}
	}
}

func (c *persistentStampCache) LookupToolchainSummary(realSys string, stampHash fsutil.Hash256) (fsutil.Hash256, bool) {
	if c == nil || realSys == "" || strings.ContainsRune(realSys, 0) {
		return fsutil.Hash256{}, false
	}
	key := toolchainSummaryRowKey(realSys)
	c.ensureSummaryLoaded(key)

	c.mu.Lock()
	defer c.mu.Unlock()
	if entry, ok := c.summaryEntries[key]; ok && entry.stampHash == stampHash {
		c.digestHits++
		return entry.digest, true
	}
	c.digestMisses++
	return fsutil.Hash256{}, false
}

func (c *persistentStampCache) StoreToolchainSummary(realSys string, stampHash, digest fsutil.Hash256) {
	if c == nil || realSys == "" || strings.ContainsRune(realSys, 0) {
		return
	}
	key := toolchainSummaryRowKey(realSys)
	c.ensureSummaryLoaded(key)

	c.mu.Lock()
	defer c.mu.Unlock()
	if cur, exists := c.summaryEntries[key]; exists && cur.stampHash == stampHash && cur.digest == digest {
		return
	}
	c.summaryEntries[key] = cachedToolchainSummary{
		stampHash: stampHash,
		digest:    digest,
		dirty:     true,
	}
}

// flush persists all newly created or merged v:2 entries inside one SQLite
// IMMEDIATE transaction and enforces store.DefaultMaxFileStamps bounding.
func (c *persistentStampCache) flush(ctx context.Context) int {
	if c == nil || c.store == nil || ctx.Err() != nil {
		return 0
	}
	c.mu.Lock()
	dirtyPaths := make([]string, 0)
	for path, entry := range c.entries {
		if !entry.dirty || entry.isLeanV1 || !entry.hasStamp || (!entry.hasDigest && !entry.hasOlean) {
			continue
		}
		dirtyPaths = append(dirtyPaths, path)
	}
	var dirtySummaryKeys []string
	for key, entry := range c.summaryEntries {
		if entry.dirty {
			dirtySummaryKeys = append(dirtySummaryKeys, key)
		}
	}
	if len(dirtyPaths) == 0 && len(dirtySummaryKeys) == 0 {
		c.mu.Unlock()
		return 0
	}
	// Primary-key order minimizes SQLite B-tree page splits during bulk upsert.
	slices.Sort(dirtyPaths)
	slices.Sort(dirtySummaryKeys)
	type flushedSnap struct {
		path  string
		entry cachedStampEntry
	}
	snaps := make([]flushedSnap, 0, len(dirtyPaths))
	summarySnaps := make(map[string]cachedToolchainSummary, len(dirtySummaryKeys))
	batch := make([]store.FileStamp, 0, len(dirtyPaths)+len(dirtySummaryKeys))
	for _, path := range dirtyPaths {
		entry := c.entries[path]
		rawJSON, ok := encodeDigestStampJSON(entry)
		if !ok {
			continue
		}
		var sha []byte
		if entry.hasDigest {
			sha = append([]byte(nil), entry.digest[:]...)
		} else {
			sha = []byte{}
		}
		batch = append(batch, store.FileStamp{
			Path:        path,
			SizeBytes:   entry.stamp.Size(),
			MtimeNS:     stampMtimeUnixNano(entry.stamp),
			Ino:         entry.stamp.Ino(),
			SHA256:      sha,
			ImportsJSON: rawJSON,
		})
		snaps = append(snaps, flushedSnap{path: path, entry: entry})
	}
	for _, key := range dirtySummaryKeys {
		entry := c.summaryEntries[key]
		batch = append(batch, store.FileStamp{
			Path:        key,
			SHA256:      append([]byte(nil), entry.digest[:]...),
			ImportsJSON: encodeToolchainSummaryJSON(entry.stampHash),
		})
		summarySnaps[key] = entry
	}
	c.mu.Unlock()

	if len(batch) == 0 {
		return 0
	}
	if err := c.store.UpsertFileStamps(ctx, batch); err != nil {
		return 0
	}
	_, _ = c.store.PruneFileStamps(ctx, store.DefaultMaxFileStamps)

	c.mu.Lock()
	for _, s := range snaps {
		cur, exists := c.entries[s.path]
		if !exists || !cur.dirty || cur.stamp != s.entry.stamp {
			continue
		}
		if cur.hasDigest == s.entry.hasDigest && cur.digest == s.entry.digest &&
			cur.hasOlean == s.entry.hasOlean && cur.isV2 == s.entry.isV2 &&
			slices.Equal(cur.imports, s.entry.imports) {
			cur.dirty = false
			c.entries[s.path] = cur
		}
	}
	for key, prev := range summarySnaps {
		if cur, exists := c.summaryEntries[key]; exists && cur.dirty &&
			cur.stampHash == prev.stampHash && cur.digest == prev.digest {
			cur.dirty = false
			c.summaryEntries[key] = cur
		}
	}
	c.writes += len(batch)
	c.mu.Unlock()
	return len(batch)
}

func (c *persistentStampCache) snapshotInto(m *stampMetrics) {
	if c == nil || m == nil {
		return
	}
	c.mu.Lock()
	defer c.mu.Unlock()
	m.digestHits += c.digestHits
	m.digestMisses += c.digestMisses
	m.oleanHits += c.oleanHits
	m.oleanMisses += c.oleanMisses
	m.hits += c.digestHits + c.oleanHits
	m.misses += c.digestMisses + c.oleanMisses
	m.writes += c.writes
}
