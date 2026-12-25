package fsutil

import (
	"bytes"
	"context"
	"errors"
	"io/fs"
	"math"
	"os"
	"path/filepath"
	"runtime"
	"sync"
	"testing"
	"time"
)

func TestStrictHashSameSizeSameMtimeAndTreeErrors(t *testing.T) {
	// A reused inode in the same ctime tick can match an entry left by an earlier run.
	resetStrictContentCacheForTest(t)
	dir := t.TempDir()
	p := filepath.Join(dir, "asset.txt")
	if err := os.WriteFile(p, []byte("aaaa"), 0o644); err != nil {
		t.Fatal(err)
	}
	fixed := time.Unix(1700000000, 123456789)
	_ = os.Chtimes(p, fixed, fixed)

	entries1, err := CollectDirTree(dir, nil)
	if err != nil {
		t.Fatal(err)
	}
	var b1, b2 bytes.Buffer
	if err := WriteTreeFileHashesWithOptions(&b1, entries1, true, HashOptions{}); err != nil {
		t.Fatal(err)
	}

	if err := os.WriteFile(p, []byte("bbbb"), 0o644); err != nil {
		t.Fatal(err)
	}
	_ = os.Chtimes(p, fixed, fixed)
	// The kernel sets ctime from a coarse clock, so a same-size overwrite can land in the same
	// ctime tick as the first stamp. Where strict stamps exist, re-touch until the kernel records
	// a new ctime; the edit is only detectable once the stamp differs, and mtime and size stay the
	// same throughout. Other platforms have no stamp and always hash content.
	if oldStamp, ok := StrictStampFromStat(entries1[0].Info); ok {
		for deadline := time.Now().Add(5 * time.Second); ; {
			st, err := os.Stat(p)
			if err != nil {
				t.Fatal(err)
			}
			if cur, ok := StrictStampFromStat(st); ok && cur != oldStamp {
				break
			}
			if time.Now().After(deadline) {
				t.Fatal("test setup: ctime never advanced after overwrite")
			}
			_ = os.Chtimes(p, fixed, fixed)
		}
	}
	entries2, err := CollectDirTree(dir, nil)
	if err != nil {
		t.Fatal(err)
	}
	if err := WriteTreeFileHashesWithOptions(&b2, entries2, true, HashOptions{}); err != nil {
		t.Fatal(err)
	}
	if bytes.Equal(b1.Bytes(), b2.Bytes()) {
		t.Fatal("strict tree hash must detect same-size/same-mtime content edit")
	}

	if os.Geteuid() != 0 {
		sub := filepath.Join(dir, "unreadable")
		if err := os.MkdirAll(sub, 0o700); err != nil {
			t.Fatal(err)
		}
		if err := os.Chmod(sub, 0o000); err != nil {
			t.Fatal(err)
		}
		defer func() { _ = os.Chmod(sub, 0o700) }()
		if _, err := CollectDirTree(dir, nil); err == nil {
			t.Fatal("expected CollectDirTree to fail loudly on unreadable subdirectory")
		}
	}
}

func TestAtomicJSONAndLock(t *testing.T) {
	dir := t.TempDir()
	dst := filepath.Join(dir, "sub", "meta.json")
	if err := WriteJSONAtomic(dst, map[string]int{"v": 2}); err != nil {
		t.Fatal(err)
	}
	raw, err := os.ReadFile(dst)
	if err != nil || !bytes.Contains(raw, []byte(`"v": 2`)) {
		t.Fatalf("unexpected written json: %q err=%v", raw, err)
	}

	lockPath := filepath.Join(dir, "l.lock")
	unlock, err := AcquireFileLock(context.Background(), lockPath)
	if err != nil {
		t.Fatal(err)
	}
	waitCtx, cancel := context.WithTimeout(context.Background(), 60*time.Millisecond)
	defer cancel()
	if _, err := AcquireFileLock(waitCtx, lockPath); !errors.Is(err, context.DeadlineExceeded) {
		unlock()
		t.Fatalf("contended AcquireFileLock err = %v, want context.DeadlineExceeded", err)
	}
	unlock()
	unlock2, err := AcquireFileLock(context.Background(), lockPath)
	if err != nil {
		t.Fatalf("re-acquire after unlock failed: %v", err)
	}
	unlock2()
}

func TestStrictContentCacheBoundedEviction(t *testing.T) {
	strictContentMu.Lock()
	prev := strictContentCache
	strictContentCache = make(map[strictContentKey]Hash256, 1024)
	strictContentMu.Unlock()
	t.Cleanup(func() {
		strictContentMu.Lock()
		strictContentCache = prev
		strictContentMu.Unlock()
	})

	const testCap = 1024
	for i := 0; i < testCap; i++ {
		k := strictContentKey{dev: 1, ino: uint64(i + 1), size: 64}
		putStrictContentCacheWithCap(k, Hash256{byte(i)}, testCap)
	}
	// Duplicate insert at exact cap must not trigger spurious eviction.
	dupKey := strictContentKey{dev: 1, ino: 1, size: 64}
	putStrictContentCacheWithCap(dupKey, Hash256{0}, testCap)
	strictContentMu.Lock()
	atCapLen := len(strictContentCache)
	strictContentMu.Unlock()
	if atCapLen != testCap {
		t.Fatalf("duplicate insert at cap changed size to %d, want %d", atCapLen, testCap)
	}

	// Single overflow rotates retained entries into a fresh map dropping 25% (256 entries).
	firstOverflow := strictContentKey{dev: 1, ino: uint64(testCap + 1), size: 64}
	putStrictContentCacheWithCap(firstOverflow, Hash256{1}, testCap)
	wantAfterOne := testCap - testCap/4 + 1
	strictContentMu.Lock()
	afterOneLen := len(strictContentCache)
	_, firstOK := strictContentCache[firstOverflow]
	strictContentMu.Unlock()
	if afterOneLen != wantAfterOne {
		t.Fatalf("after first overflow len = %d, want %d (partial 25%% eviction)", afterOneLen, wantAfterOne)
	}
	if !firstOK {
		t.Fatalf("expected newly inserted overflow key to remain cached")
	}

	// Sustained overflow keeps size bounded <= testCap without dropping below 75%.
	const extra = 600
	for i := 1; i <= extra; i++ {
		k := strictContentKey{dev: 1, ino: uint64(testCap + 1 + i), size: 64}
		putStrictContentCacheWithCap(k, Hash256{byte(i)}, testCap)
		strictContentMu.Lock()
		n := len(strictContentCache)
		strictContentMu.Unlock()
		if n > testCap {
			t.Fatalf("strictContentCache size = %d exceeded cap %d at step %d", n, testCap, i)
		}
		if n < testCap-testCap/4+1 {
			t.Fatalf("strictContentCache size = %d dropped below retained 75%% watermark %d", n, testCap-testCap/4+1)
		}
	}

	lastKey := strictContentKey{dev: 1, ino: uint64(testCap + 1 + extra), size: 64}
	strictContentMu.Lock()
	_, ok := strictContentCache[lastKey]
	strictContentMu.Unlock()
	if !ok {
		t.Fatalf("expected most recent key to remain cached after partial eviction")
	}
}

func TestStrictStampFromStat(t *testing.T) {
	if _, ok := StrictStampFromStat(nil); ok {
		t.Fatal("expected StrictStampFromStat(nil) to return false")
	}
	dir := t.TempDir()
	p := filepath.Join(dir, "sample.olean")
	if err := os.WriteFile(p, []byte("aaaa"), 0o600); err != nil {
		t.Fatal(err)
	}
	st1, err := os.Stat(p)
	if err != nil {
		t.Fatal(err)
	}
	s1, ok1 := StrictStampFromStat(st1)
	if runtime.GOOS == "linux" || runtime.GOOS == "darwin" {
		if !ok1 {
			t.Fatalf("expected StrictStampFromStat to succeed on %s", runtime.GOOS)
		}
		if err := os.WriteFile(p, []byte("bbbbbb"), 0o600); err != nil {
			t.Fatal(err)
		}
		st2, err := os.Stat(p)
		if err != nil {
			t.Fatal(err)
		}
		s2, ok2 := StrictStampFromStat(st2)
		if !ok2 {
			t.Fatalf("expected StrictStampFromStat(updated) to succeed on %s", runtime.GOOS)
		}
		if s1 == s2 {
			t.Fatal("expected StrictStampFromStat to change after write")
		}
		rebuilt := NewStrictFileStamp(
			s2.Dev(), s2.Ino(), s2.Size(),
			s2.MtimeSec(), s2.MtimeNsec(),
			s2.CtimeSec(), s2.CtimeNsec(),
		)
		if rebuilt != s2 {
			t.Fatalf("NewStrictFileStamp round-trip mismatch: got %+v want %+v", rebuilt, s2)
		}
	}
	// Directories are never regular files and must not produce StrictFileStamp.
	dirInfo, err := os.Stat(dir)
	if err != nil {
		t.Fatal(err)
	}
	if _, ok := StrictStampFromStat(dirInfo); ok {
		t.Fatal("expected StrictStampFromStat on directory to return false")
	}
}

type memDigestCache struct {
	mu      sync.Mutex
	entries map[string]struct {
		stamp StrictFileStamp
		sum   Hash256
	}
	hits   int
	misses int
	stores int
}

func newMemDigestCache() *memDigestCache {
	return &memDigestCache{
		entries: make(map[string]struct {
			stamp StrictFileStamp
			sum   Hash256
		}),
	}
}

func (m *memDigestCache) PrefetchDir(string)     {}
func (m *memDigestCache) PrefetchPaths([]string) {}
func (m *memDigestCache) LookupDigest(path string, stamp StrictFileStamp) (Hash256, bool) {
	m.mu.Lock()
	defer m.mu.Unlock()
	if e, ok := m.entries[filepath.Clean(path)]; ok && e.stamp == stamp {
		m.hits++
		return e.sum, true
	}
	m.misses++
	return Hash256{}, false
}
func (m *memDigestCache) StoreDigest(path string, stamp StrictFileStamp, sum Hash256) {
	m.mu.Lock()
	defer m.mu.Unlock()
	m.stores++
	m.entries[filepath.Clean(path)] = struct {
		stamp StrictFileStamp
		sum   Hash256
	}{stamp: stamp, sum: sum}
}

func resetStrictContentCacheForTest(t *testing.T) {
	t.Helper()
	strictContentMu.Lock()
	prev := strictContentCache
	strictContentCache = make(map[strictContentKey]Hash256, 1024)
	strictContentMu.Unlock()
	t.Cleanup(func() {
		strictContentMu.Lock()
		strictContentCache = prev
		strictContentMu.Unlock()
	})
}

func TestFileDigestCacheEquivalenceBypassAndTOCTOU(t *testing.T) {
	if runtime.GOOS != "linux" && runtime.GOOS != "darwin" {
		t.Skip("StrictFileStamp requires linux or darwin")
	}
	resetStrictContentCacheForTest(t)

	dir := t.TempDir()
	// Create enough files to also exercise parallel stat and parallel hashing pools.
	for i := 0; i < 80; i++ {
		name := filepath.Join(dir, "sub", "f"+string(rune('a'+i/26))+string(rune('a'+i%26))+".bin")
		if err := os.MkdirAll(filepath.Dir(name), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(name, []byte{byte(i), byte(i * 3), 'x', 'y'}, 0o644); err != nil {
			t.Fatal(err)
		}
	}
	entries, err := CollectDirTree(dir, nil)
	if err != nil {
		t.Fatal(err)
	}
	if len(entries) != 80 {
		t.Fatalf("got %d entries, want 80", len(entries))
	}
	time.Sleep(coarseCtimeMargin + 10*time.Millisecond)

	// Ground truth uncached digest framing (NoCache: true, nil cache).
	var golden bytes.Buffer
	if err := WriteTreeFileHashesWithOptions(&golden, entries, true, HashOptions{NoCache: true}); err != nil {
		t.Fatal(err)
	}

	// Cold run populates persistent cache (80 misses, 80 stores).
	cache := newMemDigestCache()
	var cold bytes.Buffer
	if err := WriteTreeFileHashesWithOptions(&cold, entries, true, HashOptions{Cache: cache}); err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(cold.Bytes(), golden.Bytes()) {
		t.Fatal("cold cached framing differed from uncached golden bytes")
	}
	if cache.misses != 80 || cache.stores != 80 || cache.hits != 0 {
		t.Fatalf("cold stats = (hits=%d misses=%d stores=%d), want (0, 80, 80)",
			cache.hits, cache.misses, cache.stores)
	}

	// Reset in-memory strictContentCache to simulate a fresh subprocess.
	strictContentMu.Lock()
	strictContentCache = make(map[strictContentKey]Hash256, 1024)
	strictContentMu.Unlock()

	cache.hits, cache.misses, cache.stores = 0, 0, 0
	var warm bytes.Buffer
	if err := WriteTreeFileHashesWithOptions(&warm, entries, true, HashOptions{Cache: cache}); err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(warm.Bytes(), golden.Bytes()) {
		t.Fatal("warm persistent cache hit framing differed from golden bytes")
	}
	if cache.hits != 80 || cache.misses != 0 || cache.stores != 0 {
		t.Fatalf("warm stats = (hits=%d misses=%d stores=%d), want (80, 0, 0)",
			cache.hits, cache.misses, cache.stores)
	}

	// Plant a poison digest in BOTH in-memory and persistent cache for entries[0].
	targetPath := entries[0].Path
	targetStamp, ok := StrictStampFromStat(entries[0].Info)
	if !ok {
		t.Fatal("expected StrictStampFromStat to succeed")
	}
	poison := Hash256{0xde, 0xad, 0xbe, 0xef}
	cache.StoreDigest(targetPath, targetStamp, poison)
	strictContentMu.Lock()
	strictContentCache[strictContentKey(targetStamp)] = poison
	strictContentMu.Unlock()

	// NoCache: true MUST bypass both caches and return the live golden digest.
	realSum, err := StrictHashFile(targetPath)
	if err != nil {
		t.Fatal(err)
	}
	bypassSum, err := StrictHashFileWithOptions(targetPath, entries[0].Info, HashOptions{Cache: cache, NoCache: true})
	if err != nil {
		t.Fatal(err)
	}
	if bypassSum != realSum {
		t.Fatalf("NoCache returned cached poison %x instead of live %x", bypassSum, realSum)
	}
	var bypassBuf bytes.Buffer
	if err := WriteTreeFileHashesWithOptions(&bypassBuf, entries, true, HashOptions{Cache: cache, NoCache: true}); err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(bypassBuf.Bytes(), golden.Bytes()) {
		t.Fatal("WriteTreeFileHashesWithOptions(NoCache: true) must bypass both caches")
	}

	// TOCTOU safety: stale pre-read FileInfo captured before an overwrite must NOT store into cache.
	stalePath := filepath.Join(t.TempDir(), "race.bin")
	if err := os.WriteFile(stalePath, []byte("aaaa"), 0o644); err != nil {
		t.Fatal(err)
	}
	fixed := time.Unix(1700000000, 123456789)
	_ = os.Chtimes(stalePath, fixed, fixed)
	staleInfo, err := os.Stat(stalePath)
	if err != nil {
		t.Fatal(err)
	}
	// Overwrite with a different size and restore the same mtime. A same-size overwrite can land
	// in the same coarse ctime tick and leave the stamp unchanged, so the size change keeps the
	// stale stamp distinct from the live file on every run.
	if err := os.WriteFile(stalePath, []byte("bbbbb"), 0o644); err != nil {
		t.Fatal(err)
	}
	_ = os.Chtimes(stalePath, fixed, fixed)
	liveInfo, err := os.Stat(stalePath)
	if err != nil {
		t.Fatal(err)
	}
	staleStamp, staleOK := StrictStampFromStat(staleInfo)
	liveStamp, liveOK := StrictStampFromStat(liveInfo)
	if !staleOK || !liveOK || staleStamp == liveStamp {
		t.Fatal("test setup: overwrite must change the strict stamp")
	}

	strictContentMu.Lock()
	strictContentCache = make(map[strictContentKey]Hash256, 1024)
	strictContentMu.Unlock()
	raceCache := newMemDigestCache()
	gotSum, err := StrictHashFileWithOptions(stalePath, staleInfo, HashOptions{Cache: raceCache})
	if err != nil {
		t.Fatal(err)
	}
	wantSum, err := StrictHashFile(stalePath)
	if err != nil {
		t.Fatal(err)
	}
	if gotSum != wantSum {
		t.Fatalf("got sum %x, want live sum %x", gotSum, wantSum)
	}
	if raceCache.stores != 0 {
		t.Fatalf("TOCTOU overwrite must NOT be cached under stale stamp, got stores=%d", raceCache.stores)
	}

	// Atomic rename (different inode, identical bytes/size/mtime) invalidates the stamp.
	inoDir := t.TempDir()
	inoFile := filepath.Join(inoDir, "mod.olean")
	if err := os.WriteFile(inoFile, []byte("v1--"), 0o644); err != nil {
		t.Fatal(err)
	}
	_ = os.Chtimes(inoFile, fixed, fixed)
	inoInfo1, err := os.Stat(inoFile)
	if err != nil {
		t.Fatal(err)
	}
	inoCache := newMemDigestCache()
	sum1, err := StrictHashFileWithOptions(inoFile, inoInfo1, HashOptions{Cache: inoCache})
	if err != nil {
		t.Fatal(err)
	}
	tmpNew := filepath.Join(inoDir, "mod.olean.tmp")
	if err := os.WriteFile(tmpNew, []byte("v2--"), 0o644); err != nil {
		t.Fatal(err)
	}
	_ = os.Chtimes(tmpNew, fixed, fixed)
	if err := os.Rename(tmpNew, inoFile); err != nil {
		t.Fatal(err)
	}
	inoInfo2, err := os.Stat(inoFile)
	if err != nil {
		t.Fatal(err)
	}
	sum2, err := StrictHashFileWithOptions(inoFile, inoInfo2, HashOptions{Cache: inoCache})
	if err != nil {
		t.Fatal(err)
	}
	if sum1 == sum2 {
		t.Fatal("atomic inode replacement must invalidate cached digest")
	}
}

func TestHashAndCacheSkipsFreshCtime(t *testing.T) {
	if runtime.GOOS != "linux" && runtime.GOOS != "darwin" {
		t.Skip("StrictFileStamp requires linux or darwin")
	}
	resetStrictContentCacheForTest(t)

	p := filepath.Join(t.TempDir(), "fresh.bin")
	fixed := time.Unix(1700000000, 123456789)
	if err := os.WriteFile(p, []byte("aaaa"), 0o644); err != nil {
		t.Fatal(err)
	}
	_ = os.Chtimes(p, fixed, fixed)
	info1, err := os.Stat(p)
	if err != nil {
		t.Fatal(err)
	}
	cache := newMemDigestCache()
	sum1, err := StrictHashFileWithOptions(p, info1, HashOptions{Cache: cache})
	if err != nil {
		t.Fatal(err)
	}
	if cache.stores != 0 {
		t.Fatalf("freshly written file stored in persistent cache (stores=%d)", cache.stores)
	}
	k, ok := strictKeyFromStat(info1)
	if !ok {
		t.Fatal("expected strictKeyFromStat to succeed")
	}
	strictContentMu.Lock()
	_, inMem := strictContentCache[k]
	strictContentMu.Unlock()
	if inMem {
		t.Fatal("freshly written file stored in in-memory cache within coarse ctime margin")
	}

	if err := os.WriteFile(p, []byte("bbbb"), 0o644); err != nil {
		t.Fatal(err)
	}
	_ = os.Chtimes(p, fixed, fixed)
	info2, err := os.Stat(p)
	if err != nil {
		t.Fatal(err)
	}
	sum2, err := StrictHashFileWithOptions(p, info2, HashOptions{Cache: cache})
	if err != nil {
		t.Fatal(err)
	}
	if sum2 == sum1 {
		t.Fatal("same-tick same-size overwrite returned stale cached digest")
	}

	time.Sleep(coarseCtimeMargin + 10*time.Millisecond)
	sum3, err := StrictHashFileWithOptions(p, info2, HashOptions{Cache: cache})
	if err != nil {
		t.Fatal(err)
	}
	if sum3 != sum2 {
		t.Fatalf("digest mismatch after margin: %x != %x", sum3, sum2)
	}
	if cache.stores != 1 {
		t.Fatalf("aged file stores = %d, want 1", cache.stores)
	}
}

// fakeInfo is an fs.FileInfo whose Sys() value is controlled by the test.
type fakeInfo struct {
	size int64
	sys  any
}

func (f fakeInfo) Name() string       { return "fake" }
func (f fakeInfo) Size() int64        { return f.size }
func (f fakeInfo) Mode() fs.FileMode  { return 0 }
func (f fakeInfo) ModTime() time.Time { return time.Time{} }
func (f fakeInfo) IsDir() bool        { return false }
func (f fakeInfo) Sys() any           { return f.sys }

func TestStatInodeFallbacks(t *testing.T) {
	cases := []struct {
		name string
		info fs.FileInfo
		want InodeMeta
	}{
		{"nil", nil, InodeMeta{}},
		{"no stat", fakeInfo{size: 4096}, InodeMeta{Nlink: 1, AllocBytes: 4096}},
		{"negative size", fakeInfo{size: -1}, InodeMeta{Nlink: 1}},
	}
	for _, tc := range cases {
		if got := StatInode(tc.info); got != tc.want {
			t.Errorf("%s: StatInode = %+v, want %+v", tc.name, got, tc.want)
		}
	}

	p := filepath.Join(t.TempDir(), "f")
	if err := os.WriteFile(p, bytes.Repeat([]byte("x"), 8192), 0o644); err != nil {
		t.Fatal(err)
	}
	info, err := os.Lstat(p)
	if err != nil {
		t.Fatal(err)
	}
	m := StatInode(info)
	if runtime.GOOS == "windows" || runtime.GOOS == "plan9" || runtime.GOOS == "js" || runtime.GOOS == "wasip1" {
		if m != (InodeMeta{Nlink: 1, AllocBytes: 8192}) {
			t.Fatalf("non-unix StatInode = %+v", m)
		}
		return
	}
	if !m.Valid || m.Ino == 0 || m.Nlink != 1 || m.AllocBytes <= 0 {
		t.Fatalf("unix StatInode = %+v, want valid inode with nlink 1 and positive alloc", m)
	}
}

func TestBytesToMiB(t *testing.T) {
	const mib = int64(1024 * 1024)
	cases := []struct {
		in, round, ceil int64
	}{
		{math.MinInt64, 0, 0},
		{-1, 0, 0},
		{0, 0, 0},
		{1, 0, 1},
		{mib/2 - 1, 0, 1},
		{mib / 2, 1, 1},
		{mib, 1, 1},
		{mib + 1, 1, 2},
		{mib + mib/2 - 1, 1, 2},
		{mib + mib/2, 2, 2},
		{math.MaxInt64 - mib + 2, math.MaxInt64 / mib, math.MaxInt64 / mib},
		{math.MaxInt64, math.MaxInt64/mib + 1, math.MaxInt64 / mib},
	}
	for _, tc := range cases {
		if got := BytesToMiBRound(tc.in); got != tc.round {
			t.Errorf("BytesToMiBRound(%d) = %d, want %d", tc.in, got, tc.round)
		}
		if got := BytesToMiBCeil(tc.in); got != tc.ceil {
			t.Errorf("BytesToMiBCeil(%d) = %d, want %d", tc.in, got, tc.ceil)
		}
	}
}
