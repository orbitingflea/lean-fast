package fsutil

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"io/fs"
	"math"
	"os"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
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
	if err := WriteTreeFileHashesWithOptions(&b1, entries1, HashOptions{}); err != nil {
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
	if err := WriteTreeFileHashesWithOptions(&b2, entries2, HashOptions{}); err != nil {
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

	canceledCtx, cancelNow := context.WithCancel(context.Background())
	cancelNow()
	canceledLock := filepath.Join(dir, "canceled.lock")
	if _, err := AcquireFileLock(canceledCtx, canceledLock); !errors.Is(err, context.Canceled) {
		t.Fatalf("canceled AcquireFileLock err = %v, want context.Canceled", err)
	}
	if _, err := os.Stat(canceledLock); !os.IsNotExist(err) {
		t.Fatalf("canceled AcquireFileLock created lock file: err=%v", err)
	}
	if ErrFlockUnsupported == nil {
		t.Fatal("ErrFlockUnsupported must be non-nil")
	}

	const workers = 16
	var (
		inFlight atomic.Int32
		entered  int
		wg       sync.WaitGroup
	)
	start := make(chan struct{})
	for range workers {
		wg.Go(func() {
			<-start
			u, err := AcquireFileLock(context.Background(), lockPath)
			if err != nil {
				t.Errorf("concurrent AcquireFileLock failed: %v", err)
				return
			}
			defer u()
			if cur := inFlight.Add(1); cur != 1 {
				t.Errorf("AcquireFileLock allowed %d concurrent holders", cur)
			}
			entered++
			time.Sleep(time.Millisecond)
			inFlight.Add(-1)
		})
	}
	close(start)
	wg.Wait()
	if entered != workers {
		t.Fatalf("concurrent AcquireFileLock entered = %d, want %d", entered, workers)
	}
}

func TestStrictContentCacheBoundedEviction(t *testing.T) {
	resetStrictContentCacheForTest(t)

	const testCap = 1024
	for i := 0; i < testCap; i++ {
		k := StrictFileStamp{dev: 1, ino: uint64(i + 1), size: 64}
		putStrictContentCacheWithCap(k, Hash256{byte(i)}, testCap)
	}
	// Duplicate insert at exact cap must not trigger spurious eviction.
	dupKey := StrictFileStamp{dev: 1, ino: 1, size: 64}
	putStrictContentCacheWithCap(dupKey, Hash256{0}, testCap)
	strictContentMu.Lock()
	atCapLen := len(strictContentCache)
	strictContentMu.Unlock()
	if atCapLen != testCap {
		t.Fatalf("duplicate insert at cap changed size to %d, want %d", atCapLen, testCap)
	}

	// Single overflow rotates retained entries into a fresh map dropping 25% (256 entries).
	firstOverflow := StrictFileStamp{dev: 1, ino: uint64(testCap + 1), size: 64}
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
		k := StrictFileStamp{dev: 1, ino: uint64(testCap + 1 + i), size: 64}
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

	lastKey := StrictFileStamp{dev: 1, ino: uint64(testCap + 1 + extra), size: 64}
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
	strictContentCache = make(map[StrictFileStamp]Hash256, 1024)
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

	// Ground truth uncached digest framing (NoCache: true, nil cache).
	var golden bytes.Buffer
	if err := WriteTreeFileHashesWithOptions(&golden, entries, HashOptions{NoCache: true}); err != nil {
		t.Fatal(err)
	}

	// Cold run populates persistent cache (80 misses, 80 stores).
	cache := newMemDigestCache()
	var cold bytes.Buffer
	if err := WriteTreeFileHashesWithOptions(&cold, entries, HashOptions{Cache: cache}); err != nil {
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
	strictContentCache = make(map[StrictFileStamp]Hash256, 1024)
	strictContentMu.Unlock()

	cache.hits, cache.misses, cache.stores = 0, 0, 0
	var warm bytes.Buffer
	if err := WriteTreeFileHashesWithOptions(&warm, entries, HashOptions{Cache: cache}); err != nil {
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
	strictContentCache[targetStamp] = poison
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
	if err := WriteTreeFileHashesWithOptions(&bypassBuf, entries, HashOptions{Cache: cache, NoCache: true}); err != nil {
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
	strictContentCache = make(map[StrictFileStamp]Hash256, 1024)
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

	// Atomic rename (different inode, same size/mtime, different bytes) invalidates the stamp.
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

func TestWriteFramedAndFramedSHA256Parity(t *testing.T) {
	p := filepath.Join(t.TempDir(), "stamp.bin")
	if err := os.WriteFile(p, []byte("hello-world"), 0o644); err != nil {
		t.Fatal(err)
	}
	st, err := os.Stat(p)
	if err != nil {
		t.Fatal(err)
	}

	// Verify WriteFramed across empty, small, scratch-boundary (504/505/512), and multi-chunk lengths.
	for _, n := range []int{0, 1, 7, 503, 504, 505, 512, 1500} {
		payload := bytes.Repeat([]byte{byte(n%251 + 1)}, n)
		var got, want bytes.Buffer
		WriteFramed(&got, payload)
		var lenBuf [8]byte
		binary.BigEndian.PutUint64(lenBuf[:], uint64(len(payload)))
		want.Write(lenBuf[:])
		want.Write(payload)
		if !bytes.Equal(got.Bytes(), want.Bytes()) {
			t.Fatalf("WriteFramed(len=%d) mismatch: got %d bytes want %d bytes", n, got.Len(), want.Len())
		}
	}

	// Verify FramedSHA256 matches raw sha256 + WriteFramed/WriteUint64 across buffer flushes.
	ref := sha256.New()
	fw := AcquireFramedSHA256()
	defer fw.Release()

	strs := []string{
		"",
		"short",
		strings.Repeat("a", 4088),
		strings.Repeat("b", 4096),
		strings.Repeat("c", 9001),
	}
	for _, s := range strs {
		WriteFramed(ref, []byte(s))
		fw.WriteFramedString(s)
	}
	for _, b := range [][]byte{nil, {}, {0x42}, bytes.Repeat([]byte{0x7f}, 5000)} {
		WriteFramed(ref, b)
		fw.WriteFramed(b)
	}
	for _, v := range []bool{false, true} {
		var bv byte
		if v {
			bv = 1
		}
		WriteFramed(ref, []byte{bv})
		fw.WriteFramedBool(v)
	}
	for _, b := range []byte{0, 1, 255} {
		_, _ = ref.Write([]byte{b})
		fw.WriteRawByte(b)
		WriteFramed(ref, []byte{b})
		fw.WriteFramedByte(b)
	}
	for _, iv := range []int{0, 1, -42, 1234567} {
		WriteFramed(ref, []byte(strconv.Itoa(iv)))
		fw.WriteFramedInt(iv)
	}
	WriteUint64(ref, uint64(st.Size()))
	WriteUint64(ref, uint64(st.ModTime().UnixNano()))
	fw.WriteStatStamp(st)

	wantHex := hex.EncodeToString(ref.Sum(nil))
	gotHex := fw.SumHex()
	if gotHex != wantHex {
		t.Fatalf("FramedSHA256.SumHex() = %s, want %s", gotHex, wantHex)
	}
}

func TestStrictHashFilesReusesBuffers(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "file")
	data := bytes.Repeat([]byte{'a'}, (128<<10)+1)
	data[len(data)-1] = 'b'
	if err := os.WriteFile(path, data, 0o600); err != nil {
		t.Fatal(err)
	}
	opts := HashOptions{NoCache: true}
	files := make([]FileToHash, 256)
	for i := range files {
		files[i].Path = path
	}

	// Even 16 workers with 128 KiB each need only 8 KiB per file in this batch.
	var before, after runtime.MemStats
	runtime.ReadMemStats(&before)
	sums, err := StrictHashFilesWithOptions(files, opts)
	runtime.ReadMemStats(&after)
	if err != nil {
		t.Fatal(err)
	}
	if perFile := (after.TotalAlloc - before.TotalAlloc) / uint64(len(files)); perFile >= 16<<10 {
		t.Fatalf("allocated %d bytes per file with reusable buffers", perFile)
	}
	want := sha256.Sum256(data)
	for i, sum := range sums {
		if sum != want {
			t.Fatalf("file %d: got %x, want %x", i, sum, want)
		}
	}
	files[0].Path = dir
	if _, err := StrictHashFilesWithOptions(files[:1], opts); err == nil {
		t.Fatal("expected an error hashing a directory")
	}
}

func TestStrictHashFilesWithOptionsSerialVsParallelAndErrors(t *testing.T) {
	resetStrictContentCacheForTest(t)

	if got, err := StrictHashFilesWithOptions(nil, HashOptions{}); err != nil || got != nil {
		t.Fatalf("empty StrictHashFilesWithOptions = (%v, %v), want (nil, nil)", got, err)
	}
	if got := strictHashWorkerCount(strictHashParallelThreshold - 1); got != 1 {
		t.Fatalf("strictHashWorkerCount(%d) = %d, want 1", strictHashParallelThreshold-1, got)
	}
	if got, want := strictHashWorkerCount(strictHashParallelThreshold), min(runtime.NumCPU(), strictHashMaxWorkers); got != want {
		t.Fatalf("strictHashWorkerCount(%d) = %d, want %d", strictHashParallelThreshold, got, want)
	}

	dir := t.TempDir()
	const total = 64
	files := make([]FileToHash, total)
	want := make([]Hash256, total)
	for i := 0; i < total; i++ {
		p := filepath.Join(dir, "f"+strconv.Itoa(i)+".olean")
		payload := bytes.Repeat([]byte{byte(i + 1), byte(i*7 + 3)}, 1024+i*17)
		if err := os.WriteFile(p, payload, 0o644); err != nil {
			t.Fatal(err)
		}
		st, err := os.Stat(p)
		if err != nil {
			t.Fatal(err)
		}
		files[i] = FileToHash{Path: p, Info: st}
		sum, err := StrictHashFile(p)
		if err != nil {
			t.Fatal(err)
		}
		want[i] = sum
	}

	for _, count := range []int{1, 15, strictHashParallelThreshold - 1, strictHashParallelThreshold, total} {
		resetStrictContentCacheForTest(t)
		cache := newMemDigestCache()
		gotCold, err := StrictHashFilesWithOptions(files[:count], HashOptions{Cache: cache})
		if err != nil {
			t.Fatalf("cold count=%d: %v", count, err)
		}
		for i := 0; i < count; i++ {
			if gotCold[i] != want[i] {
				t.Fatalf("cold count=%d idx=%d mismatch", count, i)
			}
		}
		if runtime.GOOS == "linux" || runtime.GOOS == "darwin" {
			if cache.misses != count || cache.stores != count || cache.hits != 0 {
				t.Fatalf("cold count=%d stats=(hits=%d misses=%d stores=%d), want (0,%d,%d)",
					count, cache.hits, cache.misses, cache.stores, count, count)
			}
		}

		// Warm persistent cache after clearing in-memory map.
		strictContentMu.Lock()
		strictContentCache = make(map[StrictFileStamp]Hash256, 1024)
		strictContentMu.Unlock()
		cache.hits, cache.misses, cache.stores = 0, 0, 0
		gotWarm, err := StrictHashFilesWithOptions(files[:count], HashOptions{Cache: cache})
		if err != nil {
			t.Fatalf("warm count=%d: %v", count, err)
		}
		for i := 0; i < count; i++ {
			if gotWarm[i] != want[i] {
				t.Fatalf("warm count=%d idx=%d mismatch", count, i)
			}
		}
		if runtime.GOOS == "linux" || runtime.GOOS == "darwin" {
			if cache.hits != count || cache.misses != 0 || cache.stores != 0 {
				t.Fatalf("warm count=%d stats=(hits=%d misses=%d stores=%d), want (%d,0,0)",
					count, cache.hits, cache.misses, cache.stores, count)
			}
		}

		// Poison both caches and verify NoCache bypasses both and matches serial ground truth.
		if stamp, ok := StrictStampFromStat(files[0].Info); ok {
			poison := Hash256{0xde, 0xad, 0xbe, 0xef}
			cache.StoreDigest(files[0].Path, stamp, poison)
			strictContentMu.Lock()
			strictContentCache[stamp] = poison
			strictContentMu.Unlock()
		}
		cache.hits, cache.misses, cache.stores = 0, 0, 0
		gotNoCache, err := StrictHashFilesWithOptions(files[:count], HashOptions{Cache: cache, NoCache: true})
		if err != nil {
			t.Fatalf("nocache count=%d: %v", count, err)
		}
		for i := 0; i < count; i++ {
			if gotNoCache[i] != want[i] {
				t.Fatalf("nocache count=%d idx=%d mismatch", count, i)
			}
		}
		if cache.hits != 0 || cache.misses != 0 || cache.stores != 0 {
			t.Fatalf("nocache count=%d touched cache: hits=%d misses=%d stores=%d",
				count, cache.hits, cache.misses, cache.stores)
		}
	}

	// Explicit serial (1 worker) vs parallel (8 workers) parity on the same uncached slice.
	uncached := make([]int, total)
	for i := range uncached {
		uncached[i] = i
	}
	at := func(i int) (string, fs.FileInfo) { return files[i].Path, files[i].Info }
	serialRes := make([]Hash256, total)
	parallelRes := make([]Hash256, total)
	if err := strictHashUncached(uncached, at, HashOptions{NoCache: true}, serialRes, 1); err != nil {
		t.Fatalf("serial worker: %v", err)
	}
	if err := strictHashUncached(uncached, at, HashOptions{NoCache: true}, parallelRes, 8); err != nil {
		t.Fatalf("parallel workers: %v", err)
	}
	for i := 0; i < total; i++ {
		if serialRes[i] != parallelRes[i] || parallelRes[i] != want[i] {
			t.Fatalf("serial vs parallel mismatch at idx=%d", i)
		}
	}

	// First error in index order across both small (<32) and parallel (>=32) batches.
	for _, tc := range []struct {
		name      string
		count     int
		failIdxs  []int
		firstFail int
	}{
		{"small_batch", 12, []int{3, 9}, 3},
		{"parallel_batch", 48, []int{5, 19, 41}, 5},
	} {
		t.Run(tc.name, func(t *testing.T) {
			batch := make([]FileToHash, tc.count)
			copy(batch, files[:tc.count])
			for _, idx := range tc.failIdxs {
				batch[idx] = FileToHash{
					Path: filepath.Join(dir, "missing-"+strconv.Itoa(idx)+".olean"),
					Info: nil,
				}
			}
			wantPath := batch[tc.firstFail].Path
			for iter := 0; iter < 15; iter++ {
				_, err := StrictHashFilesWithOptions(batch, HashOptions{NoCache: true})
				if err == nil {
					t.Fatalf("iter %d: expected error", iter)
				}
				if !strings.Contains(err.Error(), wantPath) {
					t.Fatalf("iter %d: got err %q, want first failing index path %q", iter, err.Error(), wantPath)
				}
			}
		})
	}
}

func TestCollectDirTreePathNormalizationSkipOrderAndSymlinks(t *testing.T) {
	base := t.TempDir()
	root := filepath.Join(base, "tree")
	files := []string{
		"Init.olean",
		filepath.Join("Init", "Core.olean"),
		filepath.Join("Init", "Init.olean"),
		"a-file.txt",
		filepath.Join("a", "z.txt"),
		filepath.Join("skipdir", "hidden.txt"),
	}
	for _, rel := range files {
		full := filepath.Join(root, rel)
		if err := os.MkdirAll(filepath.Dir(full), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(full, []byte("data:"+rel), 0o644); err != nil {
			t.Fatal(err)
		}
	}

	// Verify equivalent relative paths, callback order, fs.SkipDir, and sorted output
	// across clean, trailing-separator, non-clean, and relative root spellings.
	rootSpellings := []struct {
		name  string
		chdir string
		root  string
	}{
		{"clean_abs", "", root},
		{"trailing_sep", "", root + string(filepath.Separator)},
		{"dotdot_abs", "", filepath.Join(root, "a", "..")},
		{"dot_relative", root, "."},
		{"dot_slash_sub", base, "." + string(filepath.Separator) + "tree"},
	}

	wantRels := []string{
		"Init/Core.olean",
		"Init/Init.olean",
		"a-file.txt",
		"a/z.txt",
	}
	wantOrder := []string{
		".",
		"Init",
		"Init/Core.olean",
		"Init/Init.olean",
		"Init.olean",
		"a",
		"a/z.txt",
		"a-file.txt",
		"skipdir",
	}

	for _, tc := range rootSpellings {
		t.Run(tc.name, func(t *testing.T) {
			if tc.chdir != "" {
				t.Chdir(tc.chdir)
			}
			var seen []string
			entries, err := CollectDirTree(tc.root, func(rel string, d fs.DirEntry) (bool, error) {
				seen = append(seen, rel)
				if rel == "skipdir" && d.IsDir() {
					return false, fs.SkipDir
				}
				return rel == "Init.olean", nil
			})
			if err != nil {
				t.Fatalf("CollectDirTree(%q): %v", tc.root, err)
			}
			if len(seen) != len(wantOrder) {
				t.Fatalf("callback order len=%d (%v), want %d (%v)", len(seen), seen, len(wantOrder), wantOrder)
			}
			for i := range wantOrder {
				if seen[i] != wantOrder[i] {
					t.Fatalf("callback[%d] = %q, want %q (all=%v)", i, seen[i], wantOrder[i], seen)
				}
			}
			if len(entries) != len(wantRels) {
				t.Fatalf("got %d entries, want %d", len(entries), len(wantRels))
			}
			for i, want := range wantRels {
				if entries[i].Rel != want {
					t.Fatalf("entries[%d].Rel = %q, want %q", i, entries[i].Rel, want)
				}
				refRel, err := filepath.Rel(tc.root, entries[i].Path)
				if err != nil {
					t.Fatalf("filepath.Rel(%q, %q): %v", tc.root, entries[i].Path, err)
				}
				if got, exp := entries[i].Rel, filepath.ToSlash(refRel); got != exp {
					t.Fatalf("entries[%d].Rel = %q != filepath.ToSlash(filepath.Rel) %q", i, got, exp)
				}
			}
		})
	}

	// Single-file root returns Rel == ".".
	singleFile := filepath.Join(root, "a-file.txt")
	singleEntries, err := CollectDirTree(singleFile, nil)
	if err != nil {
		t.Fatalf("CollectDirTree(singleFile): %v", err)
	}
	if len(singleEntries) != 1 || singleEntries[0].Rel != "." {
		t.Fatalf("singleFile entries = %+v, want single entry with Rel \".\"", singleEntries)
	}

	// Custom skip error propagates.
	sentinel := errors.New("stop walk")
	if _, err := CollectDirTree(root, func(rel string, _ fs.DirEntry) (bool, error) {
		if rel == "a-file.txt" {
			return false, sentinel
		}
		return false, nil
	}); !errors.Is(err, sentinel) {
		t.Fatalf("expected sentinel error, got %v", err)
	}

	// Symlink handling: file symlink followed, directory cycle skipped without looping,
	// dangling symlink fails loudly.
	if runtime.GOOS != "windows" {
		symRoot := t.TempDir()
		targetFile := filepath.Join(t.TempDir(), "ext.txt")
		if err := os.WriteFile(targetFile, []byte("hello"), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.Symlink(targetFile, filepath.Join(symRoot, "file-link.txt")); err != nil {
			t.Fatal(err)
		}
		if err := os.Symlink(symRoot, filepath.Join(symRoot, "dir-cycle")); err != nil {
			t.Fatal(err)
		}
		got, err := CollectDirTree(symRoot, nil)
		if err != nil {
			t.Fatalf("CollectDirTree(symRoot): %v", err)
		}
		if len(got) != 1 || got[0].Rel != "file-link.txt" || got[0].Info.Size() != 5 {
			t.Fatalf("symRoot entries = %+v, want only file-link.txt (size 5)", got)
		}

		if err := os.Symlink(filepath.Join(symRoot, "does-not-exist"), filepath.Join(symRoot, "dangling")); err != nil {
			t.Fatal(err)
		}
		if _, err := CollectDirTree(symRoot, nil); err == nil {
			t.Fatal("expected CollectDirTree to fail on dangling symlink")
		}
	}
}

func BenchmarkCollectDirTree(b *testing.B) {
	root := b.TempDir()
	for d := 0; d < 20; d++ {
		sub := filepath.Join(root, "pkg"+strconv.Itoa(d), "sub")
		if err := os.MkdirAll(sub, 0o755); err != nil {
			b.Fatal(err)
		}
		for f := 0; f < 50; f++ {
			p := filepath.Join(sub, "mod"+strconv.Itoa(f)+".olean")
			if err := os.WriteFile(p, []byte("x"), 0o644); err != nil {
				b.Fatal(err)
			}
		}
	}
	if err := os.WriteFile(filepath.Join(root, "Init.olean"), []byte("init"), 0o644); err != nil {
		b.Fatal(err)
	}
	b.ReportAllocs()
	b.ResetTimer()
	for b.Loop() {
		entries, err := CollectDirTree(root, func(rel string, _ fs.DirEntry) (bool, error) {
			return rel == "Init.olean", nil
		})
		if err != nil {
			b.Fatal(err)
		}
		if len(entries) != 1000 {
			b.Fatalf("got %d entries, want 1000", len(entries))
		}
	}
}
