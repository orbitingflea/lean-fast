package toolchain

import (
	"context"
	"os"
	"path/filepath"
	"runtime"
	"sync"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
)

func TestSanitizeClientEnv(t *testing.T) {
	environ := []string{
		"PATH=/usr/bin:/bin",
		"HOME=/tmp/alice-home",
		"ELAN_HOME=/opt/elan",
		"ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0-rc2",
		"LAKE_NO_CACHE=1",
		"LEAN_NUM_THREADS=4",
		"AWS_SECRET_ACCESS_KEY=topsecret",
		"GITHUB_TOKEN=ghp_deadbeef",
		"API_PASSWORD=pw",
		"UNREFERENCED_VAR=hidden",
		"TRACKED_VAR=yes",
		"TRACKED_TOKEN=stillblocked",
		"EXPLICIT_PASS_TOKEN=explicit_ok",
	}
	got := SanitizeClientEnv(environ, []string{"TRACKED_VAR", "TRACKED_TOKEN"}, []string{"EXPLICIT_PASS_TOKEN"})
	for _, want := range []string{"PATH", "HOME", "ELAN_HOME", "ELAN_TOOLCHAIN", "LAKE_NO_CACHE", "LEAN_NUM_THREADS", "TRACKED_VAR", "EXPLICIT_PASS_TOKEN"} {
		if _, ok := got[want]; !ok {
			t.Fatalf("expected sanitized env to contain %q, got %v", want, got)
		}
	}
	for _, forbid := range []string{"AWS_SECRET_ACCESS_KEY", "GITHUB_TOKEN", "API_PASSWORD", "UNREFERENCED_VAR", "TRACKED_TOKEN"} {
		if _, ok := got[forbid]; ok {
			t.Fatalf("expected sanitized env to omit %q, got %v", forbid, got)
		}
	}
}

func TestResolveMockToolchainStrictTree(t *testing.T) {
	fakeElan := t.TempDir()
	mockID := "leanprover/lean4:v4.36.0-rc2"
	sys := filepath.Join(fakeElan, "toolchains", SanitizeToolchainID(mockID))
	for _, sub := range []string{"bin", filepath.Join("lib", "lean")} {
		if err := os.MkdirAll(filepath.Join(sys, sub), 0o755); err != nil {
			t.Fatal(err)
		}
	}
	for _, exe := range []string{"lean", "leanc"} {
		if err := os.WriteFile(filepath.Join(sys, "bin", exe), []byte("#!/bin/sh\n"), 0o755); err != nil {
			t.Fatal(err)
		}
	}
	if err := os.WriteFile(filepath.Join(sys, "lib", "lean", "Init.olean"), []byte("init1"), 0o644); err != nil {
		t.Fatal(err)
	}

	proj := t.TempDir()
	if err := os.WriteFile(filepath.Join(proj, "lean-toolchain"), []byte("# comment\n"+mockID+"\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	env := map[string]string{"ELAN_HOME": fakeElan}
	tc1, err := Resolve(context.Background(), proj, ResolveOptions{ClientEnv: env})
	if err != nil {
		t.Fatalf("Resolve 1: %v", err)
	}
	if err := os.WriteFile(filepath.Join(sys, "bin", "lean"), []byte("#!/bin/sh\n#v2\n"), 0o755); err != nil {
		t.Fatal(err)
	}
	tc2, err := Resolve(context.Background(), proj, ResolveOptions{ClientEnv: env})
	if err != nil {
		t.Fatalf("Resolve 2: %v", err)
	}
	if tc1.Digest == tc2.Digest {
		t.Fatal("expected toolchain digest to change when bin/lean changes")
	}

	// Nested Init.olean must remain part of the sysroot tree digest (only top-level
	// lib/lean/Init.olean is hashed separately via initFile).
	nestedInit := filepath.Join(sys, "lib", "lean", "Sub", "Init.olean")
	if err := os.MkdirAll(filepath.Dir(nestedInit), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(nestedInit, []byte("nested-v1"), 0o644); err != nil {
		t.Fatal(err)
	}
	tc3, err := Resolve(context.Background(), proj, ResolveOptions{ClientEnv: env, BypassCache: true})
	if err != nil {
		t.Fatalf("Resolve 3: %v", err)
	}
	if tc3.Digest == tc2.Digest {
		t.Fatal("expected toolchain digest to include nested lib/lean/Sub/Init.olean")
	}
	if err := os.WriteFile(nestedInit, []byte("nested-v2"), 0o644); err != nil {
		t.Fatal(err)
	}
	tc4, err := Resolve(context.Background(), proj, ResolveOptions{ClientEnv: env, BypassCache: true})
	if err != nil {
		t.Fatalf("Resolve 4: %v", err)
	}
	if tc4.Digest == tc3.Digest {
		t.Fatal("expected toolchain digest to change when nested lib/lean/Sub/Init.olean changes")
	}
}

type mockToolchainCache struct {
	mu            sync.Mutex
	prefetchDirs  []string
	onPrefetchDir func(dir string)
	data          map[string]struct {
		stamp fsutil.StrictFileStamp
		sum   fsutil.Hash256
	}
	hits   int
	misses int
	stores int
}

func newMockToolchainCache() *mockToolchainCache {
	return &mockToolchainCache{
		data: make(map[string]struct {
			stamp fsutil.StrictFileStamp
			sum   fsutil.Hash256
		}),
	}
}

func (m *mockToolchainCache) PrefetchDir(dir string) {
	m.mu.Lock()
	m.prefetchDirs = append(m.prefetchDirs, dir)
	fn := m.onPrefetchDir
	m.onPrefetchDir = nil
	m.mu.Unlock()
	if fn != nil {
		fn(dir)
	}
}

func (m *mockToolchainCache) PrefetchPaths([]string) {}

func (m *mockToolchainCache) LookupDigest(path string, stamp fsutil.StrictFileStamp) (fsutil.Hash256, bool) {
	m.mu.Lock()
	defer m.mu.Unlock()
	if e, ok := m.data[filepath.Clean(path)]; ok && e.stamp == stamp {
		m.hits++
		return e.sum, true
	}
	m.misses++
	return fsutil.Hash256{}, false
}

func (m *mockToolchainCache) StoreDigest(path string, stamp fsutil.StrictFileStamp, sum fsutil.Hash256) {
	m.mu.Lock()
	defer m.mu.Unlock()
	m.stores++
	m.data[filepath.Clean(path)] = struct {
		stamp fsutil.StrictFileStamp
		sum   fsutil.Hash256
	}{stamp: stamp, sum: sum}
}

func TestResolveDigestCacheEquivalenceAndBypass(t *testing.T) {
	if runtime.GOOS != "linux" && runtime.GOOS != "darwin" {
		t.Skip("StrictFileStamp requires linux or darwin")
	}
	fakeElan := t.TempDir()
	mockID := "leanprover/lean4:v4.36.0-rc2-mock"
	sys := filepath.Join(fakeElan, "toolchains", SanitizeToolchainID(mockID))
	for _, sub := range []string{"bin", filepath.Join("lib", "lean", "Init")} {
		if err := os.MkdirAll(filepath.Join(sys, sub), 0o755); err != nil {
			t.Fatal(err)
		}
	}
	for _, exe := range []string{"lean", "leanc", "lake"} {
		if err := os.WriteFile(filepath.Join(sys, "bin", exe), []byte("#!/bin/sh\n# "+exe+"\n"), 0o755); err != nil {
			t.Fatal(err)
		}
	}
	initPath := filepath.Join(sys, "lib", "lean", "Init.olean")
	corePath := filepath.Join(sys, "lib", "lean", "Init", "Core.olean")
	shlibPath := filepath.Join(sys, "lib", "lean", "libleanshared.so")
	if err := os.WriteFile(initPath, []byte("init-bytes-1"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(corePath, []byte("core-bytes-1"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(shlibPath, []byte("shlib-1"), 0o644); err != nil {
		t.Fatal(err)
	}
	fixed := time.Unix(1700000100, 123456000)
	_ = os.Chtimes(corePath, fixed, fixed)

	proj := t.TempDir()
	if err := os.WriteFile(filepath.Join(proj, "lean-toolchain"), []byte(mockID+"\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	env := map[string]string{"ELAN_HOME": fakeElan}

	// Ground-truth digest computed with cache completely bypassed.
	rawTC, err := Resolve(context.Background(), proj, ResolveOptions{
		ClientEnv:   env,
		BypassCache: true,
	})
	if err != nil {
		t.Fatalf("Resolve(raw): %v", err)
	}

	// Resolve with DigestCache: calls PrefetchDir once, stores all 6 unique files
	// (bin/lean, bin/leanc, bin/lake, Init.olean, libleanshared.so, Init/Core.olean).
	cache := newMockToolchainCache()
	cachedTC, err := Resolve(context.Background(), proj, ResolveOptions{
		ClientEnv:   env,
		DigestCache: cache,
	})
	if err != nil {
		t.Fatalf("Resolve(cached): %v", err)
	}
	if cachedTC.Digest != rawTC.Digest {
		t.Fatalf("cached digest %s != raw digest %s", cachedTC.Digest.Hex(), rawTC.Digest.Hex())
	}
	if len(cache.prefetchDirs) != 1 {
		t.Fatalf("expected exactly 1 PrefetchDir call, got %v", cache.prefetchDirs)
	}
	if cache.stores == 0 {
		t.Fatalf("expected mock cache stores > 0 on cold toolchain")
	}

	// BypassCache must ignore a poisoned DigestCache and never invoke PrefetchDir or StoreDigest.
	beforePrefetch := len(cache.prefetchDirs)
	beforeStores := cache.stores
	coreInfo, err := os.Stat(corePath)
	if err != nil {
		t.Fatal(err)
	}
	coreStamp, ok := fsutil.StrictStampFromStat(coreInfo)
	if !ok {
		t.Fatal("expected StrictStampFromStat to succeed")
	}
	cache.mu.Lock()
	cache.data[filepath.Clean(corePath)] = struct {
		stamp fsutil.StrictFileStamp
		sum   fsutil.Hash256
	}{stamp: coreStamp, sum: fsutil.Hash256{0xff}}
	cache.mu.Unlock()

	bypassTC, err := Resolve(context.Background(), proj, ResolveOptions{
		ClientEnv:   env,
		DigestCache: cache,
		BypassCache: true,
	})
	if err != nil {
		t.Fatalf("Resolve(bypass): %v", err)
	}
	if bypassTC.Digest != rawTC.Digest {
		t.Fatalf("BypassCache returned stale/poisoned digest %s != %s", bypassTC.Digest.Hex(), rawTC.Digest.Hex())
	}
	if len(cache.prefetchDirs) != beforePrefetch || cache.stores != beforeStores {
		t.Fatalf("BypassCache touched DigestCache unexpectedly")
	}

	// Same-size overwrite with backdated mtime must invalidate Digest via ctime
	// and match a fresh BypassCache digest rather than the stale poisoned cache entry.
	for range 50 {
		if err := os.WriteFile(corePath, []byte("core-bytes-2"), 0o644); err != nil {
			t.Fatal(err)
		}
		_ = os.Chtimes(corePath, fixed, fixed)
		if info, sErr := os.Stat(corePath); sErr == nil {
			if st, ok := fsutil.StrictStampFromStat(info); ok && st != coreStamp {
				break
			}
		}
		time.Sleep(2 * time.Millisecond)
	}
	updatedRawTC, err := Resolve(context.Background(), proj, ResolveOptions{
		ClientEnv:   env,
		BypassCache: true,
	})
	if err != nil {
		t.Fatalf("Resolve(updated raw): %v", err)
	}
	updatedTC, err := Resolve(context.Background(), proj, ResolveOptions{
		ClientEnv:   env,
		DigestCache: cache,
	})
	if err != nil {
		t.Fatalf("Resolve(updated): %v", err)
	}
	if updatedTC.Digest != updatedRawTC.Digest {
		t.Fatalf("cached digest %s != fresh raw digest %s after same-size rewrite", updatedTC.Digest.Hex(), updatedRawTC.Digest.Hex())
	}
	if updatedTC.Digest == rawTC.Digest {
		t.Fatal("same-size rewrite with backdated mtime must change toolchain digest")
	}
}

type mockToolchainSummaryCache struct {
	*mockToolchainCache
	summaries     map[string]struct{ stamp, digest fsutil.Hash256 }
	summaryHits   int
	summaryMisses int
	summaryStores int
	onPrefetchDir func(dir string)
}

func newMockToolchainSummaryCache() *mockToolchainSummaryCache {
	return &mockToolchainSummaryCache{
		mockToolchainCache: newMockToolchainCache(),
		summaries:          make(map[string]struct{ stamp, digest fsutil.Hash256 }),
	}
}

func (m *mockToolchainSummaryCache) PrefetchDir(dir string) {
	m.mockToolchainCache.PrefetchDir(dir)
	if m.onPrefetchDir != nil {
		fn := m.onPrefetchDir
		m.onPrefetchDir = nil
		fn(dir)
	}
}

func (m *mockToolchainSummaryCache) LookupToolchainSummary(realSys string, stampHash fsutil.Hash256) (fsutil.Hash256, bool) {
	m.mu.Lock()
	defer m.mu.Unlock()
	if e, ok := m.summaries[filepath.Clean(realSys)]; ok && e.stamp == stampHash {
		m.summaryHits++
		return e.digest, true
	}
	m.summaryMisses++
	return fsutil.Hash256{}, false
}

func (m *mockToolchainSummaryCache) StoreToolchainSummary(realSys string, stampHash, digest fsutil.Hash256) {
	m.mu.Lock()
	defer m.mu.Unlock()
	m.summaryStores++
	m.summaries[filepath.Clean(realSys)] = struct{ stamp, digest fsutil.Hash256 }{stamp: stampHash, digest: digest}
}

func writeFileAdvancingStrictStamp(t *testing.T, path string, data []byte, fixed time.Time) {
	t.Helper()
	var prev fsutil.StrictFileStamp
	havePrev := false
	if info, err := os.Stat(path); err == nil {
		prev, havePrev = fsutil.StrictStampFromStat(info)
	}
	for range 50 {
		if err := os.WriteFile(path, data, 0o644); err != nil {
			t.Fatal(err)
		}
		if !fixed.IsZero() {
			_ = os.Chtimes(path, fixed, fixed)
		}
		if !havePrev {
			return
		}
		if info, err := os.Stat(path); err == nil {
			if st, ok := fsutil.StrictStampFromStat(info); ok && st != prev {
				return
			}
		}
		time.Sleep(2 * time.Millisecond)
	}
	t.Fatalf("failed to advance StrictFileStamp for %s", path)
}

func TestResolveToolchainSummaryCache(t *testing.T) {
	if runtime.GOOS != "linux" && runtime.GOOS != "darwin" {
		t.Skip("StrictFileStamp requires linux or darwin")
	}
	fakeElan := t.TempDir()
	mockID := "leanprover/lean4:v4.36.0-summary"
	sys := filepath.Join(fakeElan, "toolchains", SanitizeToolchainID(mockID))
	for _, sub := range []string{"bin", filepath.Join("lib", "lean", "Init")} {
		if err := os.MkdirAll(filepath.Join(sys, sub), 0o755); err != nil {
			t.Fatal(err)
		}
	}
	for _, exe := range []string{"lean", "leanc", "lake"} {
		if err := os.WriteFile(filepath.Join(sys, "bin", exe), []byte("#!/bin/sh\n# "+exe+"\n"), 0o755); err != nil {
			t.Fatal(err)
		}
	}
	initPath := filepath.Join(sys, "lib", "lean", "Init.olean")
	corePath := filepath.Join(sys, "lib", "lean", "Init", "Core.olean")
	shlibPath := filepath.Join(sys, "lib", "lean", "libleanshared.so")
	if err := os.WriteFile(initPath, []byte("init-v1"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(corePath, []byte("core-v1"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(shlibPath, []byte("shlib-v1"), 0o644); err != nil {
		t.Fatal(err)
	}
	fixed := time.Unix(1700000200, 123456000)
	_ = os.Chtimes(corePath, fixed, fixed)

	proj := t.TempDir()
	if err := os.WriteFile(filepath.Join(proj, "lean-toolchain"), []byte(mockID+"\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	env := map[string]string{"ELAN_HOME": fakeElan}

	raw1, err := Resolve(context.Background(), proj, ResolveOptions{ClientEnv: env, BypassCache: true})
	if err != nil {
		t.Fatalf("Resolve(raw1): %v", err)
	}

	cache := newMockToolchainSummaryCache()
	coldTC, err := Resolve(context.Background(), proj, ResolveOptions{ClientEnv: env, DigestCache: cache})
	if err != nil {
		t.Fatalf("Resolve(cold): %v", err)
	}
	if coldTC.Digest != raw1.Digest {
		t.Fatalf("cold digest %s != raw %s", coldTC.Digest.Hex(), raw1.Digest.Hex())
	}
	if cache.summaryMisses != 1 || cache.summaryHits != 0 || cache.summaryStores != 1 {
		t.Fatalf("unexpected cold summary counters: hits=%d misses=%d stores=%d", cache.summaryHits, cache.summaryMisses, cache.summaryStores)
	}
	if len(cache.prefetchDirs) != 1 {
		t.Fatalf("expected 1 bulk PrefetchDir on summary miss, got %d", len(cache.prefetchDirs))
	}
	if len(cache.summaries) != 1 {
		t.Fatalf("expected 1 summary row, got %d", len(cache.summaries))
	}

	// Warm hit skips PrefetchDir and per-file lookups entirely.
	prevHits, prevMisses, prevStores := cache.hits, cache.misses, cache.stores
	warmTC, err := Resolve(context.Background(), proj, ResolveOptions{ClientEnv: env, DigestCache: cache})
	if err != nil {
		t.Fatalf("Resolve(warm): %v", err)
	}
	if warmTC.Digest != raw1.Digest {
		t.Fatalf("warm digest %s != raw %s", warmTC.Digest.Hex(), raw1.Digest.Hex())
	}
	if cache.summaryHits != 1 || cache.summaryMisses != 1 || cache.summaryStores != 1 {
		t.Fatalf("unexpected warm summary counters: hits=%d misses=%d stores=%d", cache.summaryHits, cache.summaryMisses, cache.summaryStores)
	}
	if len(cache.prefetchDirs) != 1 || cache.hits != prevHits || cache.misses != prevMisses || cache.stores != prevStores {
		t.Fatalf("warm summary hit touched PrefetchDir or per-file cache unexpectedly")
	}

	// Same real sysroot under a different rawID must miss summary and overwrite the single row.
	aliasID := "leanprover/lean4:v4.36.0-alias"
	aliasLink := filepath.Join(fakeElan, "toolchains", SanitizeToolchainID(aliasID))
	if err := os.Symlink(sys, aliasLink); err != nil {
		t.Fatal(err)
	}
	aliasProj := t.TempDir()
	if err := os.WriteFile(filepath.Join(aliasProj, "lean-toolchain"), []byte(aliasID+"\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	rawAlias, err := Resolve(context.Background(), aliasProj, ResolveOptions{ClientEnv: env, BypassCache: true})
	if err != nil {
		t.Fatalf("Resolve(rawAlias): %v", err)
	}
	if rawAlias.Digest == raw1.Digest {
		t.Fatal("different rawID must produce a different toolchain digest")
	}
	aliasTC, err := Resolve(context.Background(), aliasProj, ResolveOptions{ClientEnv: env, DigestCache: cache})
	if err != nil {
		t.Fatalf("Resolve(alias): %v", err)
	}
	if aliasTC.Digest != rawAlias.Digest {
		t.Fatalf("alias digest %s != rawAlias %s", aliasTC.Digest.Hex(), rawAlias.Digest.Hex())
	}
	if len(cache.summaries) != 1 {
		t.Fatalf("expected 1 summary row per sysroot after alias update, got %d", len(cache.summaries))
	}
	if len(cache.prefetchDirs) != 2 {
		t.Fatalf("expected bulk PrefetchDir on alias summary miss, got %d", len(cache.prefetchDirs))
	}

	// Modifying bin/lake or a lib/lean file invalidates summary and updates the single row.
	writeFileAdvancingStrictStamp(t, filepath.Join(sys, "bin", "lake"), []byte("#!/bin/sh\n# lake-v2\n"), time.Time{})
	rawLake, err := Resolve(context.Background(), proj, ResolveOptions{ClientEnv: env, BypassCache: true})
	if err != nil {
		t.Fatalf("Resolve(rawLake): %v", err)
	}
	lakeTC, err := Resolve(context.Background(), proj, ResolveOptions{ClientEnv: env, DigestCache: cache})
	if err != nil {
		t.Fatalf("Resolve(lake): %v", err)
	}
	if lakeTC.Digest != rawLake.Digest || lakeTC.Digest == raw1.Digest {
		t.Fatalf("bin/lake edit not reflected in cached digest: got %s want %s", lakeTC.Digest.Hex(), rawLake.Digest.Hex())
	}
	if len(cache.summaries) != 1 {
		t.Fatalf("expected 1 summary row after bin/lake edit, got %d", len(cache.summaries))
	}

	// Same-size backdated edit to a lib/lean file must invalidate via ctime.
	writeFileAdvancingStrictStamp(t, corePath, []byte("core-v2"), fixed)
	rawCore, err := Resolve(context.Background(), proj, ResolveOptions{ClientEnv: env, BypassCache: true})
	if err != nil {
		t.Fatalf("Resolve(rawCore): %v", err)
	}
	coreTC, err := Resolve(context.Background(), proj, ResolveOptions{ClientEnv: env, DigestCache: cache})
	if err != nil {
		t.Fatalf("Resolve(core): %v", err)
	}
	if coreTC.Digest != rawCore.Digest || coreTC.Digest == lakeTC.Digest {
		t.Fatalf("Core.olean same-size backdated edit not reflected: got %s want %s", coreTC.Digest.Hex(), rawCore.Digest.Hex())
	}
	if len(cache.summaries) != 1 {
		t.Fatalf("expected 1 summary row after Core.olean edit, got %d", len(cache.summaries))
	}

	// Concurrent modification during hashing must NOT store a summary row.
	raceCache := newMockToolchainSummaryCache()
	raceCache.onPrefetchDir = func(string) {
		writeFileAdvancingStrictStamp(t, corePath, []byte("core-v3"), fixed)
	}
	if _, err := Resolve(context.Background(), proj, ResolveOptions{ClientEnv: env, DigestCache: raceCache}); err != nil {
		t.Fatalf("Resolve(race): %v", err)
	}
	if raceCache.summaryStores != 0 || len(raceCache.summaries) != 0 {
		t.Fatalf("concurrent file change during hashing must not store summary, got stores=%d len=%d", raceCache.summaryStores, len(raceCache.summaries))
	}

	// After the mutation settles, the next Resolve stores the clean summary matching BypassCache.
	rawSettled, err := Resolve(context.Background(), proj, ResolveOptions{ClientEnv: env, BypassCache: true})
	if err != nil {
		t.Fatalf("Resolve(rawSettled): %v", err)
	}
	settledTC, err := Resolve(context.Background(), proj, ResolveOptions{ClientEnv: env, DigestCache: raceCache})
	if err != nil {
		t.Fatalf("Resolve(settled): %v", err)
	}
	if settledTC.Digest != rawSettled.Digest {
		t.Fatalf("settled digest %s != raw %s", settledTC.Digest.Hex(), rawSettled.Digest.Hex())
	}
	if raceCache.summaryStores != 1 {
		t.Fatalf("expected 1 summary store after file settled, got %d", raceCache.summaryStores)
	}

	// BypassCache must ignore a poisoned summary entry and never call Lookup/Store/Prefetch.
	realSys, err := filepath.EvalSymlinks(sys)
	if err != nil {
		t.Fatal(err)
	}
	raceCache.mu.Lock()
	cur := raceCache.summaries[filepath.Clean(realSys)]
	cur.digest = fsutil.Hash256{0xee}
	raceCache.summaries[filepath.Clean(realSys)] = cur
	raceCache.mu.Unlock()

	beforeSumHits := raceCache.summaryHits
	beforeSumMisses := raceCache.summaryMisses
	beforeSumStores := raceCache.summaryStores
	beforePrefetch := len(raceCache.prefetchDirs)
	bypassTC, err := Resolve(context.Background(), proj, ResolveOptions{
		ClientEnv:   env,
		DigestCache: raceCache,
		BypassCache: true,
	})
	if err != nil {
		t.Fatalf("Resolve(bypass poisoned summary): %v", err)
	}
	if bypassTC.Digest != rawSettled.Digest {
		t.Fatalf("BypassCache returned poisoned summary %s != %s", bypassTC.Digest.Hex(), rawSettled.Digest.Hex())
	}
	if raceCache.summaryHits != beforeSumHits || raceCache.summaryMisses != beforeSumMisses ||
		raceCache.summaryStores != beforeSumStores || len(raceCache.prefetchDirs) != beforePrefetch {
		t.Fatalf("BypassCache touched summary cache unexpectedly")
	}
}

func TestResolveRefreshesCoreFileMetadataAfterWalk(t *testing.T) {
	if runtime.GOOS != "linux" && runtime.GOOS != "darwin" {
		t.Skip("StrictFileStamp requires linux or darwin")
	}
	for _, tc := range []struct {
		name string
		rel  string
		mode os.FileMode
		v1   []byte
		v2   []byte
	}{
		{name: "leanc", rel: filepath.Join("bin", "leanc"), mode: 0o755, v1: []byte("#!/bin/sh\n# leanc-v1\n"), v2: []byte("#!/bin/sh\n# leanc-v2-replaced\n")},
		{name: "lean", rel: filepath.Join("bin", "lean"), mode: 0o755, v1: []byte("#!/bin/sh\n# lean-v1\n"), v2: []byte("#!/bin/sh\n# lean-v2-replaced\n")},
		{name: "init_olean", rel: filepath.Join("lib", "lean", "Init.olean"), mode: 0o644, v1: []byte("init-v1"), v2: []byte("init-v2-replaced")},
	} {
		t.Run(tc.name, func(t *testing.T) {
			fakeElan := t.TempDir()
			mockID := "leanprover/lean4:v4.36.0-replace-" + tc.name
			sys := filepath.Join(fakeElan, "toolchains", SanitizeToolchainID(mockID))
			for _, sub := range []string{"bin", filepath.Join("lib", "lean")} {
				if err := os.MkdirAll(filepath.Join(sys, sub), 0o755); err != nil {
					t.Fatal(err)
				}
			}
			for _, exe := range []string{"lean", "leanc"} {
				if err := os.WriteFile(filepath.Join(sys, "bin", exe), []byte("#!/bin/sh\n# "+exe+"-v1\n"), 0o755); err != nil {
					t.Fatal(err)
				}
			}
			if err := os.WriteFile(filepath.Join(sys, "lib", "lean", "Init.olean"), []byte("init-v1"), 0o644); err != nil {
				t.Fatal(err)
			}
			targetPath := filepath.Join(sys, tc.rel)
			if err := os.WriteFile(targetPath, tc.v1, tc.mode); err != nil {
				t.Fatal(err)
			}

			proj := t.TempDir()
			if err := os.WriteFile(filepath.Join(proj, "lean-toolchain"), []byte(mockID+"\n"), 0o644); err != nil {
				t.Fatal(err)
			}
			env := map[string]string{"ELAN_HOME": fakeElan}
			cache := newMockToolchainCache()

			// Warm the per-file digest cache with the initial executable/file stamps.
			tc1, err := Resolve(context.Background(), proj, ResolveOptions{ClientEnv: env, DigestCache: cache})
			if err != nil {
				t.Fatalf("Resolve(warm): %v", err)
			}

			// Replace the target file during the walk/prefetch window (after pre-walk checks,
			// before prefetchWG.Wait completes).
			var hookErr error
			cache.onPrefetchDir = func(string) {
				var prev fsutil.StrictFileStamp
				havePrev := false
				if info, sErr := os.Stat(targetPath); sErr == nil {
					prev, havePrev = fsutil.StrictStampFromStat(info)
				}
				for range 50 {
					if wErr := os.WriteFile(targetPath, tc.v2, tc.mode); wErr != nil {
						hookErr = wErr
						return
					}
					if cErr := os.Chmod(targetPath, tc.mode); cErr != nil {
						hookErr = cErr
						return
					}
					if !havePrev {
						return
					}
					if info, sErr := os.Stat(targetPath); sErr == nil {
						if st, ok := fsutil.StrictStampFromStat(info); ok && st != prev {
							return
						}
					}
					time.Sleep(2 * time.Millisecond)
				}
				hookErr = os.ErrDeadlineExceeded
			}
			tc2, err := Resolve(context.Background(), proj, ResolveOptions{ClientEnv: env, DigestCache: cache})
			if hookErr != nil {
				t.Fatalf("replace %s during walk: %v", tc.name, hookErr)
			}
			if err != nil {
				t.Fatalf("Resolve(after replace): %v", err)
			}
			raw2, err := Resolve(context.Background(), proj, ResolveOptions{ClientEnv: env, BypassCache: true})
			if err != nil {
				t.Fatalf("Resolve(raw2): %v", err)
			}
			if tc2.Digest != raw2.Digest || tc2.Digest == tc1.Digest {
				t.Fatalf("stale cached digest after %s replaced during walk: got %s, want %s (old %s)", tc.name, tc2.Digest.Hex(), raw2.Digest.Hex(), tc1.Digest.Hex())
			}
		})
	}
}
