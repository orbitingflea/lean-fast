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
}

type mockToolchainCache struct {
	mu           sync.Mutex
	prefetchDirs []string
	data         map[string]struct {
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
	m.mu.Unlock()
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
	time.Sleep(35 * time.Millisecond)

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
