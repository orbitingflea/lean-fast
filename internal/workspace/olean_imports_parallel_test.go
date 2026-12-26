package workspace

import (
	"bytes"
	"context"
	"crypto/sha256"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"sort"
	"strings"
	"sync"
	"testing"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

type countingExternalStampCache struct {
	mu           sync.Mutex
	digests      map[string]mockDigestEntry
	oleans       map[string]mockOleanEntry
	digestHits   int
	digestMisses int
	digestStores int
	prefetchBat  int
}

func newCountingExternalStampCache() *countingExternalStampCache {
	return &countingExternalStampCache{
		digests: make(map[string]mockDigestEntry),
		oleans:  make(map[string]mockOleanEntry),
	}
}

func (m *countingExternalStampCache) PrefetchDir(string) {}

func (m *countingExternalStampCache) PrefetchPaths(paths []string) {
	if len(paths) == 0 {
		return
	}
	m.mu.Lock()
	m.prefetchBat++
	m.mu.Unlock()
}

func (m *countingExternalStampCache) LookupDigest(path string, stamp fsutil.StrictFileStamp) (fsutil.Hash256, bool) {
	m.mu.Lock()
	defer m.mu.Unlock()
	if e, ok := m.digests[filepath.Clean(path)]; ok && e.stamp == stamp {
		m.digestHits++
		return e.sum, true
	}
	m.digestMisses++
	return fsutil.Hash256{}, false
}

func (m *countingExternalStampCache) StoreDigest(path string, stamp fsutil.StrictFileStamp, sum fsutil.Hash256) {
	m.mu.Lock()
	defer m.mu.Unlock()
	m.digestStores++
	m.digests[filepath.Clean(path)] = mockDigestEntry{stamp: stamp, sum: sum}
}

func (m *countingExternalStampCache) LookupOleanImports(path string, stamp fsutil.StrictFileStamp) ([]string, bool, bool) {
	m.mu.Lock()
	defer m.mu.Unlock()
	if e, ok := m.oleans[filepath.Clean(path)]; ok && e.stamp == stamp {
		return append([]string(nil), e.imports...), e.isV2, true
	}
	return nil, false, false
}

func (m *countingExternalStampCache) StoreOleanImports(path string, stamp fsutil.StrictFileStamp, imports []string, isV2 bool) {
	m.mu.Lock()
	defer m.mu.Unlock()
	m.oleans[filepath.Clean(path)] = mockOleanEntry{
		stamp:   stamp,
		imports: append([]string(nil), imports...),
		isV2:    isV2,
	}
}

func writePaddedSyntheticOlean(tb testing.TB, path string, imports []string, padBytes int) {
	tb.Helper()
	b := newTestOleanBuilder(0x10000000)
	impPtrs := make([]uint64, 0, len(imports))
	for _, imp := range imports {
		impPtrs = append(impPtrs, b.addImport(b.addName(strings.Split(imp, "."))))
	}
	data := b.finishWithImports(impPtrs, padBytes)
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		tb.Fatalf("mkdir %s: %v", path, err)
	}
	if err := os.WriteFile(path, data, 0o644); err != nil {
		tb.Fatalf("write %s: %v", path, err)
	}
}

func computeSerialReferenceExternalDigest(
	t *testing.T,
	tc Toolchain,
	pkgLib string,
	modNames []string,
	natLibPath string,
) Hash256 {
	t.Helper()
	sorted := append([]string(nil), modNames...)
	sort.Strings(sorted)

	h := sha256.New()
	fsutil.WriteFramed(h, []byte("LFEXTMOD1"))
	fsutil.WriteFramed(h, tc.Digest[:])
	fsutil.WriteUint64(h, uint64(len(sorted)))
	for _, m := range sorted {
		fsutil.WriteFramed(h, []byte(m))
		_, _ = h.Write([]byte{2})
		stem := filepath.Join(append([]string{pkgLib}, strings.Split(m, ".")...)...)
		var parts []externalPartHash
		for _, sfx := range externalArtifactSuffixes {
			p := stem + sfx
			if _, err := os.Stat(p); err != nil {
				continue
			}
			sum, err := fsutil.StrictHashFile(p)
			if err != nil {
				t.Fatalf("serial hash %s: %v", p, err)
			}
			parts = append(parts, externalPartHash{suffix: sfx, sum: sum})
		}
		fsutil.WriteUint64(h, uint64(len(parts)))
		for _, p := range parts {
			fsutil.WriteFramed(h, []byte(p.suffix))
			fsutil.WriteFramed(h, p.sum[:])
		}
	}
	if natLibPath != "" {
		sum, err := fsutil.StrictHashFile(natLibPath)
		if err != nil {
			t.Fatalf("serial hash native lib %s: %v", natLibPath, err)
		}
		fsutil.WriteUint64(h, 1)
		fsutil.WriteFramed(h, []byte(filepath.Base(natLibPath)))
		fsutil.WriteFramed(h, sum[:])
	} else {
		fsutil.WriteUint64(h, 0)
	}
	fsutil.WriteUint64(h, 0)

	var out Hash256
	copy(out[:], h.Sum(nil))
	return out
}

func TestExternalImportParallelHashMatchesSerial(t *testing.T) {
	tcID := mockTestToolchain(t)
	ctx := context.Background()

	for _, tcCase := range []struct {
		name    string
		numMods int
	}{
		{"small_batch_below_threshold", 6},
		{"parallel_batch_above_threshold", 48},
	} {
		t.Run(tcCase.name, func(t *testing.T) {
			proj := t.TempDir()
			cacheRoot := t.TempDir()
			writeTBFile(t, filepath.Join(proj, "lean-toolchain"), tcID+"\n")
			writeTBFile(t, filepath.Join(proj, "lakefile.toml"), "name = \"app\"\n[[lean_lib]]\nname = \"App\"\n")
			writeTBFile(t, filepath.Join(proj, "lake-manifest.json"), testDepManifest)

			pkgLib := filepath.Join(proj, ".lake", "packages", "dep", ".lake", "build", "lib", "lean")
			natLib := filepath.Join(filepath.Dir(pkgLib), "libdep.so")
			writeTBFile(t, natLib, "native-lib-payload-"+tcCase.name)

			modNames := make([]string, tcCase.numMods)
			expectedFiles := 1 // libdep.so
			for i := 0; i < tcCase.numMods; i++ {
				modNames[i] = fmt.Sprintf("Ext.P%03d", i)
				var imps []string
				for step := 1; step <= 3; step++ {
					if prev := i - step; prev >= 0 {
						imps = append(imps, fmt.Sprintf("Ext.P%03d", prev))
					}
				}
				stem := filepath.Join(pkgLib, "Ext", fmt.Sprintf("P%03d", i))
				writePaddedSyntheticOlean(t, stem+".olean", imps, 2048+i*37)
				writeTBFile(t, stem+".olean.server", fmt.Sprintf("server-payload-%d-%s", i, strings.Repeat("s", 1024+i)))
				writeTBFile(t, stem+".ir", fmt.Sprintf("ir-payload-%d-%s", i, strings.Repeat("r", 512+i)))
				expectedFiles += 3
			}

			seed := modNames[tcCase.numMods-1]
			writeTBFile(t, filepath.Join(proj, "App", "Main.lean"), fmt.Sprintf("prelude\nimport %s\ndef x : Nat := 1\n", seed))

			tc, err := toolchain.Resolve(ctx, proj, toolchain.ResolveOptions{})
			if err != nil {
				t.Fatalf("toolchain.Resolve: %v", err)
			}
			pkgDirs := []ReadOnlySearchDir{ReadOnlySearchDir(pkgLib)}

			want := computeSerialReferenceExternalDigest(t, tc, pkgLib, modNames, natLib)

			// Cold persistent cache: hashes every reachable file once and matches serial reference.
			stampCache := newCountingExternalStampCache()
			gotCold, err := ComputeModuleExternalEnvDigestWithCache(tc, pkgDirs, []string{seed}, nil, stampCache, stampCache, false)
			if err != nil {
				t.Fatalf("cold digest: %v", err)
			}
			if gotCold != want {
				t.Fatalf("cold digest %s != serial reference %s", gotCold.Hex(), want.Hex())
			}
			if runtime.GOOS == "linux" || runtime.GOOS == "darwin" {
				if stampCache.digestStores != expectedFiles {
					t.Fatalf("cold digestStores = %d, want %d (each file hashed once)", stampCache.digestStores, expectedFiles)
				}
			}

			// Warm run reuses caches with zero extra digest stores.
			stampCache.digestHits, stampCache.digestMisses, stampCache.digestStores = 0, 0, 0
			gotWarm, err := ComputeModuleExternalEnvDigestWithCache(tc, pkgDirs, []string{seed}, nil, stampCache, stampCache, false)
			if err != nil {
				t.Fatalf("warm digest: %v", err)
			}
			if gotWarm != want {
				t.Fatalf("warm digest %s != serial reference %s", gotWarm.Hex(), want.Hex())
			}
			if stampCache.digestStores != 0 {
				t.Fatalf("warm digestStores = %d, want 0", stampCache.digestStores)
			}

			// Poison persistent cache entry and verify --no-cache bypasses caches and matches serial.
			firstOlean := filepath.Join(pkgLib, "Ext", "P000.olean")
			if st, statErr := os.Stat(firstOlean); statErr == nil {
				if stamp, ok := fsutil.StrictStampFromStat(st); ok {
					stampCache.StoreDigest(firstOlean, stamp, fsutil.Hash256{0xba, 0xad})
				}
			}
			stampCache.digestHits, stampCache.digestMisses, stampCache.digestStores = 0, 0, 0
			gotNoCache, err := ComputeModuleExternalEnvDigestWithCache(tc, pkgDirs, []string{seed}, nil, stampCache, stampCache, true)
			if err != nil {
				t.Fatalf("noCache digest: %v", err)
			}
			if gotNoCache != want {
				t.Fatalf("noCache digest %s != serial reference %s", gotNoCache.Hex(), want.Hex())
			}
			if stampCache.digestHits != 0 || stampCache.digestMisses != 0 || stampCache.digestStores != 0 {
				t.Fatalf("noCache touched stampCache: hits=%d misses=%d stores=%d",
					stampCache.digestHits, stampCache.digestMisses, stampCache.digestStores)
			}

			for _, noCache := range []bool{false, true} {
				plan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
					WorktreeDir: proj,
					Targets:     []string{"App/Main.lean"},
					NoCache:     noCache,
				})
				if err != nil {
					t.Fatalf("PlanCheck(noCache=%v): %v", noCache, err)
				}
				pm := planModuleByName(t, plan, "App.Main")
				if pm.ExternalEnvDigest != want {
					t.Fatalf("PlanCheck(noCache=%v) digest %s != serial reference %s",
						noCache, pm.ExternalEnvDigest.Hex(), want.Hex())
				}
			}
		})
	}
}

func TestExternalImportParallelHashFirstErrorInIndexOrder(t *testing.T) {
	if os.Geteuid() == 0 {
		t.Skip("root ignores chmod 0o000 read permissions")
	}
	tcID := mockTestToolchain(t)
	ctx := context.Background()
	proj := t.TempDir()
	writeTBFile(t, filepath.Join(proj, "lean-toolchain"), tcID+"\n")
	tc, err := toolchain.Resolve(ctx, proj, toolchain.ResolveOptions{})
	if err != nil {
		t.Fatalf("toolchain.Resolve: %v", err)
	}

	pkgLib := filepath.Join(t.TempDir(), "dep", ".lake", "build", "lib", "lean")
	const numMods = 40
	var seeds []string
	for i := 0; i < numMods; i++ {
		mod := fmt.Sprintf("Ext.E%02d", i)
		seeds = append(seeds, mod)
		stem := filepath.Join(pkgLib, "Ext", fmt.Sprintf("E%02d", i))
		writePaddedSyntheticOlean(t, stem+".olean", nil, 512)
		writeTBFile(t, stem+".olean.server", fmt.Sprintf("srv-%d", i))
	}
	pkgDirs := []ReadOnlySearchDir{ReadOnlySearchDir(pkgLib)}

	// Make two .olean.server artifacts unreadable at indices 4 and 31 in seed order.
	firstBad := filepath.Join(pkgLib, "Ext", "E04.olean.server")
	secondBad := filepath.Join(pkgLib, "Ext", "E31.olean.server")
	for _, p := range []string{firstBad, secondBad} {
		if err := os.Chmod(p, 0o000); err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() { _ = os.Chmod(p, 0o644) })
	}

	for _, noCache := range []bool{false, true} {
		for iter := 0; iter < 10; iter++ {
			_, err := ComputeModuleExternalEnvDigestWithCache(tc, pkgDirs, seeds, nil, nil, nil, noCache)
			if err == nil {
				t.Fatalf("noCache=%v iter=%d: expected hash error", noCache, iter)
			}
			if !strings.Contains(err.Error(), firstBad) {
				t.Fatalf("noCache=%v iter=%d: got err %q, want first failing artifact %q", noCache, iter, err.Error(), firstBad)
			}
		}
	}

	// Unreadable base .olean must also fail loudly with strict hash error.
	if err := os.Chmod(firstBad, 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.Chmod(secondBad, 0o644); err != nil {
		t.Fatal(err)
	}
	badOlean := filepath.Join(pkgLib, "Ext", "E02.olean")
	if err := os.Chmod(badOlean, 0o000); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = os.Chmod(badOlean, 0o644) })
	_, err = ComputeModuleExternalEnvDigestWithCache(tc, pkgDirs, seeds, nil, nil, nil, true)
	if err == nil || !strings.Contains(err.Error(), badOlean) {
		t.Fatalf("unreadable base .olean got err=%v, want error naming %q", err, badOlean)
	}
}

type coldExternalBenchFixture struct {
	tc        Toolchain
	projDir   string
	cacheRoot string
	pkgDirs   []ReadOnlySearchDir
	seed      string
	fileCount int
}

func setupColdExternalBenchFixture(tb testing.TB, numMods int, padBytes int) coldExternalBenchFixture {
	tb.Helper()
	tcID := setupMockToolchainForTB(tb)
	proj := tb.TempDir()
	cacheRoot := tb.TempDir()

	writeTBFile(tb, filepath.Join(proj, "lean-toolchain"), tcID+"\n")
	writeTBFile(tb, filepath.Join(proj, "lakefile.toml"), "name = \"app\"\n[[lean_lib]]\nname = \"App\"\n")
	writeTBFile(tb, filepath.Join(proj, "lake-manifest.json"), testDepManifest)

	pkgLib := filepath.Join(proj, ".lake", "packages", "dep", ".lake", "build", "lib", "lean")
	srvPayload := bytes.Repeat([]byte("lean-server-olean-data-"), padBytes/23+1)[:padBytes]
	for i := 0; i < numMods; i++ {
		var imps []string
		for step := 1; step <= 4; step++ {
			if prev := i - step; prev >= 0 {
				imps = append(imps, fmt.Sprintf("Ext.C%03d", prev))
			}
		}
		stem := filepath.Join(pkgLib, "Ext", fmt.Sprintf("C%03d", i))
		writePaddedSyntheticOlean(tb, stem+".olean", imps, padBytes)
		if err := os.WriteFile(stem+".olean.server", srvPayload, 0o644); err != nil {
			tb.Fatalf("write server olean: %v", err)
		}
	}

	seed := fmt.Sprintf("Ext.C%03d", numMods-1)
	writeTBFile(tb, filepath.Join(proj, "App", "Main.lean"), fmt.Sprintf("import %s\ndef mainVal : Nat := 42\n", seed))

	tc, err := toolchain.Resolve(context.Background(), proj, toolchain.ResolveOptions{})
	if err != nil {
		tb.Fatalf("toolchain.Resolve: %v", err)
	}
	return coldExternalBenchFixture{
		tc:        tc,
		projDir:   proj,
		cacheRoot: cacheRoot,
		pkgDirs:   []ReadOnlySearchDir{ReadOnlySearchDir(pkgLib)},
		seed:      seed,
		fileCount: numMods * 2,
	}
}

func BenchmarkExternalImportColdHash(b *testing.B) {
	cases := []struct {
		name     string
		numMods  int
		padBytes int
	}{
		{"large_256files_64MiB_nocache", 128, 256 * 1024},
		{"small_16files_4MiB_nocache", 8, 256 * 1024},
	}
	for _, tc := range cases {
		b.Run(tc.name, func(b *testing.B) {
			fx := setupColdExternalBenchFixture(b, tc.numMods, tc.padBytes)
			b.SetBytes(int64(fx.fileCount * tc.padBytes))
			b.ReportAllocs()
			b.ResetTimer()
			var acc Hash256
			for i := 0; i < b.N; i++ {
				d, err := ComputeModuleExternalEnvDigestWithCache(fx.tc, fx.pkgDirs, []string{fx.seed}, nil, nil, nil, true)
				if err != nil {
					b.Fatalf("ComputeModuleExternalEnvDigestWithCache: %v", err)
				}
				for k := range acc {
					acc[k] ^= d[k]
				}
			}
			benchExternalDigestSink = acc
		})
	}
}

func BenchmarkPlanCheckColdExternalImports(b *testing.B) {
	cases := []struct {
		name     string
		numMods  int
		padBytes int
	}{
		{"large_256files_64MiB_nocache", 128, 256 * 1024},
		{"small_16files_4MiB_nocache", 8, 256 * 1024},
	}
	for _, tc := range cases {
		b.Run(tc.name, func(b *testing.B) {
			fx := setupColdExternalBenchFixture(b, tc.numMods, tc.padBytes)
			ctx := context.Background()
			in := CheckPlanInput{
				WorktreeDir: fx.projDir,
				Targets:     []string{"App/Main.lean"},
				NoCache:     true,
			}
			b.SetBytes(int64(fx.fileCount * tc.padBytes))
			b.ReportAllocs()
			b.ResetTimer()
			var acc Hash256
			for i := 0; i < b.N; i++ {
				plan, err := PlanCheck(ctx, fx.cacheRoot, in)
				if err != nil {
					b.Fatalf("PlanCheck: %v", err)
				}
				for _, lvl := range plan.Levels {
					for _, pm := range lvl {
						for k := range acc {
							acc[k] ^= pm.ExternalEnvDigest[k]
						}
					}
				}
			}
			benchExternalDigestSink = acc
		})
	}
}
