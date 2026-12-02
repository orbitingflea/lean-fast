package workspace

import (
	"context"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"sync"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

func TestReadOleanImportsRealToolchainAndErrors(t *testing.T) {
	tcID := installedTestToolchainID(t)
	proj := t.TempDir()
	mustWriteFile(t, filepath.Join(proj, "lean-toolchain"), tcID+"\n")
	tc, err := toolchain.Resolve(context.Background(), proj, toolchain.ResolveOptions{})
	if err != nil {
		t.Fatalf("toolchain.Resolve: %v", err)
	}
	libDir := string(tc.Sysroot.LibLeanDir())

	t.Run("real_init_and_core_olean", func(t *testing.T) {
		imps, ok, err := readOleanImports(filepath.Join(libDir, "Init.olean"))
		if err != nil || !ok {
			t.Fatalf("ReadOleanImports(Init.olean) = (%v, %v, %v)", imps, ok, err)
		}
		if !slices.Contains(imps, "Init.Prelude") || !slices.Contains(imps, "Init.Core") {
			t.Fatalf("Init.olean imports missing Init.Prelude/Init.Core: %v", imps)
		}

		coreImps, ok, err := readOleanImports(filepath.Join(libDir, "Init", "Core.olean"))
		if err != nil || !ok {
			t.Fatalf("ReadOleanImports(Init/Core.olean) = (%v, %v, %v)", coreImps, ok, err)
		}
		if len(coreImps) == 0 {
			t.Fatalf("expected non-empty Init.Core imports")
		}

		preImps, ok, err := readOleanImports(filepath.Join(libDir, "Init", "Prelude.olean"))
		if err != nil || !ok {
			t.Fatalf("ReadOleanImports(Init/Prelude.olean) = (%v, %v, %v)", preImps, ok, err)
		}
		if len(preImps) != 0 {
			t.Fatalf("Init.Prelude should have 0 imports, got %v", preImps)
		}
	})

	t.Run("synthetic_stub_returns_not_ok_no_err", func(t *testing.T) {
		p := filepath.Join(t.TempDir(), "Stub.olean")
		mustWriteFile(t, p, "not-an-olean-binary")
		imps, ok, err := readOleanImports(p)
		if err != nil || ok || len(imps) != 0 {
			t.Fatalf("got (%v, %v, %v), want (nil, false, nil)", imps, ok, err)
		}
	})

	t.Run("corrupt_and_unsupported_version_fail_closed", func(t *testing.T) {
		dir := t.TempDir()
		trunc := filepath.Join(dir, "Trunc.olean")
		mustWriteFile(t, trunc, "olean\x02short")
		if _, ok, err := readOleanImports(trunc); err == nil || ok {
			t.Fatalf("expected error on truncated olean, got ok=%v err=%v", ok, err)
		}

		badVer := make([]byte, oleanV2HeaderSize+8)
		copy(badVer, "olean")
		badVer[5] = 99
		badPath := filepath.Join(dir, "BadVer.olean")
		if err := os.WriteFile(badPath, badVer, 0o644); err != nil {
			t.Fatal(err)
		}
		if _, ok, err := readOleanImports(badPath); err == nil || ok {
			t.Fatalf("expected error on unsupported olean version, got ok=%v err=%v", ok, err)
		}
	})
}

func TestPerFileExternalImportDigestIgnoresUnrelatedModules(t *testing.T) {
	tcID := installedTestToolchainID(t)
	ctx := context.Background()
	cacheRoot := t.TempDir()
	proj := t.TempDir()

	mustWriteFile(t, filepath.Join(proj, "lean-toolchain"), tcID+"\n")
	mustWriteFile(t, filepath.Join(proj, "lakefile.toml"), "name = \"app\"\n[[lean_lib]]\nname = \"App\"\n")
	mustWriteFile(t, filepath.Join(proj, "lake-manifest.json"), `{
		"version": "1.3.0",
		"packagesDir": ".lake/packages",
		"packages": [{"name": "dep", "type": "git", "rev": "abc123"}]
	}`)

	pkgRoot := filepath.Join(proj, ".lake", "packages", "dep")
	pkgLib := filepath.Join(pkgRoot, ".lake", "build", "lib", "lean")
	fooOlean := filepath.Join(pkgLib, "Foo.olean")
	fooSubOlean := filepath.Join(pkgLib, "Foo", "Sub.olean")
	mustWriteFile(t, filepath.Join(pkgRoot, "Foo.lean"), "import Foo.Sub\ndef fooVal : Nat := 1\n")
	mustWriteFile(t, fooOlean, "fake-foo-v1")
	mustWriteFile(t, fooSubOlean, "fake-foosub-v1")

	mustWriteFile(t, filepath.Join(proj, "App", "A.lean"), "import Foo\ndef a : Nat := 1\n")
	mustWriteFile(t, filepath.Join(proj, "App", "D.lean"), "import App.A\ndef d : Nat := 2\n")
	mustWriteFile(t, filepath.Join(proj, "App", "Indep.lean"), "def indep : Nat := 3\n")

	getDigests := func(target string) (ext Hash256, opts Hash256) {
		t.Helper()
		plan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
			WorktreeDir: proj,
			Targets:     []string{target},
		})
		if err != nil {
			t.Fatalf("PlanCheck(%s): %v", target, err)
		}
		for _, lvl := range plan.Levels {
			for _, pm := range lvl {
				if pm.IsTarget {
					return pm.ExternalEnvDigest, pm.OptsHash
				}
			}
		}
		t.Fatalf("target %s not found in plan", target)
		return Hash256{}, Hash256{}
	}

	aExt1, aOpts1 := getDigests("App/A.lean")
	dExt1, dOpts1 := getDigests("App/D.lean")
	iExt1, iOpts1 := getDigests("App/Indep.lean")

	// Add brand-new unrelated external module Bar.olean: NONE of A, D, or Indep should change!
	barOlean := filepath.Join(pkgLib, "Bar.olean")
	mustWriteFile(t, barOlean, "brand-new-unrelated-bar-module")

	aExt2, aOpts2 := getDigests("App/A.lean")
	dExt2, dOpts2 := getDigests("App/D.lean")
	iExt2, iOpts2 := getDigests("App/Indep.lean")
	if aExt2 != aExt1 || aOpts2 != aOpts1 {
		t.Fatalf("unrelated Bar.olean invalidated App.A digest: ext %s->%s opts %s->%s",
			aExt1.Hex(), aExt2.Hex(), aOpts1.Hex(), aOpts2.Hex())
	}
	if dExt2 != dExt1 || dOpts2 != dOpts1 {
		t.Fatalf("unrelated Bar.olean invalidated App.D digest")
	}
	if iExt2 != iExt1 || iOpts2 != iOpts1 {
		t.Fatalf("unrelated Bar.olean invalidated App.Indep digest")
	}

	// Mutate transitive external dep Foo/Sub.olean -> BOTH A and D MUST invalidate; Indep MUST NOT!
	fixed := time.Date(2026, 5, 1, 12, 0, 0, 0, time.UTC)
	mustWriteFile(t, fooSubOlean, "fake-foosub-v2")
	_ = os.Chtimes(fooSubOlean, fixed, fixed)

	aExt3, aOpts3 := getDigests("App/A.lean")
	dExt3, dOpts3 := getDigests("App/D.lean")
	iExt3, iOpts3 := getDigests("App/Indep.lean")
	if aExt3 == aExt1 || aOpts3 == aOpts1 {
		t.Fatal("expected modifying transitive dep Foo/Sub.olean to invalidate App.A")
	}
	if dExt3 == dExt1 || dOpts3 == dOpts1 {
		t.Fatal("expected modifying transitive dep Foo/Sub.olean to invalidate downstream App.D")
	}
	if iExt3 != iExt1 || iOpts3 != iOpts1 {
		t.Fatal("modifying Foo/Sub.olean must NOT invalidate unrelated App.Indep")
	}

	// Mutate direct external dep Foo.olean with same size -> A invalidates again, Indep stays stable.
	mustWriteFile(t, fooOlean, "fake-foo-v2")
	aExt4, _ := getDigests("App/A.lean")
	iExt4, _ := getDigests("App/Indep.lean")
	if aExt4 == aExt3 {
		t.Fatal("expected modifying Foo.olean to invalidate App.A")
	}
	if iExt4 != iExt1 {
		t.Fatal("modifying Foo.olean must NOT invalidate unrelated App.Indep")
	}
}

func TestExternalImportHeaderAndSeedCacheReuse(t *testing.T) {
	tcID := installedTestToolchainID(t)
	ctx := context.Background()
	cacheRoot := t.TempDir()
	proj := t.TempDir()

	mustWriteFile(t, filepath.Join(proj, "lean-toolchain"), tcID+"\n")
	mustWriteFile(t, filepath.Join(proj, "lakefile.toml"), "name = \"app\"\n[[lean_lib]]\nname = \"App\"\n")
	mustWriteFile(t, filepath.Join(proj, "lake-manifest.json"), `{
		"version": "1.3.0",
		"packagesDir": ".lake/packages",
		"packages": [{"name": "dep", "type": "git", "rev": "abc123"}]
	}`)

	tc, err := toolchain.Resolve(ctx, proj, toolchain.ResolveOptions{})
	if err != nil {
		t.Fatalf("toolchain.Resolve: %v", err)
	}
	// Copy a real .olean so readOleanImports decodes an actual Lean 4 v2 header.
	preludeBytes, err := os.ReadFile(filepath.Join(string(tc.Sysroot.LibLeanDir()), "Init", "Prelude.olean"))
	if err != nil {
		t.Fatalf("read Prelude.olean: %v", err)
	}

	pkgRoot := filepath.Join(proj, ".lake", "packages", "dep")
	pkgLib := filepath.Join(pkgRoot, ".lake", "build", "lib", "lean")
	if err := os.MkdirAll(pkgLib, 0o755); err != nil {
		t.Fatal(err)
	}
	fooOlean := filepath.Join(pkgLib, "Foo.olean")
	if err := os.WriteFile(fooOlean, preludeBytes, 0o644); err != nil {
		t.Fatal(err)
	}

	mustWriteFile(t, filepath.Join(proj, "App", "A.lean"), "import Foo\ndef a : Nat := 1\n")
	mustWriteFile(t, filepath.Join(proj, "App", "B.lean"), "import Foo\ndef b : Nat := 2\n")

	planFor := func(targets ...string) *CheckPlan {
		t.Helper()
		p, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
			WorktreeDir: proj,
			Targets:     targets,
		})
		if err != nil {
			t.Fatalf("PlanCheck(%v): %v", targets, err)
		}
		return p
	}
	targetDigest := func(p *CheckPlan, mod string) Hash256 {
		t.Helper()
		for _, lvl := range p.Levels {
			for _, pm := range lvl {
				if pm.Module == mod {
					return pm.ExternalEnvDigest
				}
			}
		}
		t.Fatalf("module %s missing from plan", mod)
		return Hash256{}
	}

	// Cold call decodes Foo.olean once (shared seed set across A and B).
	decBefore := oleanHeaderDecodeCount.Load()
	compBefore := extDigestComputeCounter.Load()
	p1 := planFor("App/A.lean", "App/B.lean")
	dA1 := targetDigest(p1, "App.A")
	dB1 := targetDigest(p1, "App.B")
	if dA1 != dB1 {
		t.Fatalf("expected matching external digests for same seeds: %s vs %s", dA1.Hex(), dB1.Hex())
	}
	decCold := oleanHeaderDecodeCount.Load() - decBefore
	compCold := extDigestComputeCounter.Load() - compBefore
	if decCold != 1 {
		t.Fatalf("cold call decoded Foo.olean %d times, want 1", decCold)
	}
	if compCold != 1 {
		t.Fatalf("cold call computed identical seed closure %d times, want 1", compCold)
	}

	// Repeat multi-target PlanCheck reuses StrictFileStamp-keyed header cache (0 extra decodes)
	// and deduplicates the shared seed closure within the call (1 compute across A and B).
	decBefore2 := oleanHeaderDecodeCount.Load()
	compBefore2 := extDigestComputeCounter.Load()
	p2 := planFor("App/A.lean", "App/B.lean")
	if got := targetDigest(p2, "App.A"); got != dA1 {
		t.Fatalf("warm digest mismatch: %s vs %s", got.Hex(), dA1.Hex())
	}
	if runtime.GOOS == "linux" || runtime.GOOS == "darwin" {
		if dec := oleanHeaderDecodeCount.Load() - decBefore2; dec != 0 {
			t.Fatalf("warm repeat re-decoded %d olean headers, want 0", dec)
		}
	}
	if comp := extDigestComputeCounter.Load() - compBefore2; comp != 1 {
		t.Fatalf("repeat multi-target PlanCheck computed shared seed closure %d times, want 1", comp)
	}

	// Single-target PlanCheck yields the exact same digest as multi-target PlanCheck.
	pSolo := planFor("App/A.lean")
	if got := targetDigest(pSolo, "App.A"); got != dA1 {
		t.Fatalf("solo digest mismatch: %s vs %s", got.Hex(), dA1.Hex())
	}

	// Add unrelated sibling Bar.olean: Foo.olean header decode MUST hit the StrictFileStamp-keyed
	// cache (0 extra decodes) and digest MUST stay identical.
	mustWriteFile(t, filepath.Join(pkgLib, "Bar.olean"), "unrelated-bar")
	decBefore3 := oleanHeaderDecodeCount.Load()
	p3 := planFor("App/A.lean")
	if got := targetDigest(p3, "App.A"); got != dA1 {
		t.Fatalf("adding unrelated Bar.olean changed App.A digest: %s -> %s", dA1.Hex(), got.Hex())
	}
	if runtime.GOOS == "linux" || runtime.GOOS == "darwin" {
		if dec := oleanHeaderDecodeCount.Load() - decBefore3; dec != 0 {
			t.Fatalf("adding unrelated Bar.olean re-decoded Foo.olean %d times, want 0", dec)
		}
	}

	// Overwrite Foo.olean with different content + backdated mtime: MUST miss cache and change digest.
	fixed := time.Date(2026, 6, 1, 12, 0, 0, 0, time.UTC)
	mustWriteFile(t, fooOlean, "modified-foo-stub")
	_ = os.Chtimes(fooOlean, fixed, fixed)
	decBefore4 := oleanHeaderDecodeCount.Load()
	p4 := planFor("App/A.lean")
	if got := targetDigest(p4, "App.A"); got == dA1 {
		t.Fatalf("expected modified Foo.olean to invalidate App.A digest")
	}
	if dec := oleanHeaderDecodeCount.Load() - decBefore4; dec != 1 {
		t.Fatalf("expected modified Foo.olean to decode once, got %d", dec)
	}
}

func TestPlanCheckExternalDigestInvariantUnderUnrelatedTargetsAndShadowing(t *testing.T) {
	tcID := installedTestToolchainID(t)
	ctx := context.Background()
	cacheRoot := t.TempDir()
	proj := t.TempDir()

	mustWriteFile(t, filepath.Join(proj, "lean-toolchain"), tcID+"\n")
	mustWriteFile(t, filepath.Join(proj, "lakefile.toml"),
		"name = \"app\"\n[[lean_lib]]\nname = \"App\"\n[[lean_lib]]\nname = \"Shadow\"\n")
	mustWriteFile(t, filepath.Join(proj, "lake-manifest.json"), `{
		"version": "1.3.0",
		"packagesDir": ".lake/packages",
		"packages": [{"name": "dep", "type": "git", "rev": "abc123"}]
	}`)

	pkgRoot := filepath.Join(proj, ".lake", "packages", "dep")
	pkgLib := filepath.Join(pkgRoot, ".lake", "build", "lib", "lean")
	mustWriteFile(t, filepath.Join(pkgRoot, "Foo.lean"), "import Shadow\ndef foo : Nat := 1\n")
	mustWriteFile(t, filepath.Join(pkgLib, "Foo.olean"), "fake-foo-v1")
	shadowOlean := filepath.Join(pkgLib, "Shadow.olean")
	mustWriteFile(t, shadowOlean, "external-shadow-v1")

	mustWriteFile(t, filepath.Join(proj, "App", "A.lean"), "import Foo\ndef a : Nat := 1\n")
	mustWriteFile(t, filepath.Join(proj, "Shadow.lean"), "def localShadow : Nat := 2\n")

	getExt := func(targets ...string) (Hash256, Hash256) {
		t.Helper()
		p, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
			WorktreeDir: proj,
			Targets:     targets,
		})
		if err != nil {
			t.Fatalf("PlanCheck(%v): %v", targets, err)
		}
		for _, lvl := range p.Levels {
			for _, pm := range lvl {
				if pm.Module == "App.A" {
					return pm.ExternalEnvDigest, pm.OptsHash
				}
			}
		}
		t.Fatalf("App.A missing from plan for %v", targets)
		return Hash256{}, Hash256{}
	}

	soloExt1, soloOpts1 := getExt("App/A.lean")
	multiExt1, multiOpts1 := getExt("App/A.lean", "Shadow.lean")
	if soloExt1 != multiExt1 || soloOpts1 != multiOpts1 {
		t.Fatalf("App.A external digest varied with unrelated target Shadow.lean: solo=%s multi=%s",
			soloExt1.Hex(), multiExt1.Hex())
	}

	// Mutating external Shadow.olean MUST invalidate App.A in multi-target plan even though
	// unrelated local Shadow.lean is in the same plan.
	mustWriteFile(t, shadowOlean, "external-shadow-v2")
	soloExt2, _ := getExt("App/A.lean")
	multiExt2, _ := getExt("App/A.lean", "Shadow.lean")
	if soloExt2 == soloExt1 {
		t.Fatal("expected external Shadow.olean mutation to invalidate solo App.A")
	}
	if multiExt2 != soloExt2 {
		t.Fatalf("multi-target App.A diverged after external Shadow.olean edit: multi=%s solo=%s",
			multiExt2.Hex(), soloExt2.Hex())
	}
}

type mockExternalStampCache struct {
	mu           sync.Mutex
	prefetchBat  int
	prefetchDirs int
	digests      map[string]struct {
		stamp fsutil.StrictFileStamp
		sum   fsutil.Hash256
	}
	oleans map[string]struct {
		stamp   fsutil.StrictFileStamp
		imports []string
		isV2    bool
	}
	oleanHits   int
	oleanMisses int
	oleanStores int
}

func newMockExternalStampCache() *mockExternalStampCache {
	return &mockExternalStampCache{
		digests: make(map[string]struct {
			stamp fsutil.StrictFileStamp
			sum   fsutil.Hash256
		}),
		oleans: make(map[string]struct {
			stamp   fsutil.StrictFileStamp
			imports []string
			isV2    bool
		}),
	}
}

func (m *mockExternalStampCache) PrefetchDir(string) {
	m.mu.Lock()
	m.prefetchDirs++
	m.mu.Unlock()
}

func (m *mockExternalStampCache) PrefetchPaths(paths []string) {
	if len(paths) == 0 {
		return
	}
	m.mu.Lock()
	m.prefetchBat++
	m.mu.Unlock()
}

func (m *mockExternalStampCache) LookupDigest(path string, stamp fsutil.StrictFileStamp) (fsutil.Hash256, bool) {
	m.mu.Lock()
	defer m.mu.Unlock()
	if e, ok := m.digests[filepath.Clean(path)]; ok && e.stamp == stamp {
		return e.sum, true
	}
	return fsutil.Hash256{}, false
}

func (m *mockExternalStampCache) StoreDigest(path string, stamp fsutil.StrictFileStamp, sum fsutil.Hash256) {
	m.mu.Lock()
	defer m.mu.Unlock()
	m.digests[filepath.Clean(path)] = struct {
		stamp fsutil.StrictFileStamp
		sum   fsutil.Hash256
	}{stamp: stamp, sum: sum}
}

func (m *mockExternalStampCache) LookupOleanImports(path string, stamp fsutil.StrictFileStamp) ([]string, bool, bool) {
	m.mu.Lock()
	defer m.mu.Unlock()
	if e, ok := m.oleans[filepath.Clean(path)]; ok && e.stamp == stamp {
		m.oleanHits++
		return slices.Clone(e.imports), e.isV2, true
	}
	m.oleanMisses++
	return nil, false, false
}

func (m *mockExternalStampCache) StoreOleanImports(path string, stamp fsutil.StrictFileStamp, imports []string, isV2 bool) {
	m.mu.Lock()
	defer m.mu.Unlock()
	m.oleanStores++
	m.oleans[filepath.Clean(path)] = struct {
		stamp   fsutil.StrictFileStamp
		imports []string
		isV2    bool
	}{stamp: stamp, imports: slices.Clone(imports), isV2: isV2}
}

func TestPersistentOleanImportsCacheWaveBatchAndBypass(t *testing.T) {
	if runtime.GOOS != "linux" && runtime.GOOS != "darwin" {
		t.Skip("StrictFileStamp requires linux or darwin")
	}
	tcID := installedTestToolchainID(t)
	ctx := context.Background()
	proj := t.TempDir()
	mustWriteFile(t, filepath.Join(proj, "lean-toolchain"), tcID+"\n")
	tc, err := toolchain.Resolve(ctx, proj, toolchain.ResolveOptions{})
	if err != nil {
		t.Fatalf("toolchain.Resolve: %v", err)
	}
	coreBytes, err := os.ReadFile(filepath.Join(string(tc.Sysroot.LibLeanDir()), "Init", "Core.olean"))
	if err != nil {
		t.Fatalf("read Init/Core.olean: %v", err)
	}

	pkgLib := filepath.Join(t.TempDir(), "dep", ".lake", "build", "lib", "lean")
	if err := os.MkdirAll(pkgLib, 0o755); err != nil {
		t.Fatal(err)
	}
	fooPath := filepath.Join(pkgLib, "Foo.olean")
	if err := os.WriteFile(fooPath, coreBytes, 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(pkgLib, "Foo.olean.server"), []byte("srv-part"), 0o644); err != nil {
		t.Fatal(err)
	}
	barPath := filepath.Join(pkgLib, "Bar.olean")
	if err := os.WriteFile(barPath, []byte("stub-bar"), 0o644); err != nil {
		t.Fatal(err)
	}
	pkgDirs := []ReadOnlySearchDir{ReadOnlySearchDir(pkgLib)}

	// Clear in-memory olean cache and restore after test.
	oleanImportsMu.Lock()
	prevMap := oleanImportsCache
	oleanImportsCache = make(map[fsutil.StrictFileStamp]oleanImportsCacheEntry, 1024)
	oleanImportsMu.Unlock()
	t.Cleanup(func() {
		oleanImportsMu.Lock()
		oleanImportsCache = prevMap
		oleanImportsMu.Unlock()
	})

	// Ground truth computed with noCache=true (no caches consulted).
	golden, err := ComputeModuleExternalEnvDigestWithCache(tc, pkgDirs, []string{"Foo", "Bar"}, nil, nil, nil, true)
	if err != nil {
		t.Fatalf("golden digest: %v", err)
	}

	// Cold call with persistent cache: populates both Foo and Bar inside 1 wave batch.
	mock := newMockExternalStampCache()
	dec0 := oleanHeaderDecodeCount.Load()
	cold, err := ComputeModuleExternalEnvDigestWithCache(tc, pkgDirs, []string{"Foo", "Bar"}, nil, mock, mock, false)
	if err != nil {
		t.Fatalf("cold digest: %v", err)
	}
	if cold != golden {
		t.Fatalf("cold digest %s != golden %s", cold.Hex(), golden.Hex())
	}
	if mock.prefetchBat != 1 {
		t.Fatalf("expected 1 batched PrefetchPaths call for seed wave [Foo, Bar], got %d", mock.prefetchBat)
	}
	if got := oleanHeaderDecodeCount.Load() - dec0; got != 2 {
		t.Fatalf("cold decoded %d olean headers, want 2", got)
	}
	if mock.oleanStores != 2 {
		t.Fatalf("expected 2 stored olean entries, got %d", mock.oleanStores)
	}

	// Reset in-memory oleanImportsCache to simulate a brand-new subprocess.
	oleanImportsMu.Lock()
	oleanImportsCache = make(map[fsutil.StrictFileStamp]oleanImportsCacheEntry, 1024)
	oleanImportsMu.Unlock()

	mock.oleanHits, mock.oleanMisses, mock.oleanStores = 0, 0, 0
	dec1 := oleanHeaderDecodeCount.Load()
	warm, err := ComputeModuleExternalEnvDigestWithCache(tc, pkgDirs, []string{"Foo", "Bar"}, nil, mock, mock, false)
	if err != nil {
		t.Fatalf("warm digest: %v", err)
	}
	if warm != golden {
		t.Fatalf("warm digest %s != golden %s", warm.Hex(), golden.Hex())
	}
	if got := oleanHeaderDecodeCount.Load() - dec1; got != 0 {
		t.Fatalf("warm persistent cache call decoded %d headers, want 0", got)
	}
	if mock.oleanHits != 2 || mock.oleanMisses != 0 || mock.oleanStores != 0 {
		t.Fatalf("warm olean cache stats = (hits=%d misses=%d stores=%d), want (2, 0, 0)",
			mock.oleanHits, mock.oleanMisses, mock.oleanStores)
	}

	// noCache=true MUST bypass BOTH in-memory and persistent poisoned olean caches.
	fooSt, err := os.Stat(fooPath)
	if err != nil {
		t.Fatal(err)
	}
	fooStamp, ok := fsutil.StrictStampFromStat(fooSt)
	if !ok {
		t.Fatal("expected StrictStampFromStat on Foo.olean")
	}
	mock.StoreOleanImports(fooPath, fooStamp, []string{"Poison.Module"}, true)
	oleanImportsMu.Lock()
	oleanImportsCache[fooStamp] = oleanImportsCacheEntry{imports: []string{"Poison.Module"}, isOleanV2: true}
	oleanImportsMu.Unlock()
	dec2 := oleanHeaderDecodeCount.Load()
	bypass, err := ComputeModuleExternalEnvDigestWithCache(tc, pkgDirs, []string{"Foo", "Bar"}, nil, mock, mock, true)
	if err != nil {
		t.Fatalf("bypass digest: %v", err)
	}
	if bypass != golden {
		t.Fatalf("noCache digest %s != golden %s (used poison cache!)", bypass.Hex(), golden.Hex())
	}
	if got := oleanHeaderDecodeCount.Load() - dec2; got != 2 {
		t.Fatalf("noCache expected 2 live decodes, got %d", got)
	}

	// Corrupt .olean errors must NEVER be cached into OleanImportsCache.
	corruptPath := filepath.Join(t.TempDir(), "Bad.olean")
	mustWriteFile(t, corruptPath, "olean\x02short")
	corruptSt, err := os.Stat(corruptPath)
	if err != nil {
		t.Fatal(err)
	}
	beforeCorruptStores := mock.oleanStores
	if _, _, rErr := readOleanImportsWithCache(corruptPath, corruptSt, mock, false); rErr == nil {
		t.Fatal("expected error reading corrupt olean")
	}
	if mock.oleanStores != beforeCorruptStores {
		t.Fatal("corrupt olean must not be stored into OleanImportsCache")
	}

	// TOCTOU race: stale pre-read FileInfo captured before write must NOT cache under old stamp.
	racePath := filepath.Join(t.TempDir(), "Race.olean")
	if err := os.WriteFile(racePath, []byte("aaaa"), 0o644); err != nil {
		t.Fatal(err)
	}
	fixed := time.Unix(1700000200, 123000)
	_ = os.Chtimes(racePath, fixed, fixed)
	staleSt, err := os.Stat(racePath)
	if err != nil {
		t.Fatal(err)
	}
	// Overwrite with a different size and restore the same mtime. A same-size overwrite can land
	// in the same coarse ctime tick and leave the stamp unchanged, so the size change keeps the
	// stale stamp distinct from the live file on every run.
	if err := os.WriteFile(racePath, []byte("bbbbb"), 0o644); err != nil {
		t.Fatal(err)
	}
	_ = os.Chtimes(racePath, fixed, fixed)
	liveSt, err := os.Stat(racePath)
	if err != nil {
		t.Fatal(err)
	}
	staleStamp, staleOK := fsutil.StrictStampFromStat(staleSt)
	liveStamp, liveOK := fsutil.StrictStampFromStat(liveSt)
	if !staleOK || !liveOK || staleStamp == liveStamp {
		t.Fatal("test setup: overwrite must change the strict stamp")
	}
	raceCache := newMockExternalStampCache()
	if _, isV2, rErr := readOleanImportsWithCache(racePath, staleSt, raceCache, false); rErr != nil || isV2 {
		t.Fatalf("readOleanImportsWithCache(race) = (isV2=%v, err=%v)", isV2, rErr)
	}
	if raceCache.oleanStores != 0 {
		t.Fatalf("TOCTOU overwrite must NOT be cached in OleanImportsCache, got stores=%d", raceCache.oleanStores)
	}
}
