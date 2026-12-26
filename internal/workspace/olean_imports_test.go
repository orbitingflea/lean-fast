package workspace

import (
	"bytes"
	"context"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"
	"unicode/utf8"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

func TestReadOleanImportsRealToolchainAndErrors(t *testing.T) {
	libDir := installedTestSysrootLibDir(t)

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
		mustWriteFile(t, badPath, string(badVer))
		if _, ok, err := readOleanImports(badPath); err == nil || ok {
			t.Fatalf("expected error on unsupported olean version, got ok=%v err=%v", ok, err)
		}
	})
}

func TestPerFileExternalImportDigestIgnoresUnrelatedModules(t *testing.T) {
	tcID := mockTestToolchain(t)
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

	// Mutate direct external dep Foo.olean -> A invalidates again, Indep stays stable.
	mustWriteFile(t, fooOlean, "fake-foo-v2-changed")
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
	realLibDir := installedTestSysrootLibDir(t)
	preludeBytes, err := os.ReadFile(filepath.Join(realLibDir, "Init", "Prelude.olean"))
	if err != nil {
		t.Fatalf("read Prelude.olean: %v", err)
	}
	tcID := mockTestToolchain(t)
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
	mustWriteFile(t, fooOlean, string(preludeBytes))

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
		return planModuleByName(t, p, mod).ExternalEnvDigest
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
	tcID := mockTestToolchain(t)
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
		pm := planModuleByName(t, p, "App.A")
		return pm.ExternalEnvDigest, pm.OptsHash
	}

	soloExt1, soloOpts1 := getExt("App/A.lean")
	multiExt1, multiOpts1 := getExt("App/A.lean", "Shadow.lean")
	if soloExt1 != multiExt1 || soloOpts1 != multiOpts1 {
		t.Fatalf("App.A external digest varied with unrelated target Shadow.lean: solo=%s multi=%s",
			soloExt1.Hex(), multiExt1.Hex())
	}

	// Mutating external Shadow.olean MUST invalidate App.A in multi-target plan even though
	// unrelated local Shadow.lean is in the same plan.
	mustWriteFile(t, shadowOlean, "external-shadow-v2-changed")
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

type mockDigestEntry struct {
	stamp fsutil.StrictFileStamp
	sum   fsutil.Hash256
}

type mockOleanEntry struct {
	stamp   fsutil.StrictFileStamp
	imports []string
	isV2    bool
}

type mockExternalStampCache struct {
	mu          sync.Mutex
	prefetchBat int
	digests     map[string]mockDigestEntry
	oleans      map[string]mockOleanEntry
	oleanHits   int
	oleanMisses int
	oleanStores int
}

func newMockExternalStampCache() *mockExternalStampCache {
	return &mockExternalStampCache{
		digests: make(map[string]mockDigestEntry),
		oleans:  make(map[string]mockOleanEntry),
	}
}

func (m *mockExternalStampCache) PrefetchDir(string) {}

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
	m.digests[filepath.Clean(path)] = mockDigestEntry{stamp: stamp, sum: sum}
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
	m.oleans[filepath.Clean(path)] = mockOleanEntry{stamp: stamp, imports: slices.Clone(imports), isV2: isV2}
}

func TestPersistentOleanImportsCacheWaveBatchAndBypass(t *testing.T) {
	if runtime.GOOS != "linux" && runtime.GOOS != "darwin" {
		t.Skip("StrictFileStamp requires linux or darwin")
	}
	realLibDir := installedTestSysrootLibDir(t)
	ctx := context.Background()
	coreBytes, err := os.ReadFile(filepath.Join(realLibDir, "Init", "Core.olean"))
	if err != nil {
		t.Fatalf("read Init/Core.olean: %v", err)
	}
	tcID := mockTestToolchain(t)
	proj := t.TempDir()
	mustWriteFile(t, filepath.Join(proj, "lean-toolchain"), tcID+"\n")
	tc, err := toolchain.Resolve(ctx, proj, toolchain.ResolveOptions{})
	if err != nil {
		t.Fatalf("toolchain.Resolve: %v", err)
	}

	pkgLib := filepath.Join(t.TempDir(), "dep", ".lake", "build", "lib", "lean")
	fooPath := filepath.Join(pkgLib, "Foo.olean")
	mustWriteFile(t, fooPath, string(coreBytes))
	mustWriteFile(t, filepath.Join(pkgLib, "Foo.olean.server"), "srv-part")
	barPath := filepath.Join(pkgLib, "Bar.olean")
	mustWriteFile(t, barPath, "stub-bar")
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
	mustWriteFile(t, racePath, "aaaa")
	fixed := time.Unix(1700000200, 123000)
	_ = os.Chtimes(racePath, fixed, fixed)
	staleSt, err := os.Stat(racePath)
	if err != nil {
		t.Fatal(err)
	}
	// Overwrite with a different size and restore the same mtime. A same-size overwrite can land
	// in the same coarse ctime tick and leave the stamp unchanged, so the size change keeps the
	// stale stamp distinct from the live file on every run.
	mustWriteFile(t, racePath, "bbbbb")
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

type testOleanBuilder struct {
	baseAddr uint64
	buf      []byte
	strings  map[string]uint64
	names    map[string]uint64
}

func newTestOleanBuilder(baseAddr uint64) *testOleanBuilder {
	b := &testOleanBuilder{
		baseAddr: baseAddr,
		buf:      make([]byte, oleanV2HeaderSize),
		strings:  make(map[string]uint64),
		names:    make(map[string]uint64),
	}
	copy(b.buf[0:5], oleanMagicPrefix)
	b.buf[5] = oleanVersion2
	binary.LittleEndian.PutUint64(b.buf[80:88], baseAddr)
	return b
}

func (b *testOleanBuilder) align8() {
	for len(b.buf)%8 != 0 {
		b.buf = append(b.buf, 0)
	}
}

func (b *testOleanBuilder) padTo(offset int) {
	if len(b.buf) < offset {
		b.buf = append(b.buf, make([]byte, offset-len(b.buf))...)
	}
}

func (b *testOleanBuilder) addString(s string) uint64 {
	if ptr, ok := b.strings[s]; ok {
		return ptr
	}
	b.align8()
	ptr := b.baseAddr + uint64(len(b.buf))
	var hdr [32]byte
	hdr[7] = oleanTagString
	sz := uint64(len(s) + 1)
	binary.LittleEndian.PutUint64(hdr[8:16], sz)
	binary.LittleEndian.PutUint64(hdr[16:24], sz)
	binary.LittleEndian.PutUint64(hdr[24:32], uint64(utf8.RuneCountInString(s)))
	b.buf = append(b.buf, hdr[:]...)
	b.buf = append(b.buf, s...)
	b.buf = append(b.buf, 0)
	b.align8()
	b.strings[s] = ptr
	return ptr
}

func (b *testOleanBuilder) addNameStr(pre uint64, s string) uint64 {
	strPtr := b.addString(s)
	b.align8()
	ptr := b.baseAddr + uint64(len(b.buf))
	var obj [24]byte
	obj[6] = 2
	obj[7] = 1
	binary.LittleEndian.PutUint64(obj[8:16], pre)
	binary.LittleEndian.PutUint64(obj[16:24], strPtr)
	b.buf = append(b.buf, obj[:]...)
	return ptr
}

func (b *testOleanBuilder) addNameNum(pre uint64, n uint64) uint64 {
	b.align8()
	ptr := b.baseAddr + uint64(len(b.buf))
	var obj [24]byte
	obj[6] = 2
	obj[7] = 2
	binary.LittleEndian.PutUint64(obj[8:16], pre)
	binary.LittleEndian.PutUint64(obj[16:24], (n<<1)|1)
	b.buf = append(b.buf, obj[:]...)
	return ptr
}

func (b *testOleanBuilder) addName(segs []string) uint64 {
	if len(segs) == 0 {
		return 1
	}
	key := strings.Join(segs, "\x00")
	if ptr, ok := b.names[key]; ok {
		return ptr
	}
	ptr := b.addNameStr(b.addName(segs[:len(segs)-1]), segs[len(segs)-1])
	b.names[key] = ptr
	return ptr
}

func (b *testOleanBuilder) addImport(namePtr uint64) uint64 {
	b.align8()
	ptr := b.baseAddr + uint64(len(b.buf))
	var obj [16]byte
	obj[6] = 1
	obj[7] = 0
	binary.LittleEndian.PutUint64(obj[8:16], namePtr)
	b.buf = append(b.buf, obj[:]...)
	return ptr
}

func (b *testOleanBuilder) finishWithImports(impPtrs []uint64, padMiddle int) []byte {
	b.align8()
	arrPtr := b.baseAddr + uint64(len(b.buf))
	var arrHdr [24]byte
	arrHdr[7] = oleanTagArray
	binary.LittleEndian.PutUint64(arrHdr[8:16], uint64(len(impPtrs)))
	binary.LittleEndian.PutUint64(arrHdr[16:24], uint64(len(impPtrs)))
	b.buf = append(b.buf, arrHdr[:]...)
	for _, p := range impPtrs {
		var u [8]byte
		binary.LittleEndian.PutUint64(u[:], p)
		b.buf = append(b.buf, u[:]...)
	}
	if padMiddle > 0 {
		b.buf = append(b.buf, make([]byte, padMiddle)...)
	}
	b.align8()
	rootPtr := b.baseAddr + uint64(len(b.buf))
	var mod [16]byte
	mod[6] = 1
	mod[7] = 0
	binary.LittleEndian.PutUint64(mod[8:16], arrPtr)
	b.buf = append(b.buf, mod[:]...)
	binary.LittleEndian.PutUint64(b.buf[88:96], rootPtr)
	return b.buf
}

type countingReaderAt struct {
	ra    io.ReaderAt
	calls int
	errAt map[int64]error
}

func (c *countingReaderAt) ReadAt(p []byte, off int64) (int, error) {
	c.calls++
	if err, ok := c.errAt[off]; ok {
		return 0, err
	}
	return c.ra.ReadAt(p, off)
}

func TestReadOleanImportsSyntheticFeaturesAndFormatting(t *testing.T) {
	b := newTestOleanBuilder(0x10000000)
	nShared := b.addName([]string{"Mathlib", "Algebra"})
	n1 := b.addNameStr(nShared, "Basic")
	n2 := b.addNameStr(nShared, "Defs")
	nNum := b.addNameNum(nShared, 42)
	nRootNum := b.addNameNum(1, 7)
	nGuillemet := b.addName([]string{"Foo.Bar", "Baz Qux", "Uni\u00a0Space"})
	nEmptySeg := b.addNameStr(1, "")
	nEmptyPre := b.addNameStr(nEmptySeg, "Tail")

	data := b.finishWithImports([]uint64{
		b.addImport(n1),
		b.addImport(n2),
		b.addImport(n1),         // duplicate ptr should deduplicate
		b.addImport(1),          // Name.anonymous should be skipped
		b.addImport(nNum),       // Name.num with prefix
		b.addImport(nRootNum),   // Name.num at root
		b.addImport(nGuillemet), // dot, ASCII space, Unicode NBSP
		b.addImport(nEmptySeg),  // single empty segment
		b.addImport(nEmptyPre),  // empty prefix + non-empty child
	}, 0)

	p := filepath.Join(t.TempDir(), "Features.olean")
	if err := os.WriteFile(p, data, 0o644); err != nil {
		t.Fatal(err)
	}
	imps, isV2, postSt, err := readOleanImportsWithStat(p)
	if err != nil || !isV2 || postSt == nil {
		t.Fatalf("readOleanImportsWithStat = (%v, %v, %v, %v)", imps, isV2, postSt, err)
	}
	want := []string{
		"Mathlib.Algebra.Basic",
		"Mathlib.Algebra.Defs",
		"Mathlib.Algebra.42",
		"7",
		"«Foo.Bar».«Baz Qux».«Uni\u00a0Space»",
		"",
		".Tail",
	}
	if !slices.Equal(imps, want) {
		t.Fatalf("got imports %q, want %q", imps, want)
	}
}

func TestReadOleanImportsNameDepthLimitAndCycles(t *testing.T) {
	makeChain := func(b *testOleanBuilder, pre uint64, count int, pfx string) uint64 {
		cur := pre
		for i := 0; i < count; i++ {
			cur = b.addNameStr(cur, fmt.Sprintf("%s%d", pfx, i))
		}
		return cur
	}

	t.Run("depth_64_accepted", func(t *testing.T) {
		b := newTestOleanBuilder(0x10000000)
		n64 := makeChain(b, 1, oleanMaxNameDepth, "S")
		data := b.finishWithImports([]uint64{b.addImport(n64)}, 0)
		p := filepath.Join(t.TempDir(), "D64.olean")
		if err := os.WriteFile(p, data, 0o644); err != nil {
			t.Fatal(err)
		}
		imps, ok, err := readOleanImports(p)
		if err != nil || !ok || len(imps) != 1 {
			t.Fatalf("depth 64 failed: (%v, %v, %v)", imps, ok, err)
		}
		if got := strings.Count(imps[0], ".") + 1; got != oleanMaxNameDepth {
			t.Fatalf("got %d segments, want %d", got, oleanMaxNameDepth)
		}
	})

	t.Run("depth_65_rejected", func(t *testing.T) {
		b := newTestOleanBuilder(0x10000000)
		n65 := makeChain(b, 1, oleanMaxNameDepth+1, "S")
		data := b.finishWithImports([]uint64{b.addImport(n65)}, 0)
		p := filepath.Join(t.TempDir(), "D65.olean")
		if err := os.WriteFile(p, data, 0o644); err != nil {
			t.Fatal(err)
		}
		if _, ok, err := readOleanImports(p); err == nil || ok || !strings.Contains(err.Error(), "name depth exceeds limit") {
			t.Fatalf("depth 65 got (ok=%v, err=%v), want depth limit error", ok, err)
		}
	})

	t.Run("memoized_depth_64_prefix_rejects_depth_65_child", func(t *testing.T) {
		b := newTestOleanBuilder(0x10000000)
		n64 := makeChain(b, 1, oleanMaxNameDepth, "P")
		n65 := b.addNameStr(n64, "Overflow")
		data := b.finishWithImports([]uint64{b.addImport(n64), b.addImport(n65)}, 0)
		p := filepath.Join(t.TempDir(), "MemoD65.olean")
		if err := os.WriteFile(p, data, 0o644); err != nil {
			t.Fatal(err)
		}
		if _, ok, err := readOleanImports(p); err == nil || ok || !strings.Contains(err.Error(), "name depth exceeds limit") {
			t.Fatalf("memoized depth 65 got (ok=%v, err=%v), want depth limit error", ok, err)
		}
	})

	t.Run("shared_prefix_32_accepts_64_rejects_65", func(t *testing.T) {
		b := newTestOleanBuilder(0x10000000)
		p32 := makeChain(b, 1, 32, "Base")
		ok64 := makeChain(b, p32, 32, "Ok")
		dataOK := b.finishWithImports([]uint64{b.addImport(p32), b.addImport(ok64)}, 0)
		pOK := filepath.Join(t.TempDir(), "Shared64.olean")
		if err := os.WriteFile(pOK, dataOK, 0o644); err != nil {
			t.Fatal(err)
		}
		if imps, ok, err := readOleanImports(pOK); err != nil || !ok || len(imps) != 2 {
			t.Fatalf("shared depth 64 got (%v, %v, %v)", imps, ok, err)
		}

		b2 := newTestOleanBuilder(0x10000000)
		p32b := makeChain(b2, 1, 32, "Base")
		bad65 := makeChain(b2, p32b, 33, "Bad")
		dataBad := b2.finishWithImports([]uint64{b2.addImport(p32b), b2.addImport(bad65)}, 0)
		pBad := filepath.Join(t.TempDir(), "Shared65.olean")
		if err := os.WriteFile(pBad, dataBad, 0o644); err != nil {
			t.Fatal(err)
		}
		if _, ok, err := readOleanImports(pBad); err == nil || ok || !strings.Contains(err.Error(), "name depth exceeds limit") {
			t.Fatalf("shared depth 65 got (ok=%v, err=%v), want depth limit error", ok, err)
		}
	})

	t.Run("self_and_two_node_cycles_rejected", func(t *testing.T) {
		for _, twoNode := range []bool{false, true} {
			b := newTestOleanBuilder(0x10000000)
			strPtr := b.addString("Loop")
			b.align8()
			off1 := len(b.buf)
			ptr1 := b.baseAddr + uint64(off1)
			var obj1 [24]byte
			obj1[6] = 2
			obj1[7] = 1
			binary.LittleEndian.PutUint64(obj1[8:16], ptr1)
			binary.LittleEndian.PutUint64(obj1[16:24], strPtr)
			b.buf = append(b.buf, obj1[:]...)
			if twoNode {
				ptr2 := b.baseAddr + uint64(len(b.buf))
				var obj2 [24]byte
				obj2[6] = 2
				obj2[7] = 1
				binary.LittleEndian.PutUint64(obj2[8:16], ptr1)
				binary.LittleEndian.PutUint64(obj2[16:24], strPtr)
				b.buf = append(b.buf, obj2[:]...)
				binary.LittleEndian.PutUint64(b.buf[off1+8:off1+16], ptr2)
			}
			data := b.finishWithImports([]uint64{b.addImport(ptr1)}, 0)
			p := filepath.Join(t.TempDir(), fmt.Sprintf("Cycle_%v.olean", twoNode))
			if err := os.WriteFile(p, data, 0o644); err != nil {
				t.Fatal(err)
			}
			if _, ok, err := readOleanImports(p); err == nil || ok || !strings.Contains(err.Error(), "name depth exceeds limit") {
				t.Fatalf("cycle(twoNode=%v) got (ok=%v, err=%v), want depth limit error", twoNode, ok, err)
			}
		}
	})
}

func TestOleanRegionReaderBoundarySpanningEvictionAndBoundedReads(t *testing.T) {
	t.Run("boundary_spanning_objects_and_lru_eviction", func(t *testing.T) {
		b := newTestOleanBuilder(0x20000000)
		// String crossing page 0 -> page 1 (oleanPageSize).
		b.padTo(oleanPageSize - 40)
		longSeg := strings.Repeat("Boundary", 12) // 96 bytes, crosses oleanPageSize
		strPtr := b.addString(longSeg)

		// Name.str crossing page 1 -> page 2 (2*oleanPageSize): header before boundary, pre/strPtr across boundary.
		prePtr := b.addName([]string{"Pkg", "Cross"})
		b.padTo(2*oleanPageSize - 12)
		crossNamePtr := b.baseAddr + uint64(len(b.buf))
		var nameObj [24]byte
		nameObj[6] = 2
		nameObj[7] = 1
		binary.LittleEndian.PutUint64(nameObj[8:16], prePtr)
		binary.LittleEndian.PutUint64(nameObj[16:24], strPtr)
		b.buf = append(b.buf, nameObj[:]...)

		// Spread additional imports across 6 distinct pages to force LRU evictions (> oleanMaxPages).
		impPtrs := []uint64{b.addImport(crossNamePtr)}
		want := []string{"Pkg.Cross." + longSeg}
		for pg := 3; pg <= 6; pg++ {
			b.padTo(pg*oleanPageSize + 64)
			mod := fmt.Sprintf("ModPage%d", pg)
			impPtrs = append(impPtrs, b.addImport(b.addNameStr(prePtr, mod)))
			want = append(want, "Pkg.Cross."+mod)
		}
		// Place Import array straddling page 6 -> page 7.
		b.padTo(7*oleanPageSize - 32)
		arrPtr := b.baseAddr + uint64(len(b.buf))
		var arrHdr [24]byte
		arrHdr[7] = oleanTagArray
		binary.LittleEndian.PutUint64(arrHdr[8:16], uint64(len(impPtrs)))
		binary.LittleEndian.PutUint64(arrHdr[16:24], uint64(len(impPtrs)))
		b.buf = append(b.buf, arrHdr[:]...)
		for _, p := range impPtrs {
			var u [8]byte
			binary.LittleEndian.PutUint64(u[:], p)
			b.buf = append(b.buf, u[:]...)
		}
		rootPtr := b.baseAddr + uint64(len(b.buf))
		var mod [16]byte
		mod[6] = 1
		mod[7] = 0
		binary.LittleEndian.PutUint64(mod[8:16], arrPtr)
		b.buf = append(b.buf, mod[:]...)
		binary.LittleEndian.PutUint64(b.buf[88:96], rootPtr)

		p := filepath.Join(t.TempDir(), "Boundary.olean")
		if err := os.WriteFile(p, b.buf, 0o644); err != nil {
			t.Fatal(err)
		}
		got, isV2, err := readOleanImports(p)
		if err != nil || !isV2 {
			t.Fatalf("readOleanImports(Boundary) = (%v, %v, %v)", got, isV2, err)
		}
		if !slices.Equal(got, want) {
			t.Fatalf("got %q, want %q", got, want)
		}
	})

	t.Run("padded_multi_mib_uses_two_reads", func(t *testing.T) {
		b := newTestOleanBuilder(0x10000000)
		var impPtrs []uint64
		for i := 0; i < 80; i++ {
			impPtrs = append(impPtrs, b.addImport(b.addName([]string{"Mathlib", "Algebra", fmt.Sprintf("M%d", i)})))
		}
		data := b.finishWithImports(impPtrs, 4*1024*1024)
		baseAddr := binary.LittleEndian.Uint64(data[80:88])
		rootPtr := binary.LittleEndian.Uint64(data[88:96])

		cnt := &countingReaderAt{ra: bytes.NewReader(data)}
		r := oleanRegionReader{
			ra:       cnt,
			baseAddr: baseAddr,
			fileSize: uint64(len(data)),
		}
		got, err := r.decodeModuleImports(rootPtr)
		if err != nil || len(got) != 80 {
			t.Fatalf("decodeModuleImports = (len=%d, err=%v)", len(got), err)
		}
		if cnt.calls != 2 {
			t.Fatalf("expected 2 page ReadAt calls for 4 MiB padded olean, got %d", cnt.calls)
		}
	})
}

func TestOleanRegionReaderShrunkAndErrorHandling(t *testing.T) {
	t.Run("shrunk_file_returns_unexpected_eof", func(t *testing.T) {
		b := newTestOleanBuilder(0x10000000)
		data := b.finishWithImports([]uint64{b.addImport(b.addName([]string{"A", "B"}))}, 0)
		baseAddr := binary.LittleEndian.Uint64(data[80:88])
		rootPtr := binary.LittleEndian.Uint64(data[88:96])

		// Simulate file shrinking after f.Stat() reported full size.
		r := oleanRegionReader{
			ra:       bytes.NewReader(data[:oleanV2HeaderSize+8]),
			baseAddr: baseAddr,
			fileSize: uint64(len(data)),
		}
		if _, err := r.decodeModuleImports(rootPtr); !errors.Is(err, io.ErrUnexpectedEOF) {
			t.Fatalf("shrunk file got err=%v, want io.ErrUnexpectedEOF", err)
		}
	})

	t.Run("io_error_propagates", func(t *testing.T) {
		b := newTestOleanBuilder(0x10000000)
		data := b.finishWithImports([]uint64{b.addImport(b.addName([]string{"A"}))}, 0)
		baseAddr := binary.LittleEndian.Uint64(data[80:88])
		rootPtr := binary.LittleEndian.Uint64(data[88:96])
		sentinel := errors.New("simulated EIO")
		cnt := &countingReaderAt{
			ra:    bytes.NewReader(data),
			errAt: map[int64]error{0: sentinel},
		}
		r := oleanRegionReader{
			ra:       cnt,
			baseAddr: baseAddr,
			fileSize: uint64(len(data)),
		}
		if _, err := r.decodeModuleImports(rootPtr); !errors.Is(err, sentinel) {
			t.Fatalf("io error got err=%v, want %v", err, sentinel)
		}
	})

	t.Run("short_and_large_non_olean_files", func(t *testing.T) {
		dir := t.TempDir()
		for name, content := range map[string][]byte{
			"empty":     nil,
			"four":      []byte("olea"),
			"large_non": append([]byte("not-olean"), make([]byte, oleanPageSize+1024)...),
		} {
			p := filepath.Join(dir, name)
			if err := os.WriteFile(p, content, 0o644); err != nil {
				t.Fatal(err)
			}
			imps, ok, st, err := readOleanImportsWithStat(p)
			if err != nil || ok || len(imps) != 0 || st == nil {
				t.Fatalf("%s: got (%v, %v, %v, %v), want (nil, false, non-nil, nil)", name, imps, ok, st, err)
			}
		}
	})
}

func TestCorruptOleanWithSiblingLeanFallsBackToFullTree(t *testing.T) {
	tcID := mockTestToolchain(t)
	ctx := context.Background()
	proj := t.TempDir()
	mustWriteFile(t, filepath.Join(proj, "lean-toolchain"), tcID+"\n")
	tc, err := toolchain.Resolve(ctx, proj, toolchain.ResolveOptions{})
	if err != nil {
		t.Fatalf("toolchain.Resolve: %v", err)
	}

	pkgRoot := filepath.Join(t.TempDir(), "dep")
	pkgLib := filepath.Join(pkgRoot, ".lake", "build", "lib", "lean")
	mustWriteFile(t, filepath.Join(pkgRoot, "Foo.lean"), "def foo : Nat := 1\n")
	mustWriteFile(t, filepath.Join(pkgLib, "Foo.olean"), "olean\x02short")
	hiddenOlean := filepath.Join(pkgLib, "Hidden.olean")
	mustWriteFile(t, hiddenOlean, "hidden-v1")
	pkgDirs := []ReadOnlySearchDir{ReadOnlySearchDir(pkgLib)}

	d1, err := ComputeModuleExternalEnvDigestWithCache(tc, pkgDirs, []string{"Foo"}, nil, nil, nil, true)
	if err != nil {
		t.Fatalf("digest 1: %v", err)
	}
	mustWriteFile(t, hiddenOlean, "hidden-v2-changed")
	d2, err := ComputeModuleExternalEnvDigestWithCache(tc, pkgDirs, []string{"Foo"}, nil, nil, nil, true)
	if err != nil {
		t.Fatalf("digest 2: %v", err)
	}
	if d1 == d2 {
		t.Fatal("expected corrupt Foo.olean with sibling Foo.lean to enable full-tree fallback and reflect Hidden.olean mutation")
	}
}
