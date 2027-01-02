package workspace

import (
	"context"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

const testDepManifest = `{"version":"1.3.0","packagesDir":".lake/packages","packages":[{"name":"dep","type":"git","rev":"abc123"}]}`

var benchExternalDigestSink Hash256

func writeSyntheticOlean(tb testing.TB, path string, imports []string) {
	tb.Helper()
	b := newTestOleanBuilder(0x10000000)
	impPtrs := make([]uint64, 0, len(imports))
	for _, imp := range imports {
		impPtrs = append(impPtrs, b.addImport(b.addName(strings.Split(imp, "."))))
	}
	data := b.finishWithImports(impPtrs, 0)
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		tb.Fatalf("mkdir %s: %v", path, err)
	}
	if err := os.WriteFile(path, data, 0o644); err != nil {
		tb.Fatalf("write %s: %v", path, err)
	}
}

func writeTBFile(tb testing.TB, path, content string) {
	tb.Helper()
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		tb.Fatalf("mkdir %s: %v", path, err)
	}
	if err := os.WriteFile(path, []byte(content), 0o644); err != nil {
		tb.Fatalf("write %s: %v", path, err)
	}
}

func setupMockToolchainForTB(tb testing.TB) string {
	tb.Helper()
	fakeElan := tb.TempDir()
	const mockID = "leanprover/lean4:v4.99.0-mock"
	sys := filepath.Join(fakeElan, "toolchains", toolchain.SanitizeToolchainID(mockID))
	for _, bin := range []string{"lean", "leanc", "lake"} {
		p := filepath.Join(sys, "bin", bin)
		writeTBFile(tb, p, "#!/bin/sh\nexit 0\n")
		if err := os.Chmod(p, 0o755); err != nil {
			tb.Fatalf("chmod %s: %v", p, err)
		}
	}
	writeTBFile(tb, filepath.Join(sys, "lib", "lean", "Init.olean"), "mock-init")
	tb.Setenv("ELAN_HOME", fakeElan)
	return mockID
}

func TestExternalDigestMemoReusesAcrossDistinctLocalDeps(t *testing.T) {
	tcID := mockTestToolchain(t)
	ctx := context.Background()
	cacheRoot := t.TempDir()
	proj := t.TempDir()

	writeTBFile(t, filepath.Join(proj, "lean-toolchain"), tcID+"\n")
	writeTBFile(t, filepath.Join(proj, "lakefile.toml"), "name = \"app\"\n[[lean_lib]]\nname = \"App\"\n")
	writeTBFile(t, filepath.Join(proj, "lake-manifest.json"), testDepManifest)

	pkgLib := filepath.Join(proj, ".lake", "packages", "dep", ".lake", "build", "lib", "lean")
	writeSyntheticOlean(t, filepath.Join(pkgLib, "Foo", "Sub.olean"), nil)
	writeSyntheticOlean(t, filepath.Join(pkgLib, "Foo.olean"), []string{"Foo.Sub"})

	writeTBFile(t, filepath.Join(proj, "App", "M0.lean"), "import Foo\ndef m0 : Nat := 0\n")
	for i := 1; i < 5; i++ {
		writeTBFile(
			t,
			filepath.Join(proj, "App", fmt.Sprintf("M%d.lean", i)),
			fmt.Sprintf("import App.M%d\ndef m%d : Nat := %d\n", i-1, i, i),
		)
	}

	soloPlan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
		WorktreeDir: proj,
		Targets:     []string{"App/M0.lean"},
	})
	if err != nil {
		t.Fatalf("solo PlanCheck: %v", err)
	}
	wantExt := planModuleByName(t, soloPlan, "App.M0").ExternalEnvDigest

	compBefore := extDigestComputeCounter.Load()
	fullPlan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{WorktreeDir: proj, All: true})
	if err != nil {
		t.Fatalf("full PlanCheck: %v", err)
	}
	if got := extDigestComputeCounter.Load() - compBefore; got != 1 {
		t.Fatalf("computed shared external closure %d times across 5-module local chain, want 1", got)
	}
	for i := 0; i < 5; i++ {
		mod := fmt.Sprintf("App.M%d", i)
		if got := planModuleByName(t, fullPlan, mod).ExternalEnvDigest; got != wantExt {
			t.Fatalf("%s external digest %s != solo %s", mod, got.Hex(), wantExt.Hex())
		}
	}
}

func setupShadowPlanWorkspace(t *testing.T, tcID string, files map[string]string) (string, string) {
	t.Helper()
	ws := t.TempDir()
	writeTBFile(t, filepath.Join(ws, "lean-toolchain"), tcID+"\n")
	writeTBFile(t, filepath.Join(ws, "lakefile.toml"),
		"name = \"app\"\n[[lean_lib]]\nname = \"App\"\n[[lean_lib]]\nname = \"Shadow\"\n")
	writeTBFile(t, filepath.Join(ws, "lake-manifest.json"), testDepManifest)
	depLib := filepath.Join(ws, ".lake", "packages", "dep", ".lake", "build", "lib", "lean")
	shadowPath := filepath.Join(depLib, "Shadow.olean")
	writeSyntheticOlean(t, shadowPath, nil)
	writeSyntheticOlean(t, filepath.Join(depLib, "Foo.olean"), []string{"Shadow"})
	for rel, content := range files {
		writeTBFile(t, filepath.Join(ws, rel), content)
	}
	return ws, shadowPath
}

func assertShadowPlanInvariants(
	t *testing.T,
	ctx context.Context,
	cacheRoot, ws, shadowPath string,
	plan *CheckPlan,
	soloMods map[string]string,
	unchanged, changed map[string]Hash256,
) {
	t.Helper()
	for file, mod := range soloMods {
		want := planModuleByName(t, plan, mod).ExternalEnvDigest
		solo, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{WorktreeDir: ws, Targets: []string{file}})
		if err != nil {
			t.Fatalf("solo PlanCheck(%s): %v", file, err)
		}
		if got := planModuleByName(t, solo, mod).ExternalEnvDigest; got != want {
			t.Fatalf("solo %s digest %s != All digest %s", mod, got.Hex(), want.Hex())
		}
	}
	writeSyntheticOlean(t, shadowPath, []string{"Init"})
	planAfter, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{WorktreeDir: ws, All: true})
	if err != nil {
		t.Fatalf("PlanCheck after Shadow edit: %v", err)
	}
	for mod, prev := range unchanged {
		if got := planModuleByName(t, planAfter, mod).ExternalEnvDigest; got != prev {
			t.Fatalf("external Shadow.olean mutation must not invalidate locally-shadowed %s", mod)
		}
	}
	for mod, prev := range changed {
		if got := planModuleByName(t, planAfter, mod).ExternalEnvDigest; got == prev {
			t.Fatalf("expected external Shadow.olean mutation to invalidate %s", mod)
		}
	}
}

func TestExternalDigestMemoShadowingBothOrders(t *testing.T) {
	tcID := mockTestToolchain(t)
	ctx := context.Background()
	proj := t.TempDir()
	writeTBFile(t, filepath.Join(proj, "lean-toolchain"), tcID+"\n")
	tc, err := toolchain.Resolve(ctx, proj, toolchain.ResolveOptions{})
	if err != nil {
		t.Fatalf("toolchain.Resolve: %v", err)
	}

	pkgLib := filepath.Join(t.TempDir(), "dep", ".lake", "build", "lib", "lean")
	writeSyntheticOlean(t, filepath.Join(pkgLib, "Shadow.olean"), nil)
	writeSyntheticOlean(t, filepath.Join(pkgLib, "Mid.olean"), []string{"Shadow"})
	writeSyntheticOlean(t, filepath.Join(pkgLib, "Foo.olean"), []string{"Mid", "MissingMod", "Init"})
	writeSyntheticOlean(t, filepath.Join(pkgLib, "Leaf.olean"), nil)
	pkgDirs := []ReadOnlySearchDir{ReadOnlySearchDir(pkgLib)}

	groundTruth := func(seeds []string, local map[string]bool) Hash256 {
		t.Helper()
		d, err := ComputeModuleExternalEnvDigestWithCache(tc, pkgDirs, seeds, local, nil, nil, true)
		if err != nil {
			t.Fatalf("groundTruth(%v, %v): %v", seeds, local, err)
		}
		return d
	}

	wantFull := groundTruth([]string{"Foo"}, nil)
	wantShadow := groundTruth([]string{"Foo"}, map[string]bool{"Shadow": true})
	wantMid := groundTruth([]string{"Foo"}, map[string]bool{"Mid": true})
	wantMissing := groundTruth([]string{"Foo"}, map[string]bool{"MissingMod": true})
	wantInit := groundTruth([]string{"Foo"}, map[string]bool{"Init": true})
	wantLeaf := groundTruth([]string{"Leaf"}, nil)

	if wantFull == wantShadow || wantFull == wantMid || wantShadow == wantMid || wantFull == wantMissing || wantFull == wantInit {
		t.Fatalf("test setup: expected distinct digests for shadowed closures")
	}

	expectCompute := func(c *externalImportCache, seeds []string, local map[string]bool, want Hash256, wantDelta uint64, label string) {
		t.Helper()
		before := extDigestComputeCounter.Load()
		got, err := c.computeDigest(tc, seeds, local)
		if err != nil || got != want {
			t.Fatalf("%s = (%s, %v), want %s", label, got.Hex(), err, want.Hex())
		}
		if delta := extDigestComputeCounter.Load() - before; delta != wantDelta {
			t.Fatalf("%s computes = %d, want %d", label, delta, wantDelta)
		}
	}

	t.Run("direct_unshadowed_before_shadowed", func(t *testing.T) {
		c := newExternalImportCache(tc, pkgDirs, nil, nil, false)
		expectCompute(c, []string{"Foo"}, nil, wantFull, 1, "unshadowed")
		expectCompute(c, []string{"Foo"}, map[string]bool{"App.Unrelated": true, "Shadow": false}, wantFull, 0, "reuse")
		expectCompute(c, []string{"Foo"}, map[string]bool{"Shadow": true}, wantShadow, 1, "shadow_pkg_leaf")
		expectCompute(c, []string{"Foo"}, map[string]bool{"Mid": true}, wantMid, 1, "shadow_pkg_mid")
		expectCompute(c, []string{"Foo"}, map[string]bool{"MissingMod": true}, wantMissing, 1, "shadow_missing")
		expectCompute(c, []string{"Foo"}, map[string]bool{"Init": true}, wantInit, 1, "shadow_sysroot")
		expectCompute(c, []string{"Foo", "Shadow"}, map[string]bool{"Shadow": true}, wantShadow, 1, "shadow_direct_seed")
		expectCompute(c, []string{"Foo"}, map[string]bool{"App.Other": true}, wantFull, 0, "post_shadow_reuse")
	})

	t.Run("direct_shadowed_before_unshadowed", func(t *testing.T) {
		for _, sub := range []struct {
			name   string
			shadow string
			want   Hash256
		}{
			{"pkg_leaf", "Shadow", wantShadow},
			{"pkg_mid", "Mid", wantMid},
			{"missing_mod", "MissingMod", wantMissing},
			{"sysroot_init", "Init", wantInit},
		} {
			t.Run(sub.name, func(t *testing.T) {
				c := newExternalImportCache(tc, pkgDirs, nil, nil, false)
				expectCompute(c, []string{"Foo"}, map[string]bool{sub.shadow: true}, sub.want, 1, "first_shadowed")
				expectCompute(c, []string{"Foo"}, map[string]bool{sub.shadow: true, "App.Extra": true}, sub.want, 1, "second_shadowed")
				expectCompute(c, []string{"Foo"}, nil, wantFull, 1, "subsequent_unshadowed")
				expectCompute(c, []string{"Foo"}, map[string]bool{"App.Unrelated": true}, wantFull, 0, "reuse_after_unshadowed")
				expectCompute(c, []string{"Foo"}, map[string]bool{sub.shadow: true}, sub.want, 1, "shadowed_after_unshadowed")
			})
		}
	})

	t.Run("direct_seed_pruned_never_stored_or_reused", func(t *testing.T) {
		c := newExternalImportCache(tc, pkgDirs, nil, nil, false)
		expectCompute(c, []string{"Leaf", "Shadow"}, map[string]bool{"Shadow": true}, wantLeaf, 1, "pruned_seed_first")
		expectCompute(c, []string{"Leaf"}, nil, wantLeaf, 1, "unpruned_leaf")
		expectCompute(c, []string{"Leaf", "Shadow"}, map[string]bool{"Shadow": true}, wantLeaf, 1, "pruned_seed_second")
	})

	t.Run("local_mods_larger_than_resolved_mods", func(t *testing.T) {
		c := newExternalImportCache(tc, pkgDirs, nil, nil, false)
		expectCompute(c, []string{"Leaf"}, nil, wantLeaf, 1, "populate_leaf")

		manyNonColliding := make(map[string]bool, 32)
		for i := 0; i < 30; i++ {
			manyNonColliding[fmt.Sprintf("App.Mod%d", i)] = true
		}
		manyNonColliding["Leaf"] = false
		expectCompute(c, []string{"Leaf"}, manyNonColliding, wantLeaf, 0, "many_non_colliding")

		manyColliding := make(map[string]bool, 32)
		for i := 0; i < 30; i++ {
			manyColliding[fmt.Sprintf("App.Mod%d", i)] = true
		}
		manyColliding["Shadow"] = true
		expectCompute(c, []string{"Foo"}, nil, wantFull, 1, "populate_foo")
		expectCompute(c, []string{"Foo"}, manyColliding, wantShadow, 1, "many_colliding")
	})

	t.Run("plancheck_unshadowed_before_shadowed", func(t *testing.T) {
		cacheRoot := t.TempDir()
		ws, shadowPath := setupShadowPlanWorkspace(t, tcID, map[string]string{
			"Shadow.lean":    "def s : Nat := 1\n",
			"App/Alpha.lean": "import Foo\ndef a : Nat := 1\n",
			"App/Beta.lean":  "import Foo\nimport Shadow\ndef b : Nat := 2\n",
			"App/Gamma.lean": "import App.Alpha\ndef g : Nat := 3\n",
		})
		planAll, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{WorktreeDir: ws, All: true})
		if err != nil {
			t.Fatalf("PlanCheck(All): %v", err)
		}
		alphaExt := planModuleByName(t, planAll, "App.Alpha").ExternalEnvDigest
		betaExt := planModuleByName(t, planAll, "App.Beta").ExternalEnvDigest
		gammaExt := planModuleByName(t, planAll, "App.Gamma").ExternalEnvDigest
		if alphaExt != gammaExt || betaExt == alphaExt {
			t.Fatalf("unexpected digests: alpha=%s beta=%s gamma=%s", alphaExt.Hex(), betaExt.Hex(), gammaExt.Hex())
		}
		assertShadowPlanInvariants(t, ctx, cacheRoot, ws, shadowPath, planAll,
			map[string]string{"App/Alpha.lean": "App.Alpha", "App/Beta.lean": "App.Beta", "App/Gamma.lean": "App.Gamma"},
			map[string]Hash256{"App.Beta": betaExt},
			map[string]Hash256{"App.Alpha": alphaExt, "App.Gamma": gammaExt},
		)
	})

	t.Run("plancheck_shadowed_before_unshadowed", func(t *testing.T) {
		cacheRoot := t.TempDir()
		ws, shadowPath := setupShadowPlanWorkspace(t, tcID, map[string]string{
			"Shadow.lean":     "def s : Nat := 1\n",
			"App/Helper.lean": "def h : Nat := 1\n",
			"App/AAA.lean":    "import Foo\nimport Shadow\ndef a : Nat := 1\n",
			"App/ZZZ.lean":    "import App.Helper\nimport Foo\ndef z : Nat := 2\n",
			"App/ZZZ2.lean":   "import App.ZZZ\ndef z2 : Nat := 3\n",
		})
		planAll, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{WorktreeDir: ws, All: true})
		if err != nil {
			t.Fatalf("PlanCheck(All): %v", err)
		}
		if len(planAll.Levels) < 3 {
			t.Fatalf("expected at least 3 levels, got %d", len(planAll.Levels))
		}
		aaaIdx, zzzIdx := -1, -1
		for idx, pm := range planAll.Levels[1] {
			switch pm.Module {
			case "App.AAA":
				aaaIdx = idx
			case "App.ZZZ":
				zzzIdx = idx
			}
		}
		if aaaIdx < 0 || zzzIdx < 0 || aaaIdx >= zzzIdx {
			t.Fatalf("expected App.AAA before App.ZZZ in level 1, got indices %d and %d", aaaIdx, zzzIdx)
		}

		aaaExt := planModuleByName(t, planAll, "App.AAA").ExternalEnvDigest
		zzzExt := planModuleByName(t, planAll, "App.ZZZ").ExternalEnvDigest
		zzz2Ext := planModuleByName(t, planAll, "App.ZZZ2").ExternalEnvDigest
		if aaaExt == zzzExt || zzz2Ext != zzzExt {
			t.Fatalf("unexpected digests: aaa=%s zzz=%s zzz2=%s", aaaExt.Hex(), zzzExt.Hex(), zzz2Ext.Hex())
		}
		assertShadowPlanInvariants(t, ctx, cacheRoot, ws, shadowPath, planAll,
			map[string]string{"App/AAA.lean": "App.AAA", "App/ZZZ.lean": "App.ZZZ", "App/ZZZ2.lean": "App.ZZZ2"},
			map[string]Hash256{"App.AAA": aaaExt},
			map[string]Hash256{"App.ZZZ": zzzExt, "App.ZZZ2": zzz2Ext},
		)
	})
}

type externalBenchFixture struct {
	tc         Toolchain
	projDir    string
	cacheRoot  string
	pkgDirs    []ReadOnlySearchDir
	stampCache *mockExternalStampCache
	seeds      [][]string
	localMods  []map[string]bool
	numLocal   int
}

func setupExternalBenchFixture(tb testing.TB, differing bool) externalBenchFixture {
	tb.Helper()
	const (
		numExt    = 500
		numLayers = 10
		perLayer  = 20
		numLocal  = numLayers * perLayer
	)
	tcID := setupMockToolchainForTB(tb)
	proj := tb.TempDir()
	cacheRoot := tb.TempDir()

	writeTBFile(tb, filepath.Join(proj, "lean-toolchain"), tcID+"\n")
	writeTBFile(tb, filepath.Join(proj, "lakefile.toml"), "name = \"app\"\n[[lean_lib]]\nname = \"App\"\n")
	writeTBFile(tb, filepath.Join(proj, "lake-manifest.json"), testDepManifest)

	pkgLib := filepath.Join(proj, ".lake", "packages", "dep", ".lake", "build", "lib", "lean")
	for i := 0; i < numExt; i++ {
		var imps []string
		for step := 1; step <= 4; step++ {
			if prev := i - step; prev >= 0 {
				imps = append(imps, fmt.Sprintf("Ext.M%03d", prev))
			}
		}
		writeSyntheticOlean(tb, filepath.Join(pkgLib, "Ext", fmt.Sprintf("M%03d.olean", i)), imps)
	}

	modNames := make([]string, numLocal)
	for i := 0; i < numLocal; i++ {
		modNames[i] = fmt.Sprintf("App.L%03d", i)
	}
	localDeps := make([][]int, numLocal)
	for layer := 0; layer < numLayers; layer++ {
		for col := 0; col < perLayer; col++ {
			idx := layer*perLayer + col
			var b strings.Builder
			if differing {
				fmt.Fprintf(&b, "import Ext.M%03d\n", (numExt-numLocal)+idx)
			} else if layer == 0 {
				fmt.Fprintf(&b, "import Ext.M%03d\n", numExt-1)
			}
			if layer > 0 {
				p1 := (layer-1)*perLayer + col
				p2 := (layer-1)*perLayer + ((col + 1) % perLayer)
				localDeps[idx] = []int{p1, p2}
				fmt.Fprintf(&b, "import %s\nimport %s\n", modNames[p1], modNames[p2])
			}
			fmt.Fprintf(&b, "def v%d : Nat := %d\n", idx, idx)
			writeTBFile(tb, filepath.Join(proj, "App", fmt.Sprintf("L%03d.lean", idx)), b.String())
		}
	}

	tc, err := toolchain.Resolve(context.Background(), proj, toolchain.ResolveOptions{})
	if err != nil {
		tb.Fatalf("toolchain.Resolve: %v", err)
	}
	pkgDirs := []ReadOnlySearchDir{ReadOnlySearchDir(pkgLib)}
	stampCache := newMockExternalStampCache()

	transDeps := make([]map[string]bool, numLocal)
	seeds := make([][]string, numLocal)
	for i := 0; i < numLocal; i++ {
		td := make(map[string]bool)
		for _, p := range localDeps[i] {
			td[modNames[p]] = true
			for anc := range transDeps[p] {
				td[anc] = true
			}
		}
		transDeps[i] = td
		if differing {
			own := fmt.Sprintf("Ext.M%03d", (numExt-numLocal)+i)
			seen := map[string]bool{"Init": true, own: true}
			s := []string{"Init", own}
			for _, p := range localDeps[i] {
				for _, ps := range seeds[p] {
					if !seen[ps] {
						seen[ps] = true
						s = append(s, ps)
					}
				}
			}
			seeds[i] = s
		} else {
			seeds[i] = []string{"Init", fmt.Sprintf("Ext.M%03d", numExt-1)}
		}
	}

	warm := newExternalImportCache(tc, pkgDirs, stampCache, stampCache, false)
	if _, err := warm.computeDigest(tc, []string{"Init", fmt.Sprintf("Ext.M%03d", numExt-1)}, nil); err != nil {
		tb.Fatalf("warmup computeDigest: %v", err)
	}

	return externalBenchFixture{
		tc:         tc,
		projDir:    proj,
		cacheRoot:  cacheRoot,
		pkgDirs:    pkgDirs,
		stampCache: stampCache,
		seeds:      seeds,
		localMods:  transDeps,
		numLocal:   numLocal,
	}
}

func TestExternalDigestBenchFixtureMatchesUncached(t *testing.T) {
	for _, tc := range []struct {
		name      string
		differing bool
	}{
		{"shared_imports", false},
		{"differing_imports", true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			fx := setupExternalBenchFixture(t, tc.differing)
			extCache := newExternalImportCache(fx.tc, fx.pkgDirs, fx.stampCache, fx.stampCache, false)
			for i := 0; i < fx.numLocal; i++ {
				got, err := extCache.computeDigest(fx.tc, fx.seeds[i], fx.localMods[i])
				if err != nil {
					t.Fatalf("computeDigest(%d): %v", i, err)
				}
				want, err := ComputeModuleExternalEnvDigestWithCache(
					fx.tc, fx.pkgDirs, fx.seeds[i], fx.localMods[i], fx.stampCache, fx.stampCache, false,
				)
				if err != nil {
					t.Fatalf("uncached(%d): %v", i, err)
				}
				if got != want {
					t.Fatalf("module %d digest %s != uncached %s", i, got.Hex(), want.Hex())
				}
			}
		})
	}
}

func BenchmarkExternalImportCacheComputeDigest(b *testing.B) {
	for _, tc := range []struct {
		name      string
		differing bool
	}{
		{"shared_imports", false},
		{"differing_imports", true},
	} {
		b.Run(tc.name, func(b *testing.B) {
			fx := setupExternalBenchFixture(b, tc.differing)
			b.ReportAllocs()
			b.ResetTimer()
			var acc Hash256
			for i := 0; i < b.N; i++ {
				extCache := newExternalImportCache(fx.tc, fx.pkgDirs, fx.stampCache, fx.stampCache, false)
				for j := 0; j < fx.numLocal; j++ {
					d, err := extCache.computeDigest(fx.tc, fx.seeds[j], fx.localMods[j])
					if err != nil {
						b.Fatalf("computeDigest(%d): %v", j, err)
					}
					for k := range acc {
						acc[k] ^= d[k]
					}
				}
			}
			benchExternalDigestSink = acc
		})
	}
}

func BenchmarkPlanCheckExternalImports(b *testing.B) {
	for _, tc := range []struct {
		name      string
		differing bool
	}{
		{"shared_imports", false},
		{"differing_imports", true},
	} {
		b.Run(tc.name, func(b *testing.B) {
			fx := setupExternalBenchFixture(b, tc.differing)
			ctx := context.Background()
			in := CheckPlanInput{
				WorktreeDir:       fx.projDir,
				All:               true,
				DigestCache:       fx.stampCache,
				OleanImportsCache: fx.stampCache,
			}
			if _, err := PlanCheck(ctx, fx.cacheRoot, in); err != nil {
				b.Fatalf("warmup PlanCheck: %v", err)
			}
			b.ReportAllocs()
			b.ResetTimer()
			var acc Hash256
			for i := 0; i < b.N; i++ {
				plan, err := PlanCheck(ctx, fx.cacheRoot, in)
				if err != nil {
					b.Fatalf("PlanCheck: %v", err)
				}
				count := 0
				for _, lvl := range plan.Levels {
					for _, pm := range lvl {
						count++
						for k := range acc {
							acc[k] ^= pm.ExternalEnvDigest[k]
						}
					}
				}
				if count != fx.numLocal {
					b.Fatalf("planned %d modules, want %d", count, fx.numLocal)
				}
			}
			benchExternalDigestSink = acc
		})
	}
}

func setupMultiPkgExternalBench(tb testing.TB, numPkgs, targetPkg, numDirs, perDir int, allCompanions bool, numExtQuery int) (Toolchain, []ReadOnlySearchDir, *mockExternalStampCache, []string) {
	tb.Helper()
	tcID := setupMockToolchainForTB(tb)
	proj := tb.TempDir()
	writeTBFile(tb, filepath.Join(proj, "lean-toolchain"), tcID+"\n")

	pkgDirs := make([]ReadOnlySearchDir, numPkgs)
	for p := 0; p < numPkgs; p++ {
		pkgLib := filepath.Join(proj, ".lake", "packages", fmt.Sprintf("pkg%02d", p), ".lake", "build", "lib", "lean")
		if p != targetPkg {
			writeSyntheticOlean(tb, filepath.Join(pkgLib, fmt.Sprintf("Pkg%02d", p), "Init.olean"), nil)
		}
		pkgDirs[p] = ReadOnlySearchDir(pkgLib)
	}

	targetLib := string(pkgDirs[targetPkg])
	totalMods := numDirs * perDir
	if numExtQuery <= 0 || numExtQuery > totalMods {
		numExtQuery = totalMods
	}
	modNames := make([]string, totalMods)
	for d := 0; d < numDirs; d++ {
		for m := 0; m < perDir; m++ {
			idx := d*perDir + m
			modNames[idx] = fmt.Sprintf("TargetPkg.D%03d.M%02d", d, m)
		}
	}
	for idx := 0; idx < totalMods; idx++ {
		d, m := idx/perDir, idx%perDir
		var imps []string
		if idx < numExtQuery {
			for k := 1; k <= 4; k++ {
				if child := idx*3 + k; child < numExtQuery {
					imps = append(imps, modNames[child])
				}
			}
			if idx%10 == 0 {
				imps = append(imps, "Init")
			}
		}
		stem := filepath.Join(targetLib, "TargetPkg", fmt.Sprintf("D%03d", d), fmt.Sprintf("M%02d", m))
		writeSyntheticOlean(tb, stem+".olean", imps)
		if allCompanions {
			for _, sfx := range []string{".olean.server", ".olean.private", ".ir.sig", ".ir", ".ilean"} {
				writeTBFile(tb, stem+sfx, "stub")
			}
		}
	}

	tc, err := toolchain.Resolve(context.Background(), proj, toolchain.ResolveOptions{})
	if err != nil {
		tb.Fatalf("toolchain.Resolve: %v", err)
	}
	seeds := []string{"Init", modNames[0]}
	stampCache := newMockExternalStampCache()
	warm := newExternalImportCache(tc, pkgDirs, stampCache, stampCache, false)
	if _, err := warm.computeDigest(tc, seeds, nil); err != nil {
		tb.Fatalf("warmup computeDigest: %v", err)
	}
	return tc, pkgDirs, stampCache, seeds
}

func BenchmarkExternalImportMultiPkg(b *testing.B) {
	cases := []struct {
		name          string
		numPkgs       int
		targetPkg     int
		numDirs       int
		perDir        int
		allCompanions bool
		numQuery      int
	}{
		{"mathlib_module_8pkgs", 8, 7, 200, 5, true, 1000},
		{"mathlib_legacy_8pkgs", 8, 7, 200, 5, false, 1000},
		{"single_pkg_module_100dirs", 1, 0, 100, 5, true, 500},
		{"small_closure_10of500", 1, 0, 1, 500, true, 10},
	}
	for _, tc := range cases {
		b.Run(tc.name, func(b *testing.B) {
			toolchain, pkgDirs, stampCache, seeds := setupMultiPkgExternalBench(
				b, tc.numPkgs, tc.targetPkg, tc.numDirs, tc.perDir, tc.allCompanions, tc.numQuery,
			)
			b.ReportAllocs()
			b.ResetTimer()
			var acc Hash256
			for i := 0; i < b.N; i++ {
				extCache := newExternalImportCache(toolchain, pkgDirs, stampCache, stampCache, false)
				d, err := extCache.computeDigest(toolchain, seeds, nil)
				if err != nil {
					b.Fatalf("computeDigest: %v", err)
				}
				for k := range acc {
					acc[k] ^= d[k]
				}
			}
			benchExternalDigestSink = acc
		})
	}
}

func TestExternalLocateRootIndexEdgeCases(t *testing.T) {
	tcID := setupMockToolchainForTB(t)
	proj := t.TempDir()
	writeTBFile(t, filepath.Join(proj, "lean-toolchain"), tcID+"\n")
	tc, err := toolchain.Resolve(context.Background(), proj, toolchain.ResolveOptions{})
	if err != nil {
		t.Fatalf("toolchain.Resolve: %v", err)
	}

	t.Run("multi_pkg_matches_nocache", func(t *testing.T) {
		toolchain, pkgDirs, stampCache, seeds := setupMultiPkgExternalBench(t, 8, 7, 20, 5, true, 100)
		got, err := newExternalImportCache(toolchain, pkgDirs, stampCache, stampCache, false).computeDigest(toolchain, seeds, nil)
		if err != nil {
			t.Fatalf("cached computeDigest: %v", err)
		}
		want, err := newExternalImportCache(toolchain, pkgDirs, nil, nil, true).computeDigest(toolchain, seeds, nil)
		if err != nil {
			t.Fatalf("noCache computeDigest: %v", err)
		}
		if got != want {
			t.Fatalf("digest mismatch: got %s want %s", got.Hex(), want.Hex())
		}
	})

	t.Run("symlink_namespace_dir_found", func(t *testing.T) {
		pkg0 := filepath.Join(t.TempDir(), "pkg0")
		pkg1 := filepath.Join(t.TempDir(), "pkg1")
		realNs := filepath.Join(t.TempDir(), "real-ns")
		writeSyntheticOlean(t, filepath.Join(pkg0, "Other", "A.olean"), nil)
		writeSyntheticOlean(t, filepath.Join(realNs, "Leaf.olean"), nil)
		if err := os.MkdirAll(pkg1, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.Symlink(realNs, filepath.Join(pkg1, "SymPkg")); err != nil {
			t.Skipf("symlink unavailable: %v", err)
		}
		pkgDirs := []ReadOnlySearchDir{ReadOnlySearchDir(pkg0), ReadOnlySearchDir(pkg1)}
		got, err := newExternalImportCache(tc, pkgDirs, nil, nil, false).computeDigest(tc, []string{"SymPkg.Leaf"}, nil)
		if err != nil {
			t.Fatalf("cached computeDigest: %v", err)
		}
		want, err := newExternalImportCache(tc, pkgDirs, nil, nil, true).computeDigest(tc, []string{"SymPkg.Leaf"}, nil)
		if err != nil {
			t.Fatalf("noCache computeDigest: %v", err)
		}
		if got != want {
			t.Fatalf("symlink digest mismatch: got %s want %s", got.Hex(), want.Hex())
		}
	})

	t.Run("enotdir_not_swallowed", func(t *testing.T) {
		pkg0 := filepath.Join(t.TempDir(), "pkg0")
		pkg1 := filepath.Join(t.TempDir(), "pkg1")
		writeTBFile(t, filepath.Join(pkg0, "Conflict"), "regular-file")
		writeSyntheticOlean(t, filepath.Join(pkg1, "Conflict", "Mod.olean"), nil)
		pkgDirs := []ReadOnlySearchDir{ReadOnlySearchDir(pkg0), ReadOnlySearchDir(pkg1)}

		c := newExternalImportCache(tc, pkgDirs, nil, nil, false)
		_, err := c.locateModule("Conflict.Mod")
		if err == nil {
			t.Fatal("expected ENOTDIR error, got nil")
		}
		if !strings.Contains(err.Error(), "Conflict.Mod") {
			t.Fatalf("expected error for Conflict.Mod, got %v", err)
		}
	})

	t.Run("unsearchable_and_execute_only_pkg_dirs", func(t *testing.T) {
		if os.Geteuid() == 0 {
			t.Skip("chmod permission checks bypassed as root")
		}
		pkg0 := filepath.Join(t.TempDir(), "pkg0")
		pkg1 := filepath.Join(t.TempDir(), "pkg1")
		writeSyntheticOlean(t, filepath.Join(pkg1, "ExecOnly", "Mod.olean"), nil)
		if err := os.MkdirAll(pkg0, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.Chmod(pkg0, 0o444); err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() { _ = os.Chmod(pkg0, 0o755) })

		c444 := newExternalImportCache(tc, []ReadOnlySearchDir{ReadOnlySearchDir(pkg0), ReadOnlySearchDir(pkg1)}, nil, nil, false)
		if _, err := c444.locateModule("ExecOnly.Mod"); err == nil {
			t.Fatal("expected permission error on 0444 pkgDir, got nil")
		}

		pkgExecOnly := filepath.Join(t.TempDir(), "pkgExecOnly")
		writeSyntheticOlean(t, filepath.Join(pkgExecOnly, "ExecOnly", "Mod.olean"), nil)
		if err := os.Chmod(pkgExecOnly, 0o111); err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() { _ = os.Chmod(pkgExecOnly, 0o755) })

		pkgOther := filepath.Join(t.TempDir(), "pkgOther")
		writeSyntheticOlean(t, filepath.Join(pkgOther, "Other", "Mod.olean"), nil)
		c111 := newExternalImportCache(tc, []ReadOnlySearchDir{ReadOnlySearchDir(pkgOther), ReadOnlySearchDir(pkgExecOnly)}, nil, nil, false)
		loc, err := c111.locateModule("ExecOnly.Mod")
		if err != nil {
			t.Fatalf("execute-only pkgDir locateModule failed: %v", err)
		}
		if loc.status != 2 {
			t.Fatalf("execute-only pkgDir loc=%+v, want status=2", loc)
		}
	})
}
