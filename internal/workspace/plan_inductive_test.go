package workspace

import (
	"fmt"
	"maps"
	"math/rand"
	"os"
	"path/filepath"
	"slices"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/internal/lakefile"
	"github.com/orbitingflea/lean-fast/internal/leanlex"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

func referenceComputeModuleKeys(
	layout *ProjectLayout,
	nodes map[string]*PlannedModule,
	levelNames [][]string,
	extCache *externalImportCache,
) (map[string]time.Time, error) {
	extMaxMTime := make(map[string]time.Time, len(nodes))
	for _, names := range levelNames {
		for _, mod := range names {
			pm := nodes[mod]
			modLocal := buildModLocalMap(pm.TransitiveDeps)
			seeds := collectExternalSeedsForModule(pm, nodes, modLocal)
			extDig, extMTime, err := extCache.computeDigestWithMTime(layout.Toolchain, seeds, modLocal)
			if err != nil {
				return nil, fmt.Errorf("%s: external import hash: %w", pm.AbsFile, err)
			}
			pm.ExternalEnvDigest = extDig
			if !extMTime.IsZero() {
				extMaxMTime[mod] = extMTime
			}
			oHash, err := lakefile.SemanticOptionsHash(pm.SemanticOpts, extDig)
			if err != nil {
				return nil, fmt.Errorf("%s: %w", pm.AbsFile, err)
			}
			pm.OptsHash = oHash
		}
	}
	return extMaxMTime, nil
}

func referencePropagateAmbientTaint(nodes map[string]*PlannedModule, requireUnstubbed bool) {
	hasAmbientSrc := make(map[string]bool, len(nodes))
	hasTrackedInput := make(map[string]bool, len(nodes))
	definesIOMeta := make(map[string]bool, len(nodes))
	hasEvalOrCmd := make(map[string]bool, len(nodes))
	hasNativeDec := make(map[string]bool, len(nodes))
	hasPureInit := make(map[string]bool, len(nodes))
	hasOpaqueInit := make(map[string]bool, len(nodes))
	shadowsInit := make(map[string]bool, len(nodes))
	for mod, pm := range nodes {
		an := pm.Analysis
		if !pm.HasAnalysis {
			an = leanlex.AnalyzeSource(pm.Source)
		}
		hasAmbientSrc[mod] = an.HasAmbientSource()
		hasTrackedInput[mod] = len(an.LiteralGetEnvKeys) > 0 || len(an.LiteralIncludePaths) > 0
		definesIOMeta[mod] = an.DefinesIOMetaprogram
		hasEvalOrCmd[mod] = an.HasEvalOrRunCmd
		hasNativeDec[mod] = an.HasNativeDecide
		hasPureInit[mod] = an.HasPureInit
		hasOpaqueInit[mod] = an.HasOpaqueInit
		shadowsInit[mod] = an.ShadowsInitAlloc
	}
	for mod, pm := range nodes {
		if !hasPureInit[mod] || hasOpaqueInit[mod] {
			continue
		}
		for _, td := range pm.TransitiveDeps {
			if shadowsInit[td] {
				hasOpaqueInit[mod] = true
				pm.NeedsFailClosedNoCache = true
				pm.NeedsExclusiveWorker = true
				break
			}
		}
	}
	ambientMacroDep := make(map[string]bool, len(nodes))
	execMacroDep := make(map[string]bool, len(nodes))
	for mod, pm := range nodes {
		if hasOpaqueInit[mod] {
			ambientMacroDep[mod] = true
			continue
		}
		if !definesIOMeta[mod] {
			continue
		}
		if hasAmbientSrc[mod] {
			ambientMacroDep[mod] = true
			continue
		}
		for _, td := range pm.TransitiveDeps {
			if hasAmbientSrc[td] {
				ambientMacroDep[mod] = true
				break
			}
		}
		if ambientMacroDep[mod] {
			continue
		}
		if hasEvalOrCmd[mod] || hasTrackedInput[mod] {
			execMacroDep[mod] = true
			continue
		}
		for _, td := range pm.TransitiveDeps {
			if hasTrackedInput[td] {
				execMacroDep[mod] = true
				break
			}
		}
	}
	reqUnstub := make(map[string]bool)
	for _, pm := range nodes {
		if pm.InspectsAxioms || pm.PrintsProofs {
			for _, td := range pm.TransitiveDeps {
				reqUnstub[td] = true
			}
		}
		canRunDep := definesIOMeta[pm.Module] || hasEvalOrCmd[pm.Module] || hasNativeDec[pm.Module]
		for _, td := range pm.TransitiveDeps {
			if ambientMacroDep[td] || (canRunDep && hasAmbientSrc[td]) {
				pm.NeedsFailClosedNoCache = true
				pm.NeedsExclusiveWorker = true
				break
			}
			if execMacroDep[td] || (definesIOMeta[pm.Module] && hasTrackedInput[td]) {
				pm.NeedsFailClosedNoCache = true
			}
		}
	}
	for mod, pm := range nodes {
		pm.RequireUnstubbed = requireUnstubbed || reqUnstub[mod]
		pm.NeedsBackendCompile = true
	}
}

func cloneInductiveNodes(nodes map[string]*PlannedModule) map[string]*PlannedModule {
	out := make(map[string]*PlannedModule, len(nodes))
	for mod, pm := range nodes {
		cp := *pm
		cp.LocalDeps = slices.Clone(pm.LocalDeps)
		cp.TransitiveDeps = slices.Clone(pm.TransitiveDeps)
		cp.SemanticOpts = slices.Clone(pm.SemanticOpts)
		cp.Header.Imports = slices.Clone(pm.Header.Imports)
		out[mod] = &cp
	}
	return out
}

func makeTestExternalToolchain(t *testing.T, extMods map[string][]string) (Toolchain, []ReadOnlySearchDir, string) {
	t.Helper()
	sysroot := t.TempDir()
	sysLib := filepath.Join(sysroot, "lib", "lean")
	if err := os.MkdirAll(sysLib, 0o755); err != nil {
		t.Fatal(err)
	}
	pkgDir := t.TempDir()
	baseTime := time.Now().Add(-time.Hour).Truncate(time.Second)
	i := 0
	for _, mod := range slices.Sorted(maps.Keys(extMods)) {
		i++
		p := ModuleArtifactBase(pkgDir, mod)
		writeSyntheticOlean(t, p, extMods[mod])
		mt := baseTime.Add(time.Duration(i) * time.Minute)
		if err := os.Chtimes(p, mt, mt); err != nil {
			t.Fatal(err)
		}
	}
	tc := Toolchain{
		Sysroot: toolchain.SysrootDir(sysroot),
		Digest:  Hash256{1, 2, 3, 4},
	}
	return tc, []ReadOnlySearchDir{ReadOnlySearchDir(pkgDir)}, pkgDir
}

func TestComputeModuleKeysEquivalenceRandomized(t *testing.T) {
	extGraph := map[string][]string{
		"Init":  nil,
		"ExtA":  {"ExtB"},
		"ExtB":  nil,
		"ExtC":  {"ExtD"},
		"ExtD":  {"ExtB"},
		"ExtE":  nil,
		"ExtF":  {"ExtE"},
	}
	extNames := []string{"ExtA", "ExtB", "ExtC", "ExtD", "ExtE", "ExtF"}
	tc, pkgDirs, _ := makeTestExternalToolchain(t, extGraph)
	layout := &ProjectLayout{Toolchain: tc, PackageSearchDirs: pkgDirs}

	optSets := [][]LeanOption{
		nil,
		{{Name: "autoImplicit", Value: "false"}},
		{{Name: "pp.all", Value: "true"}},
	}

	rng := rand.New(rand.NewSource(20270102))
	names := make([]string, 12)
	for i := range names {
		names[i] = fmt.Sprintf("Demo.M%02d", i)
	}

	for seed := 0; seed < 80; seed++ {
		nodes := make(map[string]*PlannedModule, len(names))
		for i, mod := range names {
			hdr := ParsedHeader{Prelude: rng.Intn(4) == 0}
			var localDeps []string
			for j := 0; j < i; j++ {
				if rng.Intn(4) == 0 {
					localDeps = append(localDeps, names[j])
					hdr.Imports = append(hdr.Imports, leanlex.ImportSpec{Module: names[j]})
				}
			}
			for _, ext := range extNames {
				if rng.Intn(8) == 0 {
					hdr.Imports = append(hdr.Imports, leanlex.ImportSpec{Module: ext})
				}
			}
			opts := optSets[0]
			if rng.Intn(5) == 0 {
				opts = optSets[1+rng.Intn(2)]
			}
			nodes[mod] = &PlannedModule{
				Module:       mod,
				AbsFile:      mod + ".lean",
				Header:       hdr,
				LocalDeps:    localDeps,
				SemanticOpts: opts,
			}
		}
		levelNames, err := levelModuleGraph(nodes)
		if err != nil {
			t.Fatalf("seed=%d levelModuleGraph: %v", seed, err)
		}

		for _, skipPartMTime := range []bool{false, true} {
			gotNodes := cloneInductiveNodes(nodes)
			refNodes := cloneInductiveNodes(nodes)

			gotCache := newExternalImportCache(tc, pkgDirs, nil, nil, false)
			gotCache.skipPartMTime = skipPartMTime
			refCache := newExternalImportCache(tc, pkgDirs, nil, nil, false)
			refCache.skipPartMTime = skipPartMTime

			gotMT, err := computeModuleKeys(layout, gotNodes, levelNames, gotCache)
			if err != nil {
				t.Fatalf("seed=%d skipMT=%v computeModuleKeys: %v", seed, skipPartMTime, err)
			}
			refMT, err := referenceComputeModuleKeys(layout, refNodes, levelNames, refCache)
			if err != nil {
				t.Fatalf("seed=%d skipMT=%v referenceComputeModuleKeys: %v", seed, skipPartMTime, err)
			}
			for _, mod := range names {
				if gotNodes[mod].ExternalEnvDigest != refNodes[mod].ExternalEnvDigest {
					t.Fatalf("seed=%d skipMT=%v %s: ExternalEnvDigest %x != %x", seed, skipPartMTime, mod, gotNodes[mod].ExternalEnvDigest, refNodes[mod].ExternalEnvDigest)
				}
				if gotNodes[mod].OptsHash != refNodes[mod].OptsHash {
					t.Fatalf("seed=%d skipMT=%v %s: OptsHash %x != %x", seed, skipPartMTime, mod, gotNodes[mod].OptsHash, refNodes[mod].OptsHash)
				}
				if !gotMT[mod].Equal(refMT[mod]) {
					t.Fatalf("seed=%d skipMT=%v %s: extMaxMTime %v != %v", seed, skipPartMTime, mod, gotMT[mod], refMT[mod])
				}
			}
		}
	}
}

func TestComputeModuleKeysLocalExternalCollisionAndFallbacks(t *testing.T) {
	t.Run("transitive_external_name_collides_with_local", func(t *testing.T) {
		tc, pkgDirs, _ := makeTestExternalToolchain(t, map[string][]string{
			"Init":    nil,
			"ExtTop":  {"ExtMid"},
			"ExtMid":  {"ExtLeaf"},
			"ExtLeaf": nil,
		})
		layout := &ProjectLayout{Toolchain: tc, PackageSearchDirs: pkgDirs}

		nodes := map[string]*PlannedModule{
			"ExtMid": {
				Module:  "ExtMid",
				AbsFile: "ExtMid.lean",
				Header:  ParsedHeader{Prelude: true},
			},
			"Consumer": {
				Module:    "Consumer",
				AbsFile:   "Consumer.lean",
				LocalDeps: []string{"ExtMid"},
				Header: ParsedHeader{
					Prelude: true,
					Imports: []leanlex.ImportSpec{{Module: "ExtMid"}, {Module: "ExtTop"}},
				},
			},
			"Sibling": {
				Module:  "Sibling",
				AbsFile: "Sibling.lean",
				Header: ParsedHeader{
					Prelude: true,
					Imports: []leanlex.ImportSpec{{Module: "ExtTop"}},
				},
			},
		}
		levelNames, err := levelModuleGraph(nodes)
		if err != nil {
			t.Fatal(err)
		}
		gotNodes := cloneInductiveNodes(nodes)
		refNodes := cloneInductiveNodes(nodes)
		gotMT, err := computeModuleKeys(layout, gotNodes, levelNames, newExternalImportCache(tc, pkgDirs, nil, nil, false))
		if err != nil {
			t.Fatal(err)
		}
		refMT, err := referenceComputeModuleKeys(layout, refNodes, levelNames, newExternalImportCache(tc, pkgDirs, nil, nil, false))
		if err != nil {
			t.Fatal(err)
		}
		for mod := range nodes {
			if gotNodes[mod].ExternalEnvDigest != refNodes[mod].ExternalEnvDigest || gotNodes[mod].OptsHash != refNodes[mod].OptsHash || !gotMT[mod].Equal(refMT[mod]) {
				t.Fatalf("%s mismatch: got (%x, %x, %v) want (%x, %x, %v)", mod,
					gotNodes[mod].ExternalEnvDigest, gotNodes[mod].OptsHash, gotMT[mod],
					refNodes[mod].ExternalEnvDigest, refNodes[mod].OptsHash, refMT[mod])
			}
		}
		if gotNodes["Consumer"].ExternalEnvDigest == gotNodes["Sibling"].ExternalEnvDigest {
			t.Fatalf("expected Consumer (masking ExtMid) and Sibling (including ExtMid/ExtLeaf) to have distinct ExternalEnvDigests")
		}
	})

	t.Run("local_Init_shadows_implicit_prelude_seed", func(t *testing.T) {
		tc, pkgDirs, _ := makeTestExternalToolchain(t, map[string][]string{
			"Init": {"ExtLeaf"},
			"ExtLeaf": nil,
		})
		layout := &ProjectLayout{Toolchain: tc, PackageSearchDirs: pkgDirs}
		nodes := map[string]*PlannedModule{
			"Init": {
				Module:  "Init",
				AbsFile: "Init.lean",
				Header:  ParsedHeader{Prelude: true},
			},
			"Client": {
				Module:    "Client",
				AbsFile:   "Client.lean",
				LocalDeps: []string{"Init"},
				Header:    ParsedHeader{Imports: []leanlex.ImportSpec{{Module: "Init"}}},
			},
			"Standalone": {
				Module:  "Standalone",
				AbsFile: "Standalone.lean",
				Header:  ParsedHeader{},
			},
		}
		levelNames, err := levelModuleGraph(nodes)
		if err != nil {
			t.Fatal(err)
		}
		gotNodes := cloneInductiveNodes(nodes)
		refNodes := cloneInductiveNodes(nodes)
		if _, err := computeModuleKeys(layout, gotNodes, levelNames, newExternalImportCache(tc, pkgDirs, nil, nil, false)); err != nil {
			t.Fatal(err)
		}
		if _, err := referenceComputeModuleKeys(layout, refNodes, levelNames, newExternalImportCache(tc, pkgDirs, nil, nil, false)); err != nil {
			t.Fatal(err)
		}
		for mod := range nodes {
			if gotNodes[mod].ExternalEnvDigest != refNodes[mod].ExternalEnvDigest || gotNodes[mod].OptsHash != refNodes[mod].OptsHash {
				t.Fatalf("%s mismatch: got (%x, %x) want (%x, %x)", mod,
					gotNodes[mod].ExternalEnvDigest, gotNodes[mod].OptsHash,
					refNodes[mod].ExternalEnvDigest, refNodes[mod].OptsHash)
			}
		}
		if gotNodes["Client"].ExternalEnvDigest == gotNodes["Standalone"].ExternalEnvDigest {
			t.Fatalf("expected Client (masking local Init) and Standalone (external Init) to differ")
		}
	})

	t.Run("header_local_mismatch_falls_back_cleanly", func(t *testing.T) {
		tc, pkgDirs, _ := makeTestExternalToolchain(t, map[string][]string{
			"Init": nil,
			"B":    nil,
		})
		layout := &ProjectLayout{Toolchain: tc, PackageSearchDirs: pkgDirs}
		// Synthetic plan where A's header mentions B (which is in nodes) without B in A.LocalDeps.
		nodes := map[string]*PlannedModule{
			"A": {
				Module:  "A",
				AbsFile: "A.lean",
				Header:  ParsedHeader{Imports: []leanlex.ImportSpec{{Module: "B"}}},
			},
			"B": {
				Module:  "B",
				AbsFile: "B.lean",
				Header:  ParsedHeader{},
			},
		}
		levelNames, err := levelModuleGraph(nodes)
		if err != nil {
			t.Fatal(err)
		}
		gotNodes := cloneInductiveNodes(nodes)
		refNodes := cloneInductiveNodes(nodes)
		if _, err := computeModuleKeys(layout, gotNodes, levelNames, newExternalImportCache(tc, pkgDirs, nil, nil, false)); err != nil {
			t.Fatal(err)
		}
		if _, err := referenceComputeModuleKeys(layout, refNodes, levelNames, newExternalImportCache(tc, pkgDirs, nil, nil, false)); err != nil {
			t.Fatal(err)
		}
		for mod := range nodes {
			if gotNodes[mod].ExternalEnvDigest != refNodes[mod].ExternalEnvDigest || gotNodes[mod].OptsHash != refNodes[mod].OptsHash {
				t.Fatalf("%s mismatch on fallback", mod)
			}
		}
	})

	t.Run("shared_seed_set_computes_external_digest_once", func(t *testing.T) {
		tc, pkgDirs, _ := makeTestExternalToolchain(t, map[string][]string{
			"Init": nil,
			"ExtA": nil,
		})
		layout := &ProjectLayout{Toolchain: tc, PackageSearchDirs: pkgDirs}
		const n = 100
		nodes := make(map[string]*PlannedModule, n)
		for i := 0; i < n; i++ {
			mod := fmt.Sprintf("Chain.M%03d", i)
			hdr := ParsedHeader{Imports: []leanlex.ImportSpec{{Module: "ExtA"}}}
			var localDeps []string
			if i > 0 {
				prev := fmt.Sprintf("Chain.M%03d", i-1)
				localDeps = []string{prev}
				hdr.Imports = append(hdr.Imports, leanlex.ImportSpec{Module: prev})
			}
			nodes[mod] = &PlannedModule{Module: mod, AbsFile: mod + ".lean", Header: hdr, LocalDeps: localDeps}
		}
		levelNames, err := levelModuleGraph(nodes)
		if err != nil {
			t.Fatal(err)
		}
		before := extDigestComputeCounter.Load()
		if _, err := computeModuleKeys(layout, nodes, levelNames, newExternalImportCache(tc, pkgDirs, nil, nil, false)); err != nil {
			t.Fatal(err)
		}
		if delta := extDigestComputeCounter.Load() - before; delta != 1 {
			t.Fatalf("expected exactly 1 external digest computation across %d modules, got %d", n, delta)
		}
	})

	t.Run("unreadable_external_shadowed_by_local_recovers_via_modLocal", func(t *testing.T) {
		tc, pkgDirs, pkgDir := makeTestExternalToolchain(t, map[string][]string{
			"Init":   nil,
			"ExtTop": {"Shadowed.Sub"},
		})
		// Place a regular file at Shadowed so os.Stat(Shadowed/Sub.olean) returns ENOTDIR
		// unless Shadowed.Sub is masked by localMods.
		if err := os.WriteFile(filepath.Join(pkgDir, "Shadowed"), []byte("not-a-dir"), 0o644); err != nil {
			t.Fatal(err)
		}
		layout := &ProjectLayout{Toolchain: tc, PackageSearchDirs: pkgDirs}

		nodes := map[string]*PlannedModule{
			"Shadowed.Sub": {
				Module:  "Shadowed.Sub",
				AbsFile: "Shadowed/Sub.lean",
				Header:  ParsedHeader{Prelude: true},
			},
			"Consumer": {
				Module:    "Consumer",
				AbsFile:   "Consumer.lean",
				LocalDeps: []string{"Shadowed.Sub"},
				Header: ParsedHeader{
					Prelude: true,
					Imports: []leanlex.ImportSpec{{Module: "Shadowed.Sub"}, {Module: "ExtTop"}},
				},
			},
		}
		levelNames, err := levelModuleGraph(nodes)
		if err != nil {
			t.Fatal(err)
		}
		gotNodes := cloneInductiveNodes(nodes)
		refNodes := cloneInductiveNodes(nodes)
		if _, err := computeModuleKeys(layout, gotNodes, levelNames, newExternalImportCache(tc, pkgDirs, nil, nil, false)); err != nil {
			t.Fatalf("expected shadowed consumer to succeed, got %v", err)
		}
		if _, err := referenceComputeModuleKeys(layout, refNodes, levelNames, newExternalImportCache(tc, pkgDirs, nil, nil, false)); err != nil {
			t.Fatalf("reference failed unexpectedly: %v", err)
		}
		if gotNodes["Consumer"].ExternalEnvDigest != refNodes["Consumer"].ExternalEnvDigest {
			t.Fatalf("ExternalEnvDigest mismatch after shadowed error recovery")
		}

		// Without Shadowed.Sub in TransitiveDeps, Unshadowed must return the stat error.
		unshadowed := map[string]*PlannedModule{
			"Unshadowed": {
				Module:  "Unshadowed",
				AbsFile: "Unshadowed.lean",
				Header: ParsedHeader{
					Prelude: true,
					Imports: []leanlex.ImportSpec{{Module: "ExtTop"}},
				},
			},
		}
		uLevels, err := levelModuleGraph(unshadowed)
		if err != nil {
			t.Fatal(err)
		}
		if _, err := computeModuleKeys(layout, unshadowed, uLevels, newExternalImportCache(tc, pkgDirs, nil, nil, false)); err == nil {
			t.Fatalf("expected unshadowed consumer to return external import error")
		}
	})

	t.Run("nul_byte_module_name_does_not_collide_in_seed_interner", func(t *testing.T) {
		tc, pkgDirs, _ := makeTestExternalToolchain(t, map[string][]string{
			"Init": nil,
			"A":    nil,
			"B":    nil,
			"C":    nil,
		})
		layout := &ProjectLayout{Toolchain: tc, PackageSearchDirs: pkgDirs}
		nodes := map[string]*PlannedModule{
			"SingleNul": {
				Module:  "SingleNul",
				AbsFile: "SingleNul.lean",
				Header: ParsedHeader{
					Prelude: true,
					Imports: []leanlex.ImportSpec{{Module: "A\x00B"}},
				},
			},
			"PairAB": {
				Module:  "PairAB",
				AbsFile: "PairAB.lean",
				Header: ParsedHeader{
					Prelude: true,
					Imports: []leanlex.ImportSpec{{Module: "A"}, {Module: "B"}},
				},
			},
			"MultiLeft": {
				Module:  "MultiLeft",
				AbsFile: "MultiLeft.lean",
				Header: ParsedHeader{
					Prelude: true,
					Imports: []leanlex.ImportSpec{{Module: "A\x00B"}, {Module: "C"}},
				},
			},
			"MultiRight": {
				Module:  "MultiRight",
				AbsFile: "MultiRight.lean",
				Header: ParsedHeader{
					Prelude: true,
					Imports: []leanlex.ImportSpec{{Module: "A"}, {Module: "B\x00C"}},
				},
			},
			"TripleABC": {
				Module:  "TripleABC",
				AbsFile: "TripleABC.lean",
				Header: ParsedHeader{
					Prelude: true,
					Imports: []leanlex.ImportSpec{{Module: "A"}, {Module: "B"}, {Module: "C"}},
				},
			},
		}
		levelNames, err := levelModuleGraph(nodes)
		if err != nil {
			t.Fatal(err)
		}
		gotNodes := cloneInductiveNodes(nodes)
		refNodes := cloneInductiveNodes(nodes)
		if _, err := computeModuleKeys(layout, gotNodes, levelNames, newExternalImportCache(tc, pkgDirs, nil, nil, false)); err != nil {
			t.Fatal(err)
		}
		if _, err := referenceComputeModuleKeys(layout, refNodes, levelNames, newExternalImportCache(tc, pkgDirs, nil, nil, false)); err != nil {
			t.Fatal(err)
		}
		for mod := range nodes {
			if gotNodes[mod].ExternalEnvDigest != refNodes[mod].ExternalEnvDigest || gotNodes[mod].OptsHash != refNodes[mod].OptsHash {
				t.Fatalf("%s mismatch: got (%x, %x) want (%x, %x)", mod,
					gotNodes[mod].ExternalEnvDigest, gotNodes[mod].OptsHash,
					refNodes[mod].ExternalEnvDigest, refNodes[mod].OptsHash)
			}
		}
		if gotNodes["SingleNul"].ExternalEnvDigest == gotNodes["PairAB"].ExternalEnvDigest {
			t.Fatalf("expected A\\x00B and {A, B} to produce distinct ExternalEnvDigests")
		}
		if gotNodes["MultiLeft"].ExternalEnvDigest == gotNodes["MultiRight"].ExternalEnvDigest {
			t.Fatalf("expected {A\\x00B, C} and {A, B\\x00C} to produce distinct ExternalEnvDigests")
		}
		if gotNodes["MultiLeft"].ExternalEnvDigest == gotNodes["TripleABC"].ExternalEnvDigest {
			t.Fatalf("expected {A\\x00B, C} and {A, B, C} to produce distinct ExternalEnvDigests")
		}
		if gotNodes["MultiRight"].ExternalEnvDigest == gotNodes["TripleABC"].ExternalEnvDigest {
			t.Fatalf("expected {A, B\\x00C} and {A, B, C} to produce distinct ExternalEnvDigests")
		}
	})

	t.Run("error_order_matches_header_order_across_unreadable_imports", func(t *testing.T) {
		tc, pkgDirs, pkgDir := makeTestExternalToolchain(t, map[string][]string{
			"Init": nil,
		})
		if err := os.WriteFile(filepath.Join(pkgDir, "Z"), []byte("not-a-dir"), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(pkgDir, "A"), []byte("not-a-dir"), 0o644); err != nil {
			t.Fatal(err)
		}
		layout := &ProjectLayout{Toolchain: tc, PackageSearchDirs: pkgDirs}
		nodes := map[string]*PlannedModule{
			"M": {
				Module:  "M",
				AbsFile: "M.lean",
				Header: ParsedHeader{
					Prelude: true,
					Imports: []leanlex.ImportSpec{{Module: "Z.Bad"}, {Module: "A.Bad"}},
				},
			},
		}
		levelNames, err := levelModuleGraph(nodes)
		if err != nil {
			t.Fatal(err)
		}
		gotNodes := cloneInductiveNodes(nodes)
		refNodes := cloneInductiveNodes(nodes)
		_, gotErr := computeModuleKeys(layout, gotNodes, levelNames, newExternalImportCache(tc, pkgDirs, nil, nil, false))
		_, refErr := referenceComputeModuleKeys(layout, refNodes, levelNames, newExternalImportCache(tc, pkgDirs, nil, nil, false))
		if gotErr == nil || refErr == nil {
			t.Fatalf("expected both implementations to fail: gotErr=%v refErr=%v", gotErr, refErr)
		}
		if gotErr.Error() != refErr.Error() {
			t.Fatalf("error order mismatch:\ngot:  %v\nwant: %v", gotErr, refErr)
		}
	})

	t.Run("chain_of_distinct_external_imports_keeps_linear_dag_storage", func(t *testing.T) {
		const n = 120
		extGraph := make(map[string][]string, n+1)
		extGraph["Init"] = nil
		for i := 0; i < n; i++ {
			extGraph[fmt.Sprintf("Ext%03d", i)] = nil
		}
		tc, pkgDirs, _ := makeTestExternalToolchain(t, extGraph)
		layout := &ProjectLayout{Toolchain: tc, PackageSearchDirs: pkgDirs}

		nodes := make(map[string]*PlannedModule, n)
		dag := newSeedSetDAG()
		prevRep := 0
		for i := 0; i < n; i++ {
			mod := fmt.Sprintf("Chain.M%03d", i)
			extName := fmt.Sprintf("Ext%03d", i)
			hdr := ParsedHeader{Prelude: true, Imports: []leanlex.ImportSpec{{Module: extName}}}
			var localDeps []string
			var childReps []int
			if i > 0 {
				prev := fmt.Sprintf("Chain.M%03d", i-1)
				localDeps = []string{prev}
				hdr.Imports = append(hdr.Imports, leanlex.ImportSpec{Module: prev})
				childReps = []int{prevRep}
			}
			nodes[mod] = &PlannedModule{Module: mod, AbsFile: mod + ".lean", Header: hdr, LocalDeps: localDeps}
			prevRep, _ = dag.intern([]int{dag.internSeedName(extName, false)}, childReps)
		}
		if stored := dag.storedEntries(); stored > 2*n {
			t.Fatalf("expected O(N) DAG storage (<= %d), got %d", 2*n, stored)
		}

		levelNames, err := levelModuleGraph(nodes)
		if err != nil {
			t.Fatal(err)
		}
		gotNodes := cloneInductiveNodes(nodes)
		refNodes := cloneInductiveNodes(nodes)
		if _, err := computeModuleKeys(layout, gotNodes, levelNames, newExternalImportCache(tc, pkgDirs, nil, nil, false)); err != nil {
			t.Fatal(err)
		}
		if _, err := referenceComputeModuleKeys(layout, refNodes, levelNames, newExternalImportCache(tc, pkgDirs, nil, nil, false)); err != nil {
			t.Fatal(err)
		}
		for mod := range nodes {
			if gotNodes[mod].ExternalEnvDigest != refNodes[mod].ExternalEnvDigest || gotNodes[mod].OptsHash != refNodes[mod].OptsHash {
				t.Fatalf("%s mismatch: got (%x, %x) want (%x, %x)", mod,
					gotNodes[mod].ExternalEnvDigest, gotNodes[mod].OptsHash,
					refNodes[mod].ExternalEnvDigest, refNodes[mod].OptsHash)
			}
		}
	})

	t.Run("shared_base_fanin_deduplicates_inherited_subgraphs", func(t *testing.T) {
		const n = 60
		extGraph := make(map[string][]string, 3*n+1)
		extGraph["Init"] = nil
		baseImports := make([]leanlex.ImportSpec, n)
		baseSeedIDs := make([]int, n)
		dag := newSeedSetDAG()
		for i := 0; i < n; i++ {
			bName := fmt.Sprintf("BaseExt%03d", i)
			uName := fmt.Sprintf("ChildExt%03d", i)
			pName := fmt.Sprintf("ParentExt%03d", i)
			extGraph[bName] = nil
			extGraph[uName] = nil
			extGraph[pName] = nil
			baseImports[i] = leanlex.ImportSpec{Module: bName}
			baseSeedIDs[i] = dag.internSeedName(bName, false)
		}

		baseRep, _ := dag.intern(baseSeedIDs, nil)
		childReps := make([]int, n)
		for i := 0; i < n; i++ {
			uID := dag.internSeedName(fmt.Sprintf("ChildExt%03d", i), false)
			childReps[i], _ = dag.intern([]int{uID}, []int{baseRep})
		}
		visitsBeforeParents := dag.dfsNodeVisits
		for i := 0; i < n; i++ {
			childrenCopy := append([]int(nil), childReps...)
			dag.intern(nil, childrenCopy)
		}
		sharedVisits := dag.dfsNodeVisits - visitsBeforeParents
		if sharedVisits > n+1 {
			t.Fatalf("expected identical fan-in parents to visit <= %d DAG nodes total, got %d", n+1, sharedVisits)
		}

		visitsBeforeUnique := dag.dfsNodeVisits
		for i := 0; i < n; i++ {
			pID := dag.internSeedName(fmt.Sprintf("ParentExt%03d", i), false)
			childrenCopy := append([]int(nil), childReps...)
			dag.intern([]int{pID}, childrenCopy)
		}
		uniqueVisits := dag.dfsNodeVisits - visitsBeforeUnique
		if uniqueVisits > n*(n+1) {
			t.Fatalf("expected unique fan-in parents to visit <= %d DAG nodes total, got %d", n*(n+1), uniqueVisits)
		}

		tc, pkgDirs, _ := makeTestExternalToolchain(t, extGraph)
		layout := &ProjectLayout{Toolchain: tc, PackageSearchDirs: pkgDirs}
		nodes := make(map[string]*PlannedModule, 2*n+1)
		nodes["Base"] = &PlannedModule{
			Module:  "Base",
			AbsFile: "Base.lean",
			Header:  ParsedHeader{Prelude: true, Imports: baseImports},
		}
		childNames := make([]string, n)
		childImps := make([]leanlex.ImportSpec, n)
		for i := 0; i < n; i++ {
			cMod := fmt.Sprintf("Child%03d", i)
			childNames[i] = cMod
			childImps[i] = leanlex.ImportSpec{Module: cMod}
			nodes[cMod] = &PlannedModule{
				Module:    cMod,
				AbsFile:   cMod + ".lean",
				LocalDeps: []string{"Base"},
				Header: ParsedHeader{
					Prelude: true,
					Imports: []leanlex.ImportSpec{
						{Module: "Base"},
						{Module: fmt.Sprintf("ChildExt%03d", i)},
					},
				},
			}
		}
		for i := 0; i < n; i++ {
			pMod := fmt.Sprintf("Parent%03d", i)
			nodes[pMod] = &PlannedModule{
				Module:    pMod,
				AbsFile:   pMod + ".lean",
				LocalDeps: append([]string(nil), childNames...),
				Header:    ParsedHeader{Prelude: true, Imports: append([]leanlex.ImportSpec(nil), childImps...)},
			}
		}
		levelNames, err := levelModuleGraph(nodes)
		if err != nil {
			t.Fatal(err)
		}
		gotNodes := cloneInductiveNodes(nodes)
		refNodes := cloneInductiveNodes(nodes)
		before := extDigestComputeCounter.Load()
		if _, err := computeModuleKeys(layout, gotNodes, levelNames, newExternalImportCache(tc, pkgDirs, nil, nil, false)); err != nil {
			t.Fatal(err)
		}
		if delta := extDigestComputeCounter.Load() - before; delta != n+2 {
			t.Fatalf("expected %d external digest computations (1 base + %d children + 1 shared parent), got %d", n+2, n, delta)
		}
		if _, err := referenceComputeModuleKeys(layout, refNodes, levelNames, newExternalImportCache(tc, pkgDirs, nil, nil, false)); err != nil {
			t.Fatal(err)
		}
		for mod := range nodes {
			if gotNodes[mod].ExternalEnvDigest != refNodes[mod].ExternalEnvDigest || gotNodes[mod].OptsHash != refNodes[mod].OptsHash {
				t.Fatalf("%s mismatch: got (%x, %x) want (%x, %x)", mod,
					gotNodes[mod].ExternalEnvDigest, gotNodes[mod].OptsHash,
					refNodes[mod].ExternalEnvDigest, refNodes[mod].OptsHash)
			}
		}
	})
}

func TestPropagateAmbientTaintEquivalenceRandomized(t *testing.T) {
	rng := rand.New(rand.NewSource(9911))
	names := []string{"M0", "M1", "M2", "M3", "M4", "M5", "M6", "M7", "M8", "M9"}

	for seed := 0; seed < 200; seed++ {
		nodes := make(map[string]*PlannedModule, len(names))
		for i, mod := range names {
			var localDeps []string
			var imps []leanlex.ImportSpec
			for j := 0; j < i; j++ {
				if rng.Intn(4) == 0 {
					localDeps = append(localDeps, names[j])
					imps = append(imps, leanlex.ImportSpec{Module: names[j]})
				}
			}
			an := leanlex.SourceAnalysis{
				DefinesIOMetaprogram: rng.Intn(5) == 0,
				HasEvalOrRunCmd:      rng.Intn(5) == 0,
				HasNativeDecide:      rng.Intn(6) == 0,
				HasPureInit:          rng.Intn(5) == 0,
				HasOpaqueInit:        rng.Intn(8) == 0,
				ShadowsInitAlloc:     rng.Intn(6) == 0,
				HasRelativeIO:        rng.Intn(7) == 0,
				DynamicIOGetEnv:      rng.Intn(10) == 0,
				NonLiteralInclude:    rng.Intn(10) == 0,
				HasUnsafeOrExtern:    rng.Intn(10) == 0,
				InspectsAxioms:       rng.Intn(6) == 0,
				PrintsProofs:         rng.Intn(6) == 0,
			}
			if rng.Intn(6) == 0 {
				an.LiteralGetEnvKeys = []string{"FOO"}
			}
			if rng.Intn(6) == 0 {
				an.LiteralIncludePaths = []string{"bar.txt"}
			}
			nodes[mod] = &PlannedModule{
				Module:                 mod,
				AbsFile:                mod + ".lean",
				Header:                 ParsedHeader{Imports: imps},
				LocalDeps:              localDeps,
				HasAnalysis:            true,
				Analysis:               an,
				InspectsAxioms:         an.InspectsAxioms,
				PrintsProofs:           an.PrintsProofs,
				NeedsFailClosedNoCache: an.NeedsDirectNoCache(),
				NeedsExclusiveWorker:   an.ExecutesAmbientIO(),
			}
		}
		levelNames, err := levelModuleGraph(nodes)
		if err != nil {
			t.Fatalf("seed=%d levelModuleGraph: %v", seed, err)
		}

		for _, reqUnstub := range []bool{false, true} {
			gotNodes := cloneInductiveNodes(nodes)
			refNodes := cloneInductiveNodes(nodes)
			propagateAmbientTaint(gotNodes, levelNames, reqUnstub)
			referencePropagateAmbientTaint(refNodes, reqUnstub)

			for _, mod := range names {
				g, r := gotNodes[mod], refNodes[mod]
				if g.NeedsFailClosedNoCache != r.NeedsFailClosedNoCache ||
					g.NeedsExclusiveWorker != r.NeedsExclusiveWorker ||
					g.RequireUnstubbed != r.RequireUnstubbed ||
					g.NeedsBackendCompile != r.NeedsBackendCompile {
					t.Fatalf("seed=%d reqUnstub=%v %s: got (noCache=%v excl=%v unstub=%v backend=%v) want (%v, %v, %v, %v)",
						seed, reqUnstub, mod,
						g.NeedsFailClosedNoCache, g.NeedsExclusiveWorker, g.RequireUnstubbed, g.NeedsBackendCompile,
						r.NeedsFailClosedNoCache, r.NeedsExclusiveWorker, r.RequireUnstubbed, r.NeedsBackendCompile)
				}
			}
		}
	}
}

func BenchmarkPlanCheckKeysAndTaintDeep25x40(b *testing.B) {
	const layers, width = 25, 40
	sysroot := b.TempDir()
	if err := os.MkdirAll(filepath.Join(sysroot, "lib", "lean"), 0o755); err != nil {
		b.Fatal(err)
	}
	pkgDir := b.TempDir()
	writeSyntheticOlean(b, ModuleArtifactBase(pkgDir, "Init"), nil)
	tc := Toolchain{Sysroot: toolchain.SysrootDir(sysroot), Digest: Hash256{7, 8, 9}}
	layout := &ProjectLayout{Toolchain: tc, PackageSearchDirs: []ReadOnlySearchDir{ReadOnlySearchDir(pkgDir)}}

	nodes := make(map[string]*PlannedModule, layers*width)
	for lv := 0; lv < layers; lv++ {
		for w := 0; w < width; w++ {
			mod := fmt.Sprintf("L%02d.M%02d", lv, w)
			var localDeps []string
			var imps []leanlex.ImportSpec
			if lv > 0 {
				for k := 0; k < width; k++ {
					dep := fmt.Sprintf("L%02d.M%02d", lv-1, k)
					localDeps = append(localDeps, dep)
					imps = append(imps, leanlex.ImportSpec{Module: dep})
				}
			}
			nodes[mod] = &PlannedModule{
				Module:      mod,
				AbsFile:     mod + ".lean",
				Header:      ParsedHeader{Imports: imps},
				LocalDeps:   localDeps,
				HasAnalysis: true,
			}
		}
	}
	levelNames, err := levelModuleGraph(nodes)
	if err != nil {
		b.Fatal(err)
	}

	b.Run("computeModuleKeys", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			ec := newExternalImportCache(tc, layout.PackageSearchDirs, nil, nil, false)
			ec.skipPartMTime = true
			if _, err := computeModuleKeys(layout, nodes, levelNames, ec); err != nil {
				b.Fatal(err)
			}
		}
	})

	b.Run("propagateAmbientTaint", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			propagateAmbientTaint(nodes, levelNames, false)
		}
	})
}
