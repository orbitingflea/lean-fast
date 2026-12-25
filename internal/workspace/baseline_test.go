package workspace

import (
	"encoding/json"
	"fmt"
	"math/rand"
	"os"
	"path/filepath"
	"reflect"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/leanlex"
)

// refUsesPrivateExport is the brute-force reference implementation backed directly by computeImportAccess.
func refUsesPrivateExport(w *WorkspaceReverseDeps, consumerMod, targetMod string) bool {
	if w == nil || len(w.Headers) == 0 {
		return false
	}
	hdr, ok := w.Headers[consumerMod]
	if !ok {
		return false
	}
	return computeImportAccess(hdr, w.Headers)[targetMod].ImportAll
}

func refTransitiveMatchingImporters(w *WorkspaceReverseDeps, rootMod string, pred func(WorkspaceModuleNode) bool) []WorkspaceModuleNode {
	if w == nil || len(w.RevImporters) == 0 {
		return nil
	}
	visited := map[string]bool{rootMod: true}
	queue := append([]WorkspaceModuleNode(nil), w.RevImporters[rootMod]...)
	var out []WorkspaceModuleNode
	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		if visited[cur.Module] {
			continue
		}
		visited[cur.Module] = true
		if pred(cur) {
			out = append(out, cur)
		}
		for _, nxt := range w.RevImporters[cur.Module] {
			if !visited[nxt.Module] {
				queue = append(queue, nxt)
			}
		}
	}
	sortWorkspaceModuleNodes(out)
	return out
}

func refPrivateImporters(w *WorkspaceReverseDeps, rootMod string) []WorkspaceModuleNode {
	return refTransitiveMatchingImporters(w, rootMod, func(cur WorkspaceModuleNode) bool {
		return refUsesPrivateExport(w, cur.Module, rootMod)
	})
}

func refTransitiveAxiomInspectors(w *WorkspaceReverseDeps, rootMod string) []WorkspaceModuleNode {
	return refTransitiveMatchingImporters(w, rootMod, func(cur WorkspaceModuleNode) bool {
		return w.InspectsAxioms[cur.Module]
	})
}

// refNextRippleTargets is the brute-force reference implementation of NextRippleTargets.
func refNextRippleTargets(
	plan *CheckPlan,
	preBaseline map[string]ModuleBaseline,
	waveResolved map[string]ResolvedModuleArtifact,
	rd *WorkspaceReverseDeps,
	alreadyPromoted map[string]bool,
) ([]string, []string) {
	if len(waveResolved) == 0 {
		return nil, nil
	}
	promotedFiles := make(map[string]bool)
	var nodes []WorkspaceModuleNode
	addNode := func(n WorkspaceModuleNode) {
		if alreadyPromoted[n.Module] || promotedFiles[n.AbsFile] {
			return
		}
		promotedFiles[n.AbsFile] = true
		nodes = append(nodes, n)
	}

	for _, lvl := range plan.Levels {
		for _, pm := range lvl {
			res, ok := waveResolved[pm.Module]
			if !ok {
				continue
			}
			prev, hasPrev := preBaseline[pm.Module]
			unbaselinedSelf := !hasPrev && pm.IsTarget
			expChangedSelf := hasPrev && prev.OleanExportHash != res.OleanExportHash
			privExp := res.effectivePrivateExportHash()
			privExpChangedSelf := hasPrev && prev.effectivePrivateExportHash() != privExp
			axChangedSelf := hasPrev && prev.AxiomDigest != res.AxiomDigest

			expStaleChild := false
			privExpStaleChild := false
			axStaleDesc := false
			for _, bMod := range preBaseline {
				if oldExp := bMod.UpstreamExportHashes[pm.Module]; oldExp != "" {
					if bMod.PrivateExportDeps[pm.Module] {
						if oldExp != privExp {
							privExpStaleChild = true
						}
					} else if oldExp != res.OleanExportHash {
						expStaleChild = true
					}
				}
				if !axStaleDesc {
					if oldAx := bMod.UpstreamAxiomDigests[pm.Module]; oldAx != "" && oldAx != res.AxiomDigest {
						axStaleDesc = true
					}
				}
				if expStaleChild && privExpStaleChild && axStaleDesc {
					break
				}
			}

			if !unbaselinedSelf && !expChangedSelf && !expStaleChild && !privExpChangedSelf && !privExpStaleChild && !axChangedSelf && !axStaleDesc {
				continue
			}

			promoteDeps := func(deps []WorkspaceModuleNode, changedSelf bool, curDigest string, recordedFn func(ModuleBaseline) map[string]string) {
				for _, dep := range deps {
					if alreadyPromoted[dep.Module] {
						continue
					}
					if _, checkedInWave := waveResolved[dep.Module]; checkedInWave {
						continue
					}
					if bDep, ok := preBaseline[dep.Module]; ok {
						oldDigest := recordedFn(bDep)[pm.Module]
						if curDigest != "" && oldDigest == curDigest {
							continue
						}
						addNode(dep)
						continue
					}
					if changedSelf || unbaselinedSelf {
						addNode(dep)
					}
				}
			}

			if unbaselinedSelf || expChangedSelf || expStaleChild {
				var pubImporters []WorkspaceModuleNode
				for _, dep := range rd.directImporters(pm.Module) {
					if !refUsesPrivateExport(rd, dep.Module, pm.Module) {
						pubImporters = append(pubImporters, dep)
					}
				}
				promoteDeps(pubImporters, expChangedSelf, res.OleanExportHash, func(b ModuleBaseline) map[string]string {
					return b.UpstreamExportHashes
				})
			}
			if unbaselinedSelf || privExpChangedSelf || privExpStaleChild {
				promoteDeps(refPrivateImporters(rd, pm.Module), privExpChangedSelf, privExp, func(b ModuleBaseline) map[string]string {
					return b.UpstreamExportHashes
				})
			}
			if unbaselinedSelf || axChangedSelf || axStaleDesc {
				promoteDeps(refTransitiveAxiomInspectors(rd, pm.Module), axChangedSelf, res.AxiomDigest, func(b ModuleBaseline) map[string]string {
					return b.UpstreamAxiomDigests
				})
			}
		}
	}

	if len(nodes) == 0 {
		return nil, nil
	}
	sortWorkspaceModuleNodes(nodes)
	files := make([]string, len(nodes))
	mods := make([]string, len(nodes))
	for i, n := range nodes {
		files[i] = n.AbsFile
		mods[i] = n.Module
	}
	return files, mods
}

func buildTestRevDepsFromHeaders(headers map[string]ParsedHeader, inspects map[string]bool) *WorkspaceReverseDeps {
	rev := make(map[string][]WorkspaceModuleNode)
	seen := make(map[string]map[string]bool)
	for mod, hdr := range headers {
		node := WorkspaceModuleNode{Module: mod, AbsFile: "/ws/" + mod + ".lean"}
		for _, imp := range hdr.Imports {
			if imp.Module == "" || imp.Module == mod {
				continue
			}
			mSeen := seen[imp.Module]
			if mSeen == nil {
				mSeen = make(map[string]bool)
				seen[imp.Module] = mSeen
			}
			if !mSeen[mod] {
				mSeen[mod] = true
				rev[imp.Module] = append(rev[imp.Module], node)
			}
		}
	}
	for k := range rev {
		sortWorkspaceModuleNodes(rev[k])
	}
	if inspects == nil {
		inspects = map[string]bool{}
	}
	return &WorkspaceReverseDeps{
		RevImporters:   rev,
		InspectsAxioms: inspects,
		Headers:        headers,
	}
}

func assertReverseDepsEquivalence(t *testing.T, label string, rd *WorkspaceReverseDeps, mods []string) {
	t.Helper()
	for _, c := range mods {
		for _, tgt := range mods {
			got := rd.usesPrivateExport(c, tgt)
			want := refUsesPrivateExport(rd, c, tgt)
			if got != want {
				t.Fatalf("%s: usesPrivateExport(%q, %q) = %v, want %v", label, c, tgt, got, want)
			}
		}
	}
	for _, r := range mods {
		gotPriv := rd.privateImporters(r)
		wantPriv := refPrivateImporters(rd, r)
		if !reflect.DeepEqual(gotPriv, wantPriv) {
			t.Fatalf("%s: privateImporters(%q) = %+v, want %+v", label, r, gotPriv, wantPriv)
		}
		gotAx := rd.transitiveAxiomInspectors(r)
		wantAx := refTransitiveAxiomInspectors(rd, r)
		if !reflect.DeepEqual(gotAx, wantAx) {
			t.Fatalf("%s: transitiveAxiomInspectors(%q) = %+v, want %+v", label, r, gotAx, wantAx)
		}
	}
}

func TestWorkspaceReverseDepsTrickyGraphsEquivalence(t *testing.T) {
	t.Run("module_and_non_module_mixed_diamond", func(t *testing.T) {
		headers := map[string]ParsedHeader{
			"T": {IsModule: true},
			// Plain module mid -> public import T
			"PubMid": {IsModule: true, Imports: []leanlex.ImportSpec{
				{Module: "T", IsExported: true, ImportAll: false},
			}},
			// Private-import-all module mid -> import all T
			"PrivMid": {IsModule: true, Imports: []leanlex.ImportSpec{
				{Module: "T", IsExported: false, ImportAll: true},
			}},
			// Non-module mid importing T without import all flag
			"NonModMid": {IsModule: false, Imports: []leanlex.ImportSpec{
				{Module: "T", IsExported: true, ImportAll: false},
			}},
			// Module consumer with BOTH plain direct import of T AND indirect import all via PrivMid
			"DiamondConsumer": {IsModule: true, Imports: []leanlex.ImportSpec{
				{Module: "T", IsExported: true, ImportAll: false},
				{Module: "PrivMid", IsExported: false, ImportAll: true},
			}},
			// Module consumer importing NonModMid via import all; NonModMid has ImportAll=false to T,
			// so computeImportAccess keeps ImportAll=false for T because rootHeader.IsModule is true.
			"ModViaNonMod": {IsModule: true, Imports: []leanlex.ImportSpec{
				{Module: "NonModMid", IsExported: true, ImportAll: true},
			}},
			// Non-module consumer reaching T through plain module PubMid -> sees private T.
			"NonModConsumer": {IsModule: false, Imports: []leanlex.ImportSpec{
				{Module: "PubMid", IsExported: false, ImportAll: false},
			}},
			// Duplicate imports where second edge has ImportAll=true.
			"DupImp": {IsModule: true, Imports: []leanlex.ImportSpec{
				{Module: "T", IsExported: true, ImportAll: false},
				{Module: "T", IsExported: false, ImportAll: true},
			}},
			// Path broken by missing intermediate header.
			"ViaMissing": {IsModule: true, Imports: []leanlex.ImportSpec{
				{Module: "MissingMid", IsExported: true, ImportAll: true},
			}},
		}
		rd := buildTestRevDepsFromHeaders(headers, map[string]bool{
			"DiamondConsumer": true,
			"NonModConsumer":  true,
		})
		mods := []string{"T", "PubMid", "PrivMid", "NonModMid", "DiamondConsumer", "ModViaNonMod", "NonModConsumer", "DupImp", "ViaMissing", "MissingMid", "Absent"}
		assertReverseDepsEquivalence(t, "mixed_diamond", rd, mods)

		if !rd.usesPrivateExport("DiamondConsumer", "T") {
			t.Fatal("expected DiamondConsumer to use private export of T via PrivMid")
		}
		if rd.usesPrivateExport("ModViaNonMod", "T") {
			t.Fatal("expected ModViaNonMod NOT to use private export of T through non-import-all edge")
		}
		if !rd.usesPrivateExport("NonModConsumer", "T") {
			t.Fatal("expected non-module consumer to use private export of T transitively")
		}
		if !rd.usesPrivateExport("DupImp", "T") {
			t.Fatal("expected duplicate import with one ImportAll edge to use private export of T")
		}
	})

	t.Run("cycles_and_self_imports", func(t *testing.T) {
		headers := map[string]ParsedHeader{
			"A": {IsModule: true, Imports: []leanlex.ImportSpec{
				{Module: "B", ImportAll: true, IsExported: true},
				{Module: "A", ImportAll: true, IsExported: true},
			}},
			"B": {IsModule: true, Imports: []leanlex.ImportSpec{
				{Module: "C", ImportAll: true, IsExported: true},
			}},
			"C": {IsModule: true, Imports: []leanlex.ImportSpec{
				{Module: "A", ImportAll: false, IsExported: true},
			}},
			"D": {IsModule: false, Imports: []leanlex.ImportSpec{
				{Module: "C", ImportAll: false, IsExported: true},
			}},
			"SelfPlain": {IsModule: true, Imports: []leanlex.ImportSpec{
				{Module: "SelfPlain", ImportAll: false, IsExported: true},
			}},
		}
		rd := buildTestRevDepsFromHeaders(headers, map[string]bool{"C": true, "D": true})
		mods := []string{"A", "B", "C", "D", "SelfPlain"}
		assertReverseDepsEquivalence(t, "cycles_self", rd, mods)
	})

	t.Run("mismatched_rev_importers_and_duplicate_absfiles_fallback", func(t *testing.T) {
		headers := map[string]ParsedHeader{
			"T": {IsModule: true},
			"M": {IsModule: true, Imports: []leanlex.ImportSpec{{Module: "T", ImportAll: true}}},
			"C": {IsModule: true, Imports: []leanlex.ImportSpec{{Module: "M", ImportAll: true}}},
			"N": {IsModule: false, Imports: []leanlex.ImportSpec{{Module: "T", ImportAll: false}}},
		}
		// Deliberately omit edge M->C from RevImporters, add an extra RevImporters edge,
		// and repeat N with two different AbsFiles to exercise the fallback path.
		rd := &WorkspaceReverseDeps{
			Headers: headers,
			RevImporters: map[string][]WorkspaceModuleNode{
				"T": {
					{Module: "M", AbsFile: "/ws/M.lean"},
					{Module: "N", AbsFile: "/ws/N1.lean"},
					{Module: "N", AbsFile: "/ws/N2.lean"},
					{Module: "Ghost", AbsFile: "/ws/Ghost.lean"},
				},
				"Ghost": {
					{Module: "C", AbsFile: "/ws/C.lean"},
				},
			},
			InspectsAxioms: map[string]bool{"C": true, "N": true},
		}
		mods := []string{"T", "M", "C", "N", "Ghost", "Missing"}
		assertReverseDepsEquivalence(t, "mismatched_fallback", rd, mods)

		plan := &CheckPlan{Levels: [][]PlannedModule{{{Module: "T", AbsFile: "/ws/T.lean", IsTarget: true}}}}
		wave := map[string]ResolvedModuleArtifact{
			"T": {Module: "T", IsModule: true, OleanExportHash: "pub-new", PrivateExportHash: "priv-new", AxiomDigest: "ax-new"},
		}
		pre := map[string]ModuleBaseline{
			"T": {OleanExportHash: "pub-old", PrivateExportHash: "priv-old", AxiomDigest: "ax-old"},
		}
		gotFiles, gotMods, err := NextRippleTargets(plan, pre, wave, &rd, map[string]bool{})
		if err != nil {
			t.Fatalf("NextRippleTargets error: %v", err)
		}
		wantFiles, wantMods := refNextRippleTargets(plan, pre, wave, rd, map[string]bool{})
		if !reflect.DeepEqual(gotFiles, wantFiles) || !reflect.DeepEqual(gotMods, wantMods) {
			t.Fatalf("NextRippleTargets mismatch:\ngot  files=%v mods=%v\nwant files=%v mods=%v", gotFiles, gotMods, wantFiles, wantMods)
		}
	})

	t.Run("nil_and_empty_inputs_and_lazy_revdeps", func(t *testing.T) {
		var nilRD *WorkspaceReverseDeps
		if nilRD.usesPrivateExport("A", "B") {
			t.Fatal("nil usesPrivateExport should be false")
		}
		if len(nilRD.privateImporters("A")) != 0 {
			t.Fatal("nil privateImporters should be empty")
		}
		if len(nilRD.transitiveAxiomInspectors("A")) != 0 {
			t.Fatal("nil transitiveAxiomInspectors should be empty")
		}

		// When nothing changed, NextRippleTargets must not trigger buildWorkspaceReverseDeps.
		plan := &CheckPlan{
			Layout: &ProjectLayout{ProjectRoot: "/nonexistent/should/not/be/scanned", PackageName: "Pkg"},
			Levels: [][]PlannedModule{{{Module: "A", AbsFile: "/ws/A.lean", IsTarget: true}}},
		}
		pre := map[string]ModuleBaseline{
			"A": {OleanExportHash: "pub1", PrivateExportHash: "priv1", AxiomDigest: "ax1"},
			"B": {
				OleanExportHash:      "pubB",
				UpstreamExportHashes: map[string]string{"A": "pub1"},
				UpstreamAxiomDigests: map[string]string{"A": "ax1"},
			},
		}
		wave := map[string]ResolvedModuleArtifact{
			"A": {Module: "A", IsModule: true, OleanExportHash: "pub1", PrivateExportHash: "priv1", AxiomDigest: "ax1"},
		}
		var revPtr *WorkspaceReverseDeps
		files, mods, err := NextRippleTargets(plan, pre, wave, &revPtr, nil)
		if err != nil {
			t.Fatalf("unexpected error: %v", err)
		}
		if len(files) != 0 || len(mods) != 0 {
			t.Fatalf("expected no ripple targets, got %v %v", files, mods)
		}
		if revPtr != nil {
			t.Fatal("expected revDepsPtr to stay nil when no ripple conditions fired")
		}
	})

	t.Run("multi_wave_reuse_and_stale_child_baseline", func(t *testing.T) {
		headers := map[string]ParsedHeader{
			"Base":    {IsModule: true},
			"PubUser": {IsModule: true, Imports: []leanlex.ImportSpec{{Module: "Base", IsExported: true}}},
			"PrivMid": {IsModule: true, Imports: []leanlex.ImportSpec{{Module: "Base", ImportAll: true}}},
			"PrivEnd": {IsModule: true, Imports: []leanlex.ImportSpec{{Module: "PrivMid", ImportAll: true}}},
			"AxLeaf":  {IsModule: true, Imports: []leanlex.ImportSpec{{Module: "PubUser", IsExported: true}}},
		}
		rd := buildTestRevDepsFromHeaders(headers, map[string]bool{"AxLeaf": true})

		// Base's own baseline matches current hashes, but PrivEnd has a stale private hash and AxLeaf has a stale axiom digest.
		pre := map[string]ModuleBaseline{
			"Base": {OleanExportHash: "pub1", PrivateExportHash: "priv1", AxiomDigest: "ax1"},
			"PubUser": {
				OleanExportHash:      "pubU",
				UpstreamExportHashes: map[string]string{"Base": "pub1"},
			},
			"PrivMid": {
				OleanExportHash:      "pubM",
				PrivateExportHash:    "privM",
				PrivateExportDeps:    map[string]bool{"Base": true},
				UpstreamExportHashes: map[string]string{"Base": "priv1"},
			},
			"PrivEnd": {
				OleanExportHash:      "pubE",
				PrivateExportDeps:    map[string]bool{"Base": true},
				UpstreamExportHashes: map[string]string{"Base": "priv0-stale"},
			},
			"AxLeaf": {
				OleanExportHash:      "pubL",
				UpstreamAxiomDigests: map[string]string{"Base": "ax0-stale"},
			},
		}
		plan := &CheckPlan{Levels: [][]PlannedModule{{{Module: "Base", AbsFile: "/ws/Base.lean", IsTarget: true}}}}
		wave1 := map[string]ResolvedModuleArtifact{
			"Base": {Module: "Base", IsModule: true, OleanExportHash: "pub1", PrivateExportHash: "priv1", AxiomDigest: "ax1"},
		}
		promoted := map[string]bool{}
		gotFiles1, gotMods1, err := NextRippleTargets(plan, pre, wave1, &rd, promoted)
		if err != nil {
			t.Fatalf("wave1 error: %v", err)
		}
		wantFiles1, wantMods1 := refNextRippleTargets(plan, pre, wave1, rd, promoted)
		if !reflect.DeepEqual(gotFiles1, wantFiles1) || !reflect.DeepEqual(gotMods1, wantMods1) {
			t.Fatalf("wave1 mismatch: got %v/%v, want %v/%v", gotFiles1, gotMods1, wantFiles1, wantMods1)
		}
		if !reflect.DeepEqual(gotMods1, []string{"AxLeaf", "PrivEnd"}) {
			t.Fatalf("expected stale children [AxLeaf PrivEnd], got %v", gotMods1)
		}

		// Wave 2 reuses the same rd with alreadyPromoted populated.
		for _, m := range gotMods1 {
			promoted[m] = true
		}
		plan2 := &CheckPlan{Levels: [][]PlannedModule{{{Module: "PrivMid", AbsFile: "/ws/PrivMid.lean", IsTarget: false}}}}
		wave2 := map[string]ResolvedModuleArtifact{
			"PrivMid": {Module: "PrivMid", IsModule: true, OleanExportHash: "pubM-new", PrivateExportHash: "privM-new", AxiomDigest: "axM"},
		}
		gotFiles2, gotMods2, err := NextRippleTargets(plan2, pre, wave2, &rd, promoted)
		if err != nil {
			t.Fatalf("wave2 error: %v", err)
		}
		wantFiles2, wantMods2 := refNextRippleTargets(plan2, pre, wave2, rd, promoted)
		if !reflect.DeepEqual(gotFiles2, wantFiles2) || !reflect.DeepEqual(gotMods2, wantMods2) {
			t.Fatalf("wave2 mismatch: got %v/%v, want %v/%v", gotFiles2, gotMods2, wantFiles2, wantMods2)
		}
	})
}

func TestNextRippleTargetsRandomizedEquivalence(t *testing.T) {
	rng := rand.New(rand.NewSource(42))

	for trial := 0; trial < 200; trial++ {
		n := 2 + rng.Intn(28)
		allowCycles := trial%3 == 0
		moduleProb := []float64{0.0, 0.3, 0.7, 1.0}[trial%4]
		importAllProb := []float64{0.0, 0.2, 0.5, 1.0}[(trial/4)%4]
		mismatchedRev := trial%11 == 0

		modNames := make([]string, n)
		for i := 0; i < n; i++ {
			modNames[i] = fmt.Sprintf("M%02d", i)
		}

		headers := make(map[string]ParsedHeader, n)
		inspects := make(map[string]bool)
		for i := 0; i < n; i++ {
			// Occasionally omit a header to test missing-header behavior.
			if trial%7 == 0 && i == n/2 {
				continue
			}
			isMod := rng.Float64() < moduleProb
			edgeCount := rng.Intn(5)
			var imps []leanlex.ImportSpec
			for e := 0; e < edgeCount; e++ {
				var target string
				if rng.Float64() < 0.08 {
					target = "External.Dep"
				} else if allowCycles {
					target = modNames[rng.Intn(n)]
				} else if i > 0 {
					target = modNames[rng.Intn(i)]
				} else {
					continue
				}
				imps = append(imps, leanlex.ImportSpec{
					Module:     target,
					ImportAll:  rng.Float64() < importAllProb,
					IsExported: rng.Float64() < 0.6,
					IsMeta:     rng.Float64() < 0.2,
				})
			}
			headers[modNames[i]] = ParsedHeader{IsModule: isMod, Imports: imps}
			if rng.Float64() < 0.15 {
				inspects[modNames[i]] = true
			}
		}

		rd := buildTestRevDepsFromHeaders(headers, inspects)
		if mismatchedRev && n >= 3 {
			// Perturb RevImporters to exercise non-fast fallback path.
			delete(rd.RevImporters, modNames[0])
			rd.RevImporters[modNames[1]] = append(rd.RevImporters[modNames[1]],
				WorkspaceModuleNode{Module: modNames[n-1], AbsFile: "/ws/alt_" + modNames[n-1] + ".lean"},
			)
		}

		assertReverseDepsEquivalence(t, fmt.Sprintf("trial_%d", trial), rd, modNames)

		// Build randomized preBaseline, plan, waveResolved, alreadyPromoted.
		preBaseline := make(map[string]ModuleBaseline)
		for i := 0; i < n; i++ {
			if rng.Float64() < 0.2 {
				continue // unbaselined module
			}
			m := modNames[i]
			upExp := make(map[string]string)
			privDeps := make(map[string]bool)
			upAx := make(map[string]string)
			for j := 0; j < n; j++ {
				if j == i {
					continue
				}
				if rng.Float64() < 0.2 {
					d := modNames[j]
					isPriv := rng.Float64() < 0.5
					if isPriv {
						privDeps[d] = true
						if rng.Float64() < 0.5 {
							upExp[d] = "priv-v1-" + d
						} else {
							upExp[d] = "priv-v2-" + d
						}
					} else {
						if rng.Float64() < 0.5 {
							upExp[d] = "pub-v1-" + d
						} else {
							upExp[d] = "pub-v2-" + d
						}
					}
				}
				if inspects[m] && rng.Float64() < 0.3 {
					d := modNames[j]
					if rng.Float64() < 0.5 {
						upAx[d] = "ax-v1-" + d
					} else {
						upAx[d] = "ax-v2-" + d
					}
				}
			}
			preBaseline[m] = ModuleBaseline{
				OleanExportHash:      "pub-v1-" + m,
				PrivateExportHash:    "priv-v1-" + m,
				AxiomDigest:          "ax-v1-" + m,
				PrivateExportDeps:    privDeps,
				UpstreamExportHashes: upExp,
				UpstreamAxiomDigests: upAx,
			}
		}

		var levels [][]PlannedModule
		waveResolved := make(map[string]ResolvedModuleArtifact)
		alreadyPromoted := make(map[string]bool)
		var curLvl []PlannedModule
		for i := 0; i < n; i++ {
			m := modNames[i]
			if rng.Float64() < 0.15 {
				alreadyPromoted[m] = true
			}
			pm := PlannedModule{
				Module:   m,
				AbsFile:  "/ws/" + m + ".lean",
				Header:   headers[m],
				IsTarget: rng.Float64() < 0.5,
			}
			curLvl = append(curLvl, pm)
			if len(curLvl) >= 4 {
				levels = append(levels, curLvl)
				curLvl = nil
			}
			if rng.Float64() < 0.35 {
				pubH := "pub-v1-" + m
				if rng.Float64() < 0.4 {
					pubH = "pub-v2-" + m
				} else if rng.Float64() < 0.1 {
					pubH = ""
				}
				privH := "priv-v1-" + m
				if rng.Float64() < 0.4 {
					privH = "priv-v2-" + m
				} else if rng.Float64() < 0.1 {
					privH = ""
				}
				axH := "ax-v1-" + m
				if rng.Float64() < 0.3 {
					axH = "ax-v2-" + m
				} else if rng.Float64() < 0.1 {
					axH = ""
				}
				waveResolved[m] = ResolvedModuleArtifact{
					Module:            m,
					IsModule:          headers[m].IsModule,
					OleanExportHash:   pubH,
					PrivateExportHash: privH,
					AxiomDigest:       axH,
				}
			}
		}
		if len(curLvl) > 0 {
			levels = append(levels, curLvl)
		}

		plan := &CheckPlan{Levels: levels}
		gotFiles, gotMods, err := NextRippleTargets(plan, preBaseline, waveResolved, &rd, alreadyPromoted)
		if err != nil {
			t.Fatalf("trial %d: NextRippleTargets error: %v", trial, err)
		}
		wantFiles, wantMods := refNextRippleTargets(plan, preBaseline, waveResolved, rd, alreadyPromoted)
		if !reflect.DeepEqual(gotFiles, wantFiles) || !reflect.DeepEqual(gotMods, wantMods) {
			t.Fatalf("trial %d: NextRippleTargets mismatch:\ngot  files=%v mods=%v\nwant files=%v mods=%v",
				trial, gotFiles, gotMods, wantFiles, wantMods)
		}
	}
}

// buildSyntheticBaselinePlan levels a map of headers using levelModuleGraph so
// TransitiveDeps and PrivateExportDeps match PlanCheck exactly.
func buildSyntheticBaselinePlan(t *testing.T, overlayRoot string, headers map[string]ParsedHeader) (*ProjectLayout, *CheckPlan, map[string]bool, map[string]ResolvedModuleArtifact) {
	t.Helper()
	nodes := make(map[string]*PlannedModule, len(headers))
	for mod, hdr := range headers {
		seen := make(map[string]bool)
		var localDeps []string
		for _, imp := range hdr.Imports {
			if _, ok := headers[imp.Module]; ok && !seen[imp.Module] {
				seen[imp.Module] = true
				localDeps = append(localDeps, imp.Module)
			}
		}
		nodes[mod] = &PlannedModule{
			Module:      mod,
			AbsFile:     "/ws/" + mod + ".lean",
			Header:      hdr,
			LocalDeps:   localDeps,
			HasAnalysis: true,
		}
	}
	levelNames, err := levelModuleGraph(nodes)
	if err != nil {
		t.Fatalf("levelModuleGraph: %v", err)
	}
	plan := &CheckPlan{
		Layout: &ProjectLayout{OverlayRoot: OverlayDir(overlayRoot)},
		Levels: make([][]PlannedModule, len(levelNames)),
	}
	okMods := make(map[string]bool, len(nodes))
	resolved := make(map[string]ResolvedModuleArtifact, len(nodes))
	for lv, names := range levelNames {
		plan.Levels[lv] = make([]PlannedModule, 0, len(names))
		for _, mod := range names {
			pm := nodes[mod]
			plan.Levels[lv] = append(plan.Levels[lv], *pm)
			okMods[mod] = true
			pub := "pub-" + mod
			priv := pub
			if pm.Header.IsModule {
				priv = "priv-" + mod
			}
			resolved[mod] = ResolvedModuleArtifact{
				Module:            mod,
				IsModule:          pm.Header.IsModule,
				OleanExportHash:   pub,
				PrivateExportHash: priv,
				AxiomDigest:       "ax-" + mod,
			}
		}
	}
	return plan.Layout, plan, okMods, resolved
}

func TestBaselineStoreMinimalFrontierAndCache(t *testing.T) {
	t.Run("non_module_diamond_and_chain_records_only_direct_deps_and_ripples", func(t *testing.T) {
		headers := map[string]ParsedHeader{
			"A": {IsModule: false},
			"B": {IsModule: false, Imports: []leanlex.ImportSpec{{Module: "A"}}},
			"C": {IsModule: false, Imports: []leanlex.ImportSpec{{Module: "A"}}},
			"D": {IsModule: false, Imports: []leanlex.ImportSpec{{Module: "B"}, {Module: "C"}}},
			"E": {IsModule: false, Imports: []leanlex.ImportSpec{{Module: "D"}}},
		}
		ov := t.TempDir()
		layout, plan, okMods, resolved := buildSyntheticBaselinePlan(t, ov, headers)
		bs := NewBaselineStore()
		bs.Update(layout, plan, okMods, resolved)

		loaded := bs.Load(layout)
		if got := loaded["E"].UpstreamExportHashes; !reflect.DeepEqual(got, map[string]string{"D": "pub-D"}) {
			t.Fatalf("E UpstreamExportHashes = %v, want only direct dep D", got)
		}
		if got := loaded["E"].PrivateExportDeps; !reflect.DeepEqual(got, map[string]bool{"D": true}) {
			t.Fatalf("E PrivateExportDeps = %v, want only direct dep D", got)
		}
		if got := loaded["D"].UpstreamExportHashes; !reflect.DeepEqual(got, map[string]string{"B": "pub-B", "C": "pub-C"}) {
			t.Fatalf("D UpstreamExportHashes = %v, want {B, C}", got)
		}

		// Warm unchanged check of A must not ripple.
		rd := buildTestRevDepsFromHeaders(headers, nil)
		planA := &CheckPlan{Levels: [][]PlannedModule{{{Module: "A", AbsFile: "/ws/A.lean", IsTarget: true}}}}
		_, mods0, err := NextRippleTargets(planA, loaded, map[string]ResolvedModuleArtifact{"A": resolved["A"]}, &rd, map[string]bool{})
		if err != nil || len(mods0) != 0 {
			t.Fatalf("unchanged A rippled %v (err=%v)", mods0, err)
		}

		// Editing A ripples the entire downstream diamond {B, C, D, E}.
		editedA := resolved["A"]
		editedA.OleanExportHash = "pub-A-v2"
		editedA.PrivateExportHash = "pub-A-v2"
		_, mods1, err := NextRippleTargets(planA, loaded, map[string]ResolvedModuleArtifact{"A": editedA}, &rd, map[string]bool{})
		if err != nil || !reflect.DeepEqual(mods1, []string{"B", "C", "D", "E"}) {
			t.Fatalf("edited A rippled %v (err=%v), want [B C D E]", mods1, err)
		}

		// Updating only A (--skip-revdeps) leaves B/C stale against A; next check of A still ripples {B, C, D, E}.
		bs.Update(layout, planA, map[string]bool{"A": true}, map[string]ResolvedModuleArtifact{"A": editedA})
		loadedAfterSkip := bs.Load(layout)
		_, mods2, err := NextRippleTargets(planA, loadedAfterSkip, map[string]ResolvedModuleArtifact{"A": editedA}, &rd, map[string]bool{})
		if err != nil || !reflect.DeepEqual(mods2, []string{"B", "C", "D", "E"}) {
			t.Fatalf("stale-after-skip A rippled %v (err=%v), want [B C D E]", mods2, err)
		}
	})

	t.Run("module_import_all_chain_records_only_direct_deps", func(t *testing.T) {
		headers := map[string]ParsedHeader{
			"A": {IsModule: true},
			"B": {IsModule: true, Imports: []leanlex.ImportSpec{{Module: "A", ImportAll: true, IsExported: true}}},
			"C": {IsModule: true, Imports: []leanlex.ImportSpec{{Module: "B", ImportAll: true, IsExported: true}}},
		}
		ov := t.TempDir()
		layout, plan, okMods, resolved := buildSyntheticBaselinePlan(t, ov, headers)
		bs := NewBaselineStore()
		bs.Update(layout, plan, okMods, resolved)

		loaded := bs.Load(layout)
		if got := loaded["C"].UpstreamExportHashes; !reflect.DeepEqual(got, map[string]string{"B": "priv-B"}) {
			t.Fatalf("C UpstreamExportHashes = %v, want {B: priv-B}", got)
		}
		if got := loaded["C"].PrivateExportDeps; !reflect.DeepEqual(got, map[string]bool{"B": true}) {
			t.Fatalf("C PrivateExportDeps = %v, want {B: true}", got)
		}

		// Private-only change on A ripples both B and C.
		rd := buildTestRevDepsFromHeaders(headers, nil)
		planA := &CheckPlan{Levels: [][]PlannedModule{{{Module: "A", AbsFile: "/ws/A.lean", IsTarget: true}}}}
		editedA := resolved["A"]
		editedA.PrivateExportHash = "priv-A-v2"
		_, mods, err := NextRippleTargets(planA, loaded, map[string]ResolvedModuleArtifact{"A": editedA}, &rd, map[string]bool{})
		if err != nil || !reflect.DeepEqual(mods, []string{"B", "C"}) {
			t.Fatalf("private edit on A rippled %v (err=%v), want [B C]", mods, err)
		}
	})

	t.Run("mixed_module_non_module_preserves_uncovered_private_deps", func(t *testing.T) {
		// Case 1: A (module) <- public import - B (module) <- import - C (non-module).
		// B does not observe A's private export, so C must keep A in its baseline.
		// Case 2: P (non-module) <- private/meta import - M (module) <- import - U (non-module) <- import - V (non-module).
		// M has a non-exported import of P, so U's OleanExportHash may not hash P; both U and V must keep P.
		headers := map[string]ParsedHeader{
			"A": {IsModule: true},
			"B": {IsModule: true, Imports: []leanlex.ImportSpec{{Module: "A", IsExported: true}}},
			"C": {IsModule: false, Imports: []leanlex.ImportSpec{{Module: "B"}}},

			"P": {IsModule: false},
			"M": {IsModule: true, Imports: []leanlex.ImportSpec{{Module: "P", IsExported: false, IsMeta: true}}},
			"U": {IsModule: false, Imports: []leanlex.ImportSpec{{Module: "M"}}},
			"V": {IsModule: false, Imports: []leanlex.ImportSpec{{Module: "U"}}},
		}
		ov := t.TempDir()
		layout, plan, okMods, resolved := buildSyntheticBaselinePlan(t, ov, headers)
		bs := NewBaselineStore()
		bs.Update(layout, plan, okMods, resolved)

		loaded := bs.Load(layout)
		if got := loaded["C"].UpstreamExportHashes; !reflect.DeepEqual(got, map[string]string{"A": "priv-A", "B": "priv-B"}) {
			t.Fatalf("C UpstreamExportHashes = %v, want {A: priv-A, B: priv-B}", got)
		}
		if !loaded["C"].PrivateExportDeps["A"] || !loaded["C"].PrivateExportDeps["B"] {
			t.Fatalf("C PrivateExportDeps = %v, want A and B", loaded["C"].PrivateExportDeps)
		}
		if got := loaded["V"].UpstreamExportHashes; got["P"] != "pub-P" || got["U"] != "pub-U" {
			t.Fatalf("V UpstreamExportHashes = %v, want P and U preserved across private module import", got)
		}

		// After A's private hash changes under --skip-revdeps, next check of A still detects C is stale!
		rd := buildTestRevDepsFromHeaders(headers, nil)
		planA := &CheckPlan{Levels: [][]PlannedModule{{{Module: "A", AbsFile: "/ws/A.lean", IsTarget: true}}}}
		editedA := resolved["A"]
		editedA.PrivateExportHash = "priv-A-v2"
		bs.Update(layout, planA, map[string]bool{"A": true}, map[string]ResolvedModuleArtifact{"A": editedA})
		loaded2 := bs.Load(layout)
		_, mods, err := NextRippleTargets(planA, loaded2, map[string]ResolvedModuleArtifact{"A": editedA}, &rd, map[string]bool{})
		if err != nil || !reflect.DeepEqual(mods, []string{"C"}) {
			t.Fatalf("stale mixed private dep rippled %v (err=%v), want [C]", mods, err)
		}
	})

	t.Run("noop_update_skips_write_and_external_write_invalidates_cache", func(t *testing.T) {
		headers := map[string]ParsedHeader{
			"A": {IsModule: false},
			"B": {IsModule: false, Imports: []leanlex.ImportSpec{{Module: "A"}}},
		}
		ov := t.TempDir()
		layout, plan, okMods, resolved := buildSyntheticBaselinePlan(t, ov, headers)
		bs := NewBaselineStore()
		bs.Update(layout, plan, okMods, resolved)

		p := filepath.Join(ov, "last_hashes.json")
		past := time.Now().Add(-5 * time.Second)
		if err := os.Chtimes(p, past, past); err != nil {
			t.Fatalf("chtimes: %v", err)
		}
		beforeSt, err := os.Stat(p)
		if err != nil {
			t.Fatalf("stat before: %v", err)
		}

		// Load then identical Update must not rewrite last_hashes.json or mutate preBaseline.
		pre := bs.Load(layout)
		bs.Update(layout, plan, okMods, resolved)
		afterSt, err := os.Stat(p)
		if err != nil {
			t.Fatalf("stat after: %v", err)
		}
		if !afterSt.ModTime().Equal(beforeSt.ModTime()) {
			t.Fatalf("expected no-op Update to skip writing last_hashes.json (mtime changed %v -> %v)", beforeSt.ModTime(), afterSt.ModTime())
		}

		// Simulate a concurrent process adding Other.Mod on disk.
		onDisk := bs.readFile(ov)
		onDisk["Other.Mod"] = ModuleBaseline{OleanExportHash: "pub-other"}
		if err := fsutil.WriteJSONAtomic(p, onDisk); err != nil {
			t.Fatalf("external write: %v", err)
		}

		// Update B with a new hash; must reload external Other.Mod and leave pre untouched.
		resolved2 := map[string]ResolvedModuleArtifact{
			"A": resolved["A"],
			"B": {Module: "B", OleanExportHash: "pub-B-v2", PrivateExportHash: "pub-B-v2", AxiomDigest: "ax-B"},
		}
		bs.Update(layout, plan, map[string]bool{"B": true}, resolved2)
		if pre["B"].OleanExportHash != "pub-B" {
			t.Fatalf("Update mutated previously loaded preBaseline map: got %q, want pub-B", pre["B"].OleanExportHash)
		}
		merged := bs.Load(layout)
		if merged["Other.Mod"].OleanExportHash != "pub-other" {
			t.Fatalf("Update clobbered concurrent external entry: %+v", merged["Other.Mod"])
		}
		if merged["B"].OleanExportHash != "pub-B-v2" {
			t.Fatalf("Update did not persist new B hash: %+v", merged["B"])
		}
	})

	t.Run("legacy_bloated_baseline_is_compacted_and_deep_chain_stays_linear", func(t *testing.T) {
		const n = 500
		headers := make(map[string]ParsedHeader, n)
		for i := 0; i < n; i++ {
			mod := fmt.Sprintf("Demo.M%04d", i)
			var imps []leanlex.ImportSpec
			if i >= 1 {
				imps = append(imps, leanlex.ImportSpec{Module: fmt.Sprintf("Demo.M%04d", i-1)})
			}
			if i >= 2 {
				imps = append(imps, leanlex.ImportSpec{Module: fmt.Sprintf("Demo.M%04d", i-2)})
			}
			headers[mod] = ParsedHeader{IsModule: false, Imports: imps}
		}
		ov := t.TempDir()
		layout, plan, okMods, resolved := buildSyntheticBaselinePlan(t, ov, headers)

		// Seed a legacy bloated entry for the last module.
		legacy := map[string]ModuleBaseline{
			"Demo.M0499": {
				OleanExportHash:      "pub-Demo.M0499",
				PrivateExportHash:    "pub-Demo.M0499",
				AxiomDigest:          "ax-Demo.M0499",
				PrivateExportDeps:    map[string]bool{"Demo.M0000": true, "Demo.M0498": true, "Demo.M0497": true},
				UpstreamExportHashes: map[string]string{"Demo.M0000": "pub-Demo.M0000", "Demo.M0498": "pub-Demo.M0498", "Demo.M0497": "pub-Demo.M0497"},
			},
		}
		rawLegacy, _ := json.Marshal(legacy)
		if err := os.WriteFile(filepath.Join(ov, "last_hashes.json"), rawLegacy, 0o644); err != nil {
			t.Fatalf("write legacy: %v", err)
		}

		bs := NewBaselineStore()
		bs.Update(layout, plan, okMods, resolved)
		st, err := os.Stat(filepath.Join(ov, "last_hashes.json"))
		if err != nil {
			t.Fatalf("stat compacted: %v", err)
		}
		if st.Size() > 512*1024 {
			t.Fatalf("expected 500-module last_hashes.json <= 512 KiB, got %d bytes", st.Size())
		}
		loaded := bs.Load(layout)
		if len(loaded["Demo.M0499"].UpstreamExportHashes) != 2 {
			t.Fatalf("expected legacy bloated entry to compact to 2 direct deps, got %d", len(loaded["Demo.M0499"].UpstreamExportHashes))
		}
	})

	t.Run("synthetic_partial_plan_retains_private_deps_safely", func(t *testing.T) {
		ov := t.TempDir()
		layout := &ProjectLayout{OverlayRoot: OverlayDir(ov)}
		plan := &CheckPlan{
			Layout: layout,
			Levels: [][]PlannedModule{{
				{
					Module:            "Synth.Leaf",
					Header:            ParsedHeader{IsModule: false},
					PrivateExportDeps: map[string]bool{"Synth.Root": true},
					HasAnalysis:       true,
				},
			}},
		}
		resolved := map[string]ResolvedModuleArtifact{
			"Synth.Root": {Module: "Synth.Root", OleanExportHash: "pub-root", PrivateExportHash: "priv-root"},
			"Synth.Leaf": {Module: "Synth.Leaf", OleanExportHash: "pub-leaf", PrivateExportHash: "pub-leaf", AxiomDigest: "ax-leaf"},
		}
		bs := NewBaselineStore()
		bs.Update(layout, plan, map[string]bool{"Synth.Leaf": true}, resolved)
		loaded := bs.Load(layout)
		if got := loaded["Synth.Leaf"].UpstreamExportHashes; !reflect.DeepEqual(got, map[string]string{"Synth.Root": "priv-root"}) {
			t.Fatalf("synthetic partial plan lost private dep: %v", got)
		}
	})
}
