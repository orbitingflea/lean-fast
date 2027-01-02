package workspace

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"math/rand"
	"os"
	"path/filepath"
	"reflect"
	"sync"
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

func refTransitiveProofPrinters(w *WorkspaceReverseDeps, rootMod string) []WorkspaceModuleNode {
	return refTransitiveMatchingImporters(w, rootMod, func(cur WorkspaceModuleNode) bool {
		return w.PrintsProofs[cur.Module]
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
			srcHash := effectiveSourceHash(&pm, res)
			srcChangedSelf := hasPrev && prev.SourceHash != srcHash
			srcUpgradeSelf := hasPrev && prev.SourceHash == "" && srcHash != ""

			expStaleChild := false
			privExpStaleChild := false
			axStaleDesc := false
			srcStaleDesc := false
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
				if !srcStaleDesc {
					if oldSrc := bMod.UpstreamSourceHashes[pm.Module]; oldSrc != "" && oldSrc != srcHash {
						srcStaleDesc = true
					}
				}
				if expStaleChild && privExpStaleChild && axStaleDesc && srcStaleDesc {
					break
				}
			}

			if !unbaselinedSelf && !expChangedSelf && !expStaleChild && !privExpChangedSelf && !privExpStaleChild && !axChangedSelf && !axStaleDesc && !srcUpgradeSelf && !srcStaleDesc {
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
			if unbaselinedSelf || srcUpgradeSelf || srcStaleDesc {
				promoteDeps(refTransitiveProofPrinters(rd, pm.Module), srcChangedSelf, srcHash, func(b ModuleBaseline) map[string]string {
					return b.UpstreamSourceHashes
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
		gotFiles, gotMods, err := NextRippleTargets(plan, pre, wave, &rd, map[string]bool{}, nil)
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
		files, mods, err := NextRippleTargets(plan, pre, wave, &revPtr, nil, nil)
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
		gotFiles1, gotMods1, err := NextRippleTargets(plan, pre, wave1, &rd, promoted, nil)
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
		gotFiles2, gotMods2, err := NextRippleTargets(plan2, pre, wave2, &rd, promoted, nil)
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
		prints := make(map[string]bool)
		for i := 0; i < n; i++ {
			if rng.Float64() < 0.2 {
				prints[modNames[i]] = true
			}
		}
		rd.PrintsProofs = prints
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
			upSrc := make(map[string]string)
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
				if prints[m] && rng.Float64() < 0.3 {
					d := modNames[j]
					if rng.Float64() < 0.5 {
						upSrc[d] = "src-v1-" + d
					} else {
						upSrc[d] = "src-v2-" + d
					}
				}
			}
			preBaseline[m] = ModuleBaseline{
				OleanExportHash:      "pub-v1-" + m,
				PrivateExportHash:    "priv-v1-" + m,
				AxiomDigest:          "ax-v1-" + m,
				SourceHash:           "src-v1-" + m,
				PrivateExportDeps:    privDeps,
				UpstreamExportHashes: upExp,
				UpstreamAxiomDigests: upAx,
				UpstreamSourceHashes: upSrc,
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
				srcH := "src-v1-" + m
				if rng.Float64() < 0.3 {
					srcH = "src-v2-" + m
				} else if rng.Float64() < 0.1 {
					srcH = ""
				}
				waveResolved[m] = ResolvedModuleArtifact{
					Module:            m,
					IsModule:          headers[m].IsModule,
					OleanExportHash:   pubH,
					PrivateExportHash: privH,
					AxiomDigest:       axH,
					SourceHash:        srcH,
				}
			}
		}
		if len(curLvl) > 0 {
			levels = append(levels, curLvl)
		}

		plan := &CheckPlan{Levels: levels}
		gotFiles, gotMods, err := NextRippleTargets(plan, preBaseline, waveResolved, &rd, alreadyPromoted, nil)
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

func TestBaselineStoreCacheNoopAndInvalidation(t *testing.T) {
	wtDir := t.TempDir()
	donorDir := t.TempDir()
	layout := &ProjectLayout{
		OverlayRoot:     OverlayDir(wtDir),
		DonorOverlayLib: OverlayLibDir(filepath.Join(donorDir, "lib", "lean")),
	}
	hashesPath := filepath.Join(wtDir, "last_hashes.json")

	basePlan := func(localDeps, transDeps []string, privDeps map[string]bool, inspectsAx bool) *CheckPlan {
		return &CheckPlan{
			Layout: layout,
			Levels: [][]PlannedModule{
				{
					{Module: "Demo.A", HasAnalysis: true},
					{
						Module:            "Demo.B",
						HasAnalysis:       true,
						InspectsAxioms:    inspectsAx,
						LocalDeps:         localDeps,
						TransitiveDeps:    transDeps,
						PrivateExportDeps: privDeps,
					},
				},
			},
		}
	}
	resolved := map[string]ResolvedModuleArtifact{
		"Demo.A": {Module: "Demo.A", OleanExportHash: "pub-a1", PrivateExportHash: "priv-a1", AxiomDigest: "ax-a1"},
		"Demo.B": {Module: "Demo.B", OleanExportHash: "pub-b1", PrivateExportHash: "priv-b1", AxiomDigest: "ax-b1"},
	}
	okAll := map[string]bool{"Demo.A": true, "Demo.B": true}

	store := NewBaselineStore()

	// Unmatched okMods must not create last_hashes.json when absent.
	store.Update(layout, basePlan([]string{"Demo.A"}, []string{"Demo.A"}, map[string]bool{"Demo.A": true}, true), map[string]bool{"Demo.Missing": true}, resolved)
	if _, err := os.Stat(hashesPath); !os.IsNotExist(err) {
		t.Fatalf("expected no last_hashes.json when no planned module matched, got err=%v", err)
	}

	// First Update creates last_hashes.json.
	plan := basePlan([]string{"Demo.A"}, []string{"Demo.A"}, map[string]bool{"Demo.A": true}, true)
	store.Update(layout, plan, okAll, resolved)
	past := time.Now().Add(-10 * time.Second).Truncate(time.Second)
	if err := os.Chtimes(hashesPath, past, past); err != nil {
		t.Fatal(err)
	}
	// Prime cache with the adjusted timestamp.
	pre := store.Load(layout)
	if pre["Demo.B"].UpstreamExportHashes["Demo.A"] != "priv-a1" || pre["Demo.B"].UpstreamAxiomDigests["Demo.A"] != "ax-a1" {
		t.Fatalf("unexpected loaded baseline: %+v", pre["Demo.B"])
	}
	stBefore, err := os.Stat(hashesPath)
	if err != nil {
		t.Fatal(err)
	}
	stampBefore, hasStrict := fsutil.StrictStampFromStat(stBefore)

	// No-op Update must skip WriteJSONAtomic (inode/mtime/stamp unchanged).
	store.Update(layout, plan, okAll, resolved)
	stAfter, err := os.Stat(hashesPath)
	if err != nil {
		t.Fatal(err)
	}
	if !stAfter.ModTime().Equal(stBefore.ModTime()) {
		t.Fatalf("expected no-op Update to preserve mtime %v, got %v", stBefore.ModTime(), stAfter.ModTime())
	}
	if hasStrict {
		if stampAfter, ok := fsutil.StrictStampFromStat(stAfter); !ok || stampAfter != stampBefore {
			t.Fatalf("expected no-op Update to preserve StrictFileStamp %+v, got %+v", stampBefore, stampAfter)
		}
	}

	// Unsorted/duplicate LocalDeps & TransitiveDeps exercise moduleBaselineEqual fallback and still skip writes.
	unsortedPlan := basePlan([]string{"Demo.A", "Demo.A"}, []string{"Demo.A", "Demo.A"}, map[string]bool{"Demo.A": true}, true)
	store.Update(layout, unsortedPlan, okAll, resolved)
	if stUnsorted, err := os.Stat(hashesPath); err != nil || !stUnsorted.ModTime().Equal(stBefore.ModTime()) {
		t.Fatalf("expected unsorted/duplicate no-op Update to preserve mtime, err=%v", err)
	}

	// Single-field mutations must each trigger a rewrite without mutating earlier Load snapshot `pre`.
	origB := pre["Demo.B"]
	mutations := []struct {
		name string
		run  func()
	}{
		{"olean_export_hash", func() {
			r := mapsCloneResolved(resolved)
			a := r["Demo.A"]
			a.OleanExportHash = "pub-a2"
			r["Demo.A"] = a
			store.Update(layout, plan, map[string]bool{"Demo.A": true}, r)
		}},
		{"private_export_hash", func() {
			r := mapsCloneResolved(resolved)
			a := r["Demo.A"]
			a.PrivateExportHash = "priv-a2"
			r["Demo.A"] = a
			store.Update(layout, plan, okAll, r)
		}},
		{"axiom_digest", func() {
			r := mapsCloneResolved(resolved)
			a := r["Demo.A"]
			a.AxiomDigest = "ax-a2"
			r["Demo.A"] = a
			store.Update(layout, plan, okAll, r)
		}},
		{"private_export_deps", func() {
			p2 := basePlan([]string{"Demo.A"}, []string{"Demo.A"}, nil, true)
			store.Update(layout, p2, map[string]bool{"Demo.B": true}, resolved)
		}},
		{"inspects_axioms_toggle", func() {
			p2 := basePlan([]string{"Demo.A"}, []string{"Demo.A"}, map[string]bool{"Demo.A": true}, false)
			store.Update(layout, p2, map[string]bool{"Demo.B": true}, resolved)
		}},
	}
	for _, tc := range mutations {
		t.Run("mutation_"+tc.name, func(t *testing.T) {
			store.Update(layout, plan, okAll, resolved)
			if err := os.Chtimes(hashesPath, past, past); err != nil {
				t.Fatal(err)
			}
			_ = store.Load(layout)
			tc.run()
			stNow, err := os.Stat(hashesPath)
			if err != nil {
				t.Fatal(err)
			}
			if stNow.ModTime().Equal(past) {
				t.Fatalf("mutation %s did not rewrite last_hashes.json", tc.name)
			}
		})
	}
	if !reflect.DeepEqual(pre["Demo.B"], origB) {
		t.Fatalf("prior Load snapshot was mutated by later Update: got %+v, want %+v", pre["Demo.B"], origB)
	}

	// Restore baseline, then test external concurrent modification invalidates in-memory cache.
	store.Update(layout, plan, okAll, resolved)
	_ = store.Load(layout)
	extData := map[string]ModuleBaseline{
		"Demo.A":   {OleanExportHash: "external-a", PrivateExportHash: "external-a"},
		"Demo.Ext": {OleanExportHash: "ext-keep"},
	}
	if err := fsutil.WriteJSONAtomic(hashesPath, extData); err != nil {
		t.Fatal(err)
	}
	loadedExt := store.Load(layout)
	if loadedExt["Demo.A"].OleanExportHash != "external-a" || loadedExt["Demo.Ext"].OleanExportHash != "ext-keep" {
		t.Fatalf("expected Load to observe external rewrite, got %+v", loadedExt)
	}
	// Update for Demo.A must preserve Demo.Ext and overwrite Demo.A back to resolved value.
	store.Update(layout, plan, map[string]bool{"Demo.A": true}, resolved)
	afterMerge := store.Load(layout)
	if afterMerge["Demo.A"].OleanExportHash != "pub-a1" || afterMerge["Demo.Ext"].OleanExportHash != "ext-keep" {
		t.Fatalf("expected Update to merge with external file, got %+v", afterMerge)
	}

	// Corrupt and JSON-null files must invalidate cache and be rewritten cleanly.
	for _, bad := range []string{"{corrupt", "null"} {
		if err := os.WriteFile(hashesPath, []byte(bad), 0o600); err != nil {
			t.Fatal(err)
		}
		// Ensure distinct mtime/ctime if coarse filesystem clock.
		if err := os.Chtimes(hashesPath, past, past); err != nil {
			t.Fatal(err)
		}
		if got := store.Load(layout); len(got) != 0 {
			t.Fatalf("expected empty Load on %q file, got %+v", bad, got)
		}
		store.Update(layout, plan, okAll, resolved)
		raw, err := os.ReadFile(hashesPath)
		if err != nil {
			t.Fatal(err)
		}
		var parsed map[string]ModuleBaseline
		if err := json.Unmarshal(raw, &parsed); err != nil || parsed["Demo.A"].OleanExportHash != "pub-a1" {
			t.Fatalf("expected Update to repair %q file, got raw=%q err=%v", bad, string(raw), err)
		}
	}

	// Missing file after warm cache must invalidate cache and be recreated on Update.
	if err := os.Remove(hashesPath); err != nil {
		t.Fatal(err)
	}
	if got := store.Load(layout); len(got) != 0 {
		t.Fatalf("expected empty Load after deleting last_hashes.json, got %+v", got)
	}
	store.Update(layout, plan, okAll, resolved)
	if _, err := os.Stat(hashesPath); err != nil {
		t.Fatalf("expected Update to recreate deleted last_hashes.json: %v", err)
	}

	// Donor merge: coherent donor snapshot with matching CleanGitHead merges unless overridden by worktree.
	repoDir := t.TempDir()
	mustWriteFile(t, filepath.Join(repoDir, "Demo.lean"), "def a : Nat := 1\n")
	runGit(t, repoDir, "init")
	runGit(t, repoDir, "add", ".")
	runGit(t, repoDir, "commit", "-m", "init")
	head := gitHeadCommit(t.Context(), repoDir)
	layout.ProjectRoot = repoDir
	donorHashesPath := filepath.Join(donorDir, "last_hashes.json")
	if err := fsutil.WriteJSONAtomic(donorHashesPath, map[string]ModuleBaseline{
		"Demo.A":     {OleanExportHash: "donor-a", CleanGitHead: head},
		"Demo.Donor": {OleanExportHash: "donor-only", CleanGitHead: head},
	}); err != nil {
		t.Fatal(err)
	}
	// Pre-git local entries (GitHead == "") are not trusted once ProjectRoot is a git repository.
	preGitMerged := store.Load(layout)
	if preGitMerged["Demo.A"].OleanExportHash != "donor-a" || preGitMerged["Demo.Donor"].OleanExportHash != "donor-only" {
		t.Fatalf("expected pre-git local entry to be ignored in favor of donor, got %+v", preGitMerged)
	}
	// Recording local Demo.A at the repo's current HEAD overrides donor Demo.A while keeping donor entries.
	localOnlyLayout := &ProjectLayout{ProjectRoot: repoDir, OverlayRoot: layout.OverlayRoot}
	store.Update(localOnlyLayout, plan, map[string]bool{"Demo.A": true}, resolved)
	merged := store.Load(layout)
	if merged["Demo.A"].OleanExportHash != "pub-a1" || merged["Demo.Donor"].OleanExportHash != "donor-only" {
		t.Fatalf("unexpected donor+worktree merge: %+v", merged)
	}
	if err := fsutil.WriteJSONAtomic(donorHashesPath, map[string]ModuleBaseline{
		"Demo.A":         {OleanExportHash: "donor-a", CleanGitHead: head},
		"Demo.Donor":     {OleanExportHash: "donor-only", CleanGitHead: head},
		"Demo.StaleHead": {OleanExportHash: "donor-stale", CleanGitHead: "0000000000000000000000000000000000000000"},
	}); err != nil {
		t.Fatal(err)
	}
	mixed := store.Load(layout)
	if _, ok := mixed["Demo.Donor"]; ok {
		t.Fatalf("unexpectedly inherited partial donor baseline with stale head: %+v", mixed)
	}
	if err := fsutil.WriteJSONAtomic(donorHashesPath, map[string]ModuleBaseline{
		"Demo.A":     {OleanExportHash: "donor-a", CleanGitHead: head},
		"Demo.Donor": {OleanExportHash: "donor-only", CleanGitHead: head},
		"Demo.Dirty": {OleanExportHash: "donor-dirty"},
	}); err != nil {
		t.Fatal(err)
	}
	dirty := store.Load(layout)
	if _, ok := dirty["Demo.Donor"]; ok {
		t.Fatalf("unexpectedly inherited partial donor baseline with dirty entry: %+v", dirty)
	}
}

func mapsCloneResolved(in map[string]ResolvedModuleArtifact) map[string]ResolvedModuleArtifact {
	out := make(map[string]ResolvedModuleArtifact, len(in))
	for k, v := range in {
		out[k] = v
	}
	return out
}

func TestNextRippleTargetsLazyBuilder(t *testing.T) {
	headers := map[string]ParsedHeader{
		"Base": {IsModule: true},
		"User": {IsModule: true, Imports: []leanlex.ImportSpec{{Module: "Base", IsExported: true}}},
	}
	built := buildTestRevDepsFromHeaders(headers, nil)

	plan := &CheckPlan{
		Layout: &ProjectLayout{ProjectRoot: "/unused/root", PackageName: "Pkg"},
		Levels: [][]PlannedModule{{{Module: "Base", AbsFile: "/ws/Base.lean", IsTarget: true}}},
	}
	pre := map[string]ModuleBaseline{
		"Base": {OleanExportHash: "pub1", PrivateExportHash: "priv1", AxiomDigest: "ax1"},
		"User": {OleanExportHash: "pubU", UpstreamExportHashes: map[string]string{"Base": "pub1"}},
	}

	t.Run("skips_builder_and_ignores_builder_error_when_unchanged", func(t *testing.T) {
		wave := map[string]ResolvedModuleArtifact{
			"Base": {Module: "Base", IsModule: true, OleanExportHash: "pub1", PrivateExportHash: "priv1", AxiomDigest: "ax1"},
		}
		calls := 0
		var revPtr *WorkspaceReverseDeps
		files, mods, err := NextRippleTargets(plan, pre, wave, &revPtr, nil, func(*ProjectLayout) (*WorkspaceReverseDeps, error) {
			calls++
			return nil, errors.New("should not be called")
		})
		if err != nil {
			t.Fatalf("unexpected error: %v", err)
		}
		if len(files) != 0 || len(mods) != 0 || calls != 0 || revPtr != nil {
			t.Fatalf("expected builder skipped, got files=%v mods=%v calls=%d revPtr=%v", files, mods, calls, revPtr)
		}
	})

	t.Run("invokes_builder_once_on_export_change_and_reuses_cache", func(t *testing.T) {
		wave := map[string]ResolvedModuleArtifact{
			"Base": {Module: "Base", IsModule: true, OleanExportHash: "pub2", PrivateExportHash: "priv2", AxiomDigest: "ax1"},
		}
		calls := 0
		var revPtr *WorkspaceReverseDeps
		builder := func(gotLayout *ProjectLayout) (*WorkspaceReverseDeps, error) {
			calls++
			if gotLayout != plan.Layout {
				t.Fatalf("builder received unexpected layout: %+v", gotLayout)
			}
			return built, nil
		}
		gotFiles, gotMods, err := NextRippleTargets(plan, pre, wave, &revPtr, map[string]bool{}, builder)
		if err != nil {
			t.Fatalf("wave1 error: %v", err)
		}
		wantFiles, wantMods := refNextRippleTargets(plan, pre, wave, built, map[string]bool{})
		if !reflect.DeepEqual(gotFiles, wantFiles) || !reflect.DeepEqual(gotMods, wantMods) {
			t.Fatalf("mismatch: got %v/%v want %v/%v", gotFiles, gotMods, wantFiles, wantMods)
		}
		if calls != 1 || revPtr != built {
			t.Fatalf("expected 1 builder call caching built graph, got calls=%d revPtr=%v", calls, revPtr)
		}
		if _, _, err := NextRippleTargets(plan, pre, wave, &revPtr, map[string]bool{"User": true}, builder); err != nil {
			t.Fatalf("wave2 error: %v", err)
		}
		if calls != 1 {
			t.Fatalf("expected cached revPtr reused without second builder call, got calls=%d", calls)
		}
	})

	t.Run("propagates_builder_error_when_ripple_needed", func(t *testing.T) {
		sentinel := errors.New("boom scan failed")
		wave := map[string]ResolvedModuleArtifact{
			"Base": {Module: "Base", IsModule: true, OleanExportHash: "pub2", PrivateExportHash: "priv2", AxiomDigest: "ax1"},
		}
		var revPtr *WorkspaceReverseDeps
		_, _, err := NextRippleTargets(plan, pre, wave, &revPtr, nil, func(*ProjectLayout) (*WorkspaceReverseDeps, error) {
			return nil, sentinel
		})
		if !errors.Is(err, sentinel) {
			t.Fatalf("expected sentinel error, got %v", err)
		}
		if revPtr != nil {
			t.Fatalf("expected revPtr to remain nil on error, got %+v", revPtr)
		}
	})

	t.Run("nil_builder_falls_back_to_uncached_scan", func(t *testing.T) {
		root := t.TempDir()
		pkgDir := filepath.Join(root, "Pkg")
		if err := os.MkdirAll(pkgDir, 0o755); err != nil {
			t.Fatal(err)
		}
		baseFile := filepath.Join(pkgDir, "Base.lean")
		userFile := filepath.Join(pkgDir, "User.lean")
		if err := os.WriteFile(baseFile, []byte("def x : Nat := 1\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(userFile, []byte("import Pkg.Base\ndef y : Nat := x\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		diskPlan := &CheckPlan{
			Layout: &ProjectLayout{
				ProjectRoot: root,
				PackageName: "Pkg",
				Libs:        []LibTargetSpec{{Name: "Pkg", SrcDir: root, Roots: []string{"Pkg"}}},
			},
			Levels: [][]PlannedModule{{{Module: "Pkg.Base", AbsFile: baseFile, IsTarget: true}}},
		}
		diskWave := map[string]ResolvedModuleArtifact{
			"Pkg.Base": {Module: "Pkg.Base", OleanExportHash: "pub2", PrivateExportHash: "pub2", AxiomDigest: "ax1"},
		}
		var revPtr *WorkspaceReverseDeps
		files, mods, err := NextRippleTargets(diskPlan, nil, diskWave, &revPtr, nil, nil)
		if err != nil {
			t.Fatalf("unexpected error: %v", err)
		}
		if !reflect.DeepEqual(mods, []string{"Pkg.User"}) || !reflect.DeepEqual(files, []string{userFile}) {
			t.Fatalf("expected fallback scan to promote Pkg.User, got mods=%v files=%v", mods, files)
		}
		if revPtr == nil {
			t.Fatal("expected fallback scan to populate revPtr")
		}
	})
}

func TestBaselineStoreConcurrentUpdate(t *testing.T) {
	layout := &ProjectLayout{OverlayRoot: OverlayDir(t.TempDir())}

	const initialCount = 20
	var wg sync.WaitGroup
	start := make(chan struct{})
	for i := range initialCount {
		wg.Go(func() {
			name := fmt.Sprintf("Mod.%02d", i)
			plan := &CheckPlan{Levels: [][]PlannedModule{{{Module: name, HasAnalysis: true}}}}
			store := NewBaselineStore()
			<-start
			store.Update(
				layout,
				plan,
				map[string]bool{name: true},
				map[string]ResolvedModuleArtifact{name: {OleanExportHash: "v1-" + name}},
			)
		})
	}
	close(start)
	wg.Wait()

	loaded := NewBaselineStore().Load(layout)
	if len(loaded) != initialCount {
		t.Fatalf("saved %d baseline records out of %d", len(loaded), initialCount)
	}
	for i := range initialCount {
		name := fmt.Sprintf("Mod.%02d", i)
		if got, want := loaded[name].OleanExportHash, "v1-"+name; got != want {
			t.Fatalf("%s hash = %q, want %q", name, got, want)
		}
	}

	// Second concurrent wave adds new modules while updating existing ones.
	start2 := make(chan struct{})
	for i := 15; i < 30; i++ {
		wg.Go(func() {
			name := fmt.Sprintf("Mod.%02d", i)
			plan := &CheckPlan{Levels: [][]PlannedModule{{{Module: name, HasAnalysis: true}}}}
			store := NewBaselineStore()
			<-start2
			store.Update(
				layout,
				plan,
				map[string]bool{name: true},
				map[string]ResolvedModuleArtifact{name: {OleanExportHash: "v2-" + name}},
			)
		})
	}
	close(start2)
	wg.Wait()

	loaded2 := NewBaselineStore().Load(layout)
	if len(loaded2) != 30 {
		t.Fatalf("saved %d baseline records out of 30", len(loaded2))
	}
	for i := range 15 {
		name := fmt.Sprintf("Mod.%02d", i)
		if got, want := loaded2[name].OleanExportHash, "v1-"+name; got != want {
			t.Fatalf("%s hash = %q, want %q", name, got, want)
		}
	}
	for i := 15; i < 30; i++ {
		name := fmt.Sprintf("Mod.%02d", i)
		if got, want := loaded2[name].OleanExportHash, "v2-"+name; got != want {
			t.Fatalf("%s hash = %q, want %q", name, got, want)
		}
	}
}

func TestBaselineStoreUpdateLockContentionAndTimeout(t *testing.T) {
	t.Run("waits_for_external_holder_and_merges", func(t *testing.T) {
		wtDir := t.TempDir()
		layout := &ProjectLayout{OverlayRoot: OverlayDir(wtDir)}
		hashesPath := filepath.Join(wtDir, "last_hashes.json")

		unlock, err := fsutil.AcquireFileLock(context.Background(), hashesPath+".lock")
		if errors.Is(err, fsutil.ErrFlockUnsupported) {
			t.Skip("flock unsupported on this platform")
		}
		if err != nil {
			t.Fatal(err)
		}

		done := make(chan struct{})
		go func() {
			defer close(done)
			plan := &CheckPlan{Levels: [][]PlannedModule{{{Module: "Demo.B", HasAnalysis: true}}}}
			NewBaselineStore().Update(
				layout,
				plan,
				map[string]bool{"Demo.B": true},
				map[string]ResolvedModuleArtifact{"Demo.B": {OleanExportHash: "pub-b"}},
			)
		}()

		// Give Update time to block on the held lock before the holder writes Demo.A.
		time.Sleep(20 * time.Millisecond)
		select {
		case <-done:
			unlock()
			t.Fatal("Update returned while baseline lock was still held")
		default:
		}
		if err := fsutil.WriteJSONAtomic(hashesPath, map[string]ModuleBaseline{
			"Demo.A": {OleanExportHash: "pub-a"},
		}); err != nil {
			unlock()
			t.Fatal(err)
		}
		unlock()

		select {
		case <-done:
		case <-time.After(5 * time.Second):
			t.Fatal("Update did not finish after baseline lock release")
		}

		loaded := NewBaselineStore().Load(layout)
		if loaded["Demo.A"].OleanExportHash != "pub-a" || loaded["Demo.B"].OleanExportHash != "pub-b" {
			t.Fatalf("expected merged baseline with Demo.A and Demo.B, got %+v", loaded)
		}
	})

	t.Run("timeout_skips_write_without_clobbering", func(t *testing.T) {
		prevTimeout := baselineLockTimeout
		baselineLockTimeout = 40 * time.Millisecond
		t.Cleanup(func() { baselineLockTimeout = prevTimeout })

		wtDir := t.TempDir()
		layout := &ProjectLayout{OverlayRoot: OverlayDir(wtDir)}
		hashesPath := filepath.Join(wtDir, "last_hashes.json")
		if err := fsutil.WriteJSONAtomic(hashesPath, map[string]ModuleBaseline{
			"Demo.A": {OleanExportHash: "pub-a"},
		}); err != nil {
			t.Fatal(err)
		}

		unlock, err := fsutil.AcquireFileLock(context.Background(), hashesPath+".lock")
		if errors.Is(err, fsutil.ErrFlockUnsupported) {
			t.Skip("flock unsupported on this platform")
		}
		if err != nil {
			t.Fatal(err)
		}
		defer unlock()

		plan := &CheckPlan{Levels: [][]PlannedModule{{{Module: "Demo.B", HasAnalysis: true}}}}
		NewBaselineStore().Update(
			layout,
			plan,
			map[string]bool{"Demo.B": true},
			map[string]ResolvedModuleArtifact{"Demo.B": {OleanExportHash: "pub-b"}},
		)

		loaded := NewBaselineStore().Load(layout)
		if len(loaded) != 1 || loaded["Demo.A"].OleanExportHash != "pub-a" {
			t.Fatalf("timed-out Update must leave existing baseline intact, got %+v", loaded)
		}
	})
}

func TestBaselineCleanCommitMatchesPlannedSources(t *testing.T) {
	repo := t.TempDir()
	root := filepath.Join(repo, "project")
	a, b := filepath.Join(root, "A.lean"), filepath.Join(root, "B.lean")
	mustWriteFile(t, a, "def a := 1\n")
	mustWriteFile(t, b, "import A\n")
	runGit(t, repo, "init")
	runGit(t, repo, "add", ".")
	runGit(t, repo, "commit", "-m", "first")
	layout := &ProjectLayout{ProjectRoot: root, OverlayRoot: OverlayDir(t.TempDir())}
	plan := &CheckPlan{Levels: [][]PlannedModule{
		{{Module: "A", AbsFile: a, Source: []byte("def a := 1\n")}},
		{{Module: "B", AbsFile: b, Source: []byte("import A\n"), LocalDeps: []string{"A"}}},
	}}
	store := NewBaselineStore()
	check := func(want string) {
		t.Helper()
		store.Update(layout, plan, map[string]bool{"A": true, "B": true}, map[string]ResolvedModuleArtifact{
			"A": {OleanExportHash: "a"}, "B": {OleanExportHash: "b"},
		})
		got := store.Load(layout)
		for _, m := range []string{"A", "B"} {
			if got[m].OleanExportHash == "" || got[m].CleanGitHead != want {
				t.Errorf("%s clean commit = %q, want %q (local hash %q)", m, got[m].CleanGitHead, want, got[m].OleanExportHash)
			}
		}
	}
	check(runGit(t, repo, "rev-parse", "HEAD"))
	mustWriteFile(t, a, "def a := 2\n")
	runGit(t, repo, "commit", "-am", "second")
	check("")
	plan.Levels[0][0].Source = []byte("def a := 2\n")
	check(runGit(t, repo, "rev-parse", "HEAD"))
	mustWriteFile(t, a, "def a := 3\n")
	plan.Levels[0][0].Source = []byte("def a := 3\n")
	runGit(t, repo, "restore", "project/A.lean")
	check("")
}

func TestBaselineGitCancellation(t *testing.T) {
	root := t.TempDir()
	runGit(t, root, "init")
	runGit(t, root, "commit", "--allow-empty", "-m", "seed")
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	if head := gitHeadCommit(ctx, root); head != "" {
		t.Fatalf("canceled Git lookup returned %q", head)
	}
}

func TestBaselineCleanCommitMatchesTrackedAssets(t *testing.T) {
	repo := t.TempDir()
	root := filepath.Join(repo, "project")
	subDir := filepath.Join(root, "Sub")
	strFile := filepath.Join(root, "data.txt")
	binFile := filepath.Join(root, "blob.bin")
	parentFile := filepath.Join(repo, "shared.txt")
	modStr := filepath.Join(root, "StrMod.lean")
	modBin := filepath.Join(root, "BinMod.lean")
	modParent := filepath.Join(subDir, "ParentMod.lean")
	modDyn := filepath.Join(root, "DynMod.lean")

	mustWriteFile(t, strFile, "clean-str\n")
	if err := os.WriteFile(binFile, []byte{0x00, 0x01, '\n', 0xff}, 0o644); err != nil {
		t.Fatal(err)
	}
	mustWriteFile(t, parentFile, "clean-parent\n")
	mustWriteFile(t, modStr, "def s := include_str \"data.txt\"\n")
	mustWriteFile(t, modBin, "def b := include_bin \"blob.bin\"\n")
	mustWriteFile(t, modParent, "def p := include_str \"../../shared.txt\"\n")
	mustWriteFile(t, modDyn, "def d (p : System.FilePath) := include_str p\n")

	runGit(t, repo, "init")
	runGit(t, repo, "add", ".")
	runGit(t, repo, "commit", "-m", "seed")
	head := runGit(t, repo, "rev-parse", "HEAD")

	planFor := func(mod, absFile string) *CheckPlan {
		t.Helper()
		layout := &ProjectLayout{ProjectRoot: root}
		pm, err := loadPlannedModule(layout, discoveredTarget{mod: mod, absFile: absFile}, true, nil, nil)
		if err != nil {
			t.Fatalf("loadPlannedModule(%s): %v", mod, err)
		}
		return &CheckPlan{Levels: [][]PlannedModule{{*pm}}}
	}
	saveHead := func(mod string, plan *CheckPlan) string {
		t.Helper()
		layout := &ProjectLayout{ProjectRoot: root, OverlayRoot: OverlayDir(t.TempDir())}
		store := NewBaselineStore()
		store.Update(layout, plan, map[string]bool{mod: true}, map[string]ResolvedModuleArtifact{
			mod: {OleanExportHash: "h"},
		})
		return store.Load(layout)[mod].CleanGitHead
	}

	t.Run("clean_tracked_assets", func(t *testing.T) {
		if got := saveHead("StrMod", planFor("StrMod", modStr)); got != head {
			t.Fatalf("clean include_str head = %q, want %q", got, head)
		}
		if got := saveHead("BinMod", planFor("BinMod", modBin)); got != head {
			t.Fatalf("clean include_bin head = %q, want %q", got, head)
		}
		if got := saveHead("Sub.ParentMod", planFor("Sub.ParentMod", modParent)); got != head {
			t.Fatalf("clean parent include_str head = %q, want %q", got, head)
		}
	})

	t.Run("non_literal_include_rejected", func(t *testing.T) {
		if got := saveHead("DynMod", planFor("DynMod", modDyn)); got != "" {
			t.Fatalf("non-literal include head = %q, want empty", got)
		}
	})

	t.Run("restored_include_str_rejected", func(t *testing.T) {
		mustWriteFile(t, strFile, "dirty-str\n")
		dirtyStrPlan := planFor("StrMod", modStr)
		runGit(t, repo, "restore", "project/data.txt")
		if got := saveHead("StrMod", dirtyStrPlan); got != "" {
			t.Fatalf("restored include_str head = %q, want empty", got)
		}
	})

	t.Run("restored_include_bin_rejected", func(t *testing.T) {
		if err := os.WriteFile(binFile, []byte{0x09, 0x08, '\n', 0x07}, 0o644); err != nil {
			t.Fatal(err)
		}
		dirtyBinPlan := planFor("BinMod", modBin)
		runGit(t, repo, "restore", "project/blob.bin")
		if got := saveHead("BinMod", dirtyBinPlan); got != "" {
			t.Fatalf("restored include_bin head = %q, want empty", got)
		}
	})

	t.Run("restored_parent_include_str_rejected", func(t *testing.T) {
		mustWriteFile(t, parentFile, "dirty-parent\n")
		dirtyParentPlan := planFor("Sub.ParentMod", modParent)
		runGit(t, repo, "restore", "shared.txt")
		if got := saveHead("Sub.ParentMod", dirtyParentPlan); got != "" {
			t.Fatalf("restored parent include_str head = %q, want empty", got)
		}
	})
}

func TestBaselineStorePrintsProofsUsesResolvedSourceHash(t *testing.T) {
	wtDir := t.TempDir()
	layout := &ProjectLayout{OverlayRoot: OverlayDir(wtDir)}
	hashesPath := filepath.Join(wtDir, "last_hashes.json")

	plan := &CheckPlan{
		Layout: layout,
		Levels: [][]PlannedModule{
			{
				{Module: "Demo.A", HasAnalysis: true},
				{
					Module:         "Demo.B",
					HasAnalysis:    true,
					PrintsProofs:   true,
					LocalDeps:      []string{"Demo.A"},
					TransitiveDeps: []string{"Demo.A"},
				},
			},
		},
	}
	resolved := map[string]ResolvedModuleArtifact{
		"Demo.A": {Module: "Demo.A", OleanExportHash: "pub-a1", PrivateExportHash: "priv-a1", SourceHash: "src-a1"},
		"Demo.B": {Module: "Demo.B", OleanExportHash: "pub-b1", PrivateExportHash: "priv-b1", SourceHash: "src-b1"},
	}
	okAll := map[string]bool{"Demo.A": true, "Demo.B": true}

	store := NewBaselineStore()
	store.Update(layout, plan, okAll, resolved)
	loaded := store.Load(layout)
	if got := loaded["Demo.B"].UpstreamSourceHashes["Demo.A"]; got != "src-a1" {
		t.Fatalf("UpstreamSourceHashes[Demo.A] = %q, want src-a1", got)
	}

	// No-op Update with identical resolved SourceHash must skip rewriting last_hashes.json.
	past := time.Now().Add(-10 * time.Second).Truncate(time.Second)
	if err := os.Chtimes(hashesPath, past, past); err != nil {
		t.Fatal(err)
	}
	_ = store.Load(layout)
	store.Update(layout, plan, okAll, resolved)
	if st, err := os.Stat(hashesPath); err != nil || !st.ModTime().Equal(past) {
		t.Fatalf("no-op Update rewrote last_hashes.json (err=%v)", err)
	}

	// Changing resolved SourceHash must trigger a rewrite and update UpstreamSourceHashes.
	resolved2 := mapsCloneResolved(resolved)
	a := resolved2["Demo.A"]
	a.SourceHash = "src-a2"
	resolved2["Demo.A"] = a
	store.Update(layout, plan, okAll, resolved2)
	if st, err := os.Stat(hashesPath); err != nil || st.ModTime().Equal(past) {
		t.Fatalf("SourceHash change did not rewrite last_hashes.json (err=%v)", err)
	}
	if got := store.Load(layout)["Demo.B"].UpstreamSourceHashes["Demo.A"]; got != "src-a2" {
		t.Fatalf("updated UpstreamSourceHashes[Demo.A] = %q, want src-a2", got)
	}
}

func TestBaselineStoreCommitScopingAndDonorMaterialization(t *testing.T) {
	donor := t.TempDir()
	mustWriteFile(t, filepath.Join(donor, "A.lean"), "def a := 1\n")
	runGit(t, donor, "init")
	runGit(t, donor, "add", ".")
	runGit(t, donor, "commit", "-m", "c0-a-only")
	c0 := runGit(t, donor, "rev-parse", "HEAD")

	mustWriteFile(t, filepath.Join(donor, "B.lean"), "import A\ndef b := a\n")
	runGit(t, donor, "add", ".")
	runGit(t, donor, "commit", "-m", "c1-with-b")
	c1 := runGit(t, donor, "rev-parse", "HEAD")

	wt := filepath.Join(t.TempDir(), "wt")
	runGit(t, donor, "worktree", "add", "--detach", wt, c0)

	donorOv := OverlayDir(t.TempDir())
	wtOv := OverlayDir(t.TempDir())
	donorLayout := &ProjectLayout{ProjectRoot: donor, OverlayRoot: donorOv}
	wtLayout := &ProjectLayout{
		ProjectRoot:     wt,
		OverlayRoot:     wtOv,
		DonorOverlayLib: OverlayLibDir(filepath.Join(string(donorOv), "lib", "lean")),
	}
	store := NewBaselineStore()

	// Donor records a clean baseline for both A and B at c1.
	donorPlan := &CheckPlan{Levels: [][]PlannedModule{
		{{Module: "A", HasAnalysis: true}},
		{{Module: "B", HasAnalysis: true, PrintsProofs: true, LocalDeps: []string{"A"}, TransitiveDeps: []string{"A"}}},
	}}
	store.Update(donorLayout, donorPlan, map[string]bool{"A": true, "B": true}, map[string]ResolvedModuleArtifact{
		"A": {OleanExportHash: "a-c1", SourceHash: "src-a-c1"},
		"B": {OleanExportHash: "b-c1", SourceHash: "src-b-c1"},
	})

	// Worktree checks A on A-only commit c0 (dirty), recording GitHead == c0 and CleanGitHead == "".
	mustWriteFile(t, filepath.Join(wt, "A.lean"), "def a := 2\n")
	aPlan := &CheckPlan{Levels: [][]PlannedModule{{{Module: "A", HasAnalysis: true}}}}
	store.Update(wtLayout, aPlan, map[string]bool{"A": true}, map[string]ResolvedModuleArtifact{
		"A": {OleanExportHash: "a-c0-dirty"},
	})
	if got := store.Load(wtLayout); got["A"].OleanExportHash != "a-c0-dirty" || got["A"].GitHead != c0 || got["A"].CleanGitHead != "" {
		t.Fatalf("expected dirty c0 local baseline on c0, got %+v", got)
	}

	// Switching wt to c1 discards local c0 records and inherits donor's clean c1 snapshot.
	runGit(t, wt, "checkout", "--force", c1)
	loadedC1 := store.Load(wtLayout)
	if loadedC1["A"].OleanExportHash != "a-c1" || loadedC1["B"].UpstreamExportHashes["A"] != "a-c1" {
		t.Fatalf("expected c0 local entry discarded and c1 donor inherited, got %+v", loadedC1)
	}

	// Updating wt at c1 (dirty) materializes donor's B into wt/last_hashes.json with GitHead=c1, CleanGitHead="".
	mustWriteFile(t, filepath.Join(wt, "Scratch.lean"), "def s := 1\n")
	store.Update(wtLayout, aPlan, map[string]bool{"A": true}, map[string]ResolvedModuleArtifact{
		"A": {OleanExportHash: "a-c1", SourceHash: "src-a-c1"},
	})

	// Now make donor ineligible (dirty at c1): wt must still keep materialized B!
	mustWriteFile(t, filepath.Join(donor, "Dirty.lean"), "def d := 1\n")
	store.Update(donorLayout, aPlan, map[string]bool{"A": true}, map[string]ResolvedModuleArtifact{
		"A": {OleanExportHash: "a-donor-dirty"},
	})
	afterDonorDirty := store.Load(wtLayout)
	if afterDonorDirty["A"].OleanExportHash != "a-c1" ||
		afterDonorDirty["B"].UpstreamExportHashes["A"] != "a-c1" ||
		afterDonorDirty["B"].UpstreamSourceHashes["A"] != "src-a-c1" ||
		afterDonorDirty["B"].GitHead != c1 ||
		afterDonorDirty["B"].CleanGitHead != "" {
		t.Fatalf("expected materialized B to survive donor ineligibility with GitHead=%s CleanGitHead=\"\", got %+v", c1, afterDonorDirty)
	}

	// Moving wt to a new commit c2 discards all c1 local records (including materialized B).
	runGit(t, wt, "add", ".")
	runGit(t, wt, "commit", "-m", "c2")
	if got := store.Load(wtLayout); len(got) != 0 {
		t.Fatalf("expected empty baseline after moving to new commit c2, got %+v", got)
	}

	// Canceled context fails closed in Load and skips writes in Update.
	canceledCtx, cancel := context.WithCancel(t.Context())
	cancel()
	canceledStore := NewBaselineStoreWithContext(canceledCtx)
	wt2Layout := &ProjectLayout{ProjectRoot: wt, OverlayRoot: OverlayDir(t.TempDir())}
	canceledStore.Update(wt2Layout, aPlan, map[string]bool{"A": true}, map[string]ResolvedModuleArtifact{
		"A": {OleanExportHash: "should-not-write"},
	})
	if _, err := os.Stat(filepath.Join(string(wt2Layout.OverlayRoot), "last_hashes.json")); !os.IsNotExist(err) {
		t.Fatalf("expected canceled Update not to write last_hashes.json, got err=%v", err)
	}
	if got := canceledStore.Load(wtLayout); len(got) != 0 {
		t.Fatalf("expected canceled Load to return empty baseline, got %+v", got)
	}
}

func TestBaselineStorePrunesStaleCommitAndKeepsLoadedDonorSnapshot(t *testing.T) {
	repo := t.TempDir()
	mustWriteFile(t, filepath.Join(repo, "A.lean"), "theorem a : True := trivial\n")
	mustWriteFile(t, filepath.Join(repo, "B.lean"), "import A\n#print a\n")
	runGit(t, repo, "init")
	runGit(t, repo, "add", ".")
	runGit(t, repo, "commit", "-m", "c0")
	c0 := runGit(t, repo, "rev-parse", "HEAD")

	repoLayout := &ProjectLayout{ProjectRoot: repo, OverlayRoot: OverlayDir(t.TempDir())}
	fullPlan := &CheckPlan{Levels: [][]PlannedModule{
		{{Module: "A", HasAnalysis: true}},
		{{Module: "B", HasAnalysis: true, PrintsProofs: true, LocalDeps: []string{"A"}, TransitiveDeps: []string{"A"}}},
	}}
	bPlan := &CheckPlan{Levels: [][]PlannedModule{
		{{Module: "B", HasAnalysis: true, PrintsProofs: true, LocalDeps: []string{"A"}, TransitiveDeps: []string{"A"}}},
	}}
	store := NewBaselineStore()
	store.Update(repoLayout, fullPlan, map[string]bool{"A": true, "B": true}, map[string]ResolvedModuleArtifact{
		"A": {OleanExportHash: "a-c0", SourceHash: "src-a-c0"},
		"B": {OleanExportHash: "b-c0", SourceHash: "src-b-c0"},
	})

	mustWriteFile(t, filepath.Join(repo, "B.lean"), "import A\n#print a\ndef helper := 1\n")
	runGit(t, repo, "add", ".")
	runGit(t, repo, "commit", "-m", "c1")
	c1 := runGit(t, repo, "rev-parse", "HEAD")
	store.Update(repoLayout, bPlan, map[string]bool{"B": true}, map[string]ResolvedModuleArtifact{
		"A": {OleanExportHash: "a-c0", SourceHash: "src-a-c0"},
		"B": {OleanExportHash: "b-c1", SourceHash: "src-b-c1"},
	})
	rawAtC1, ok := store.readPath(filepath.Join(string(repoLayout.OverlayRoot), "last_hashes.json"))
	if !ok || len(rawAtC1) != 1 || rawAtC1["B"].GitHead != c1 {
		t.Fatalf("expected Update at c1 to prune c0 entry A, got %+v", rawAtC1)
	}

	runGit(t, repo, "checkout", "--force", c0)
	if got := store.Load(repoLayout); len(got) != 0 {
		t.Fatalf("expected empty baseline after switching back to c0 (no torn A without B), got %+v", got)
	}

	runGit(t, repo, "checkout", "--force", c1)
	store.Update(repoLayout, fullPlan, map[string]bool{"A": true, "B": true}, map[string]ResolvedModuleArtifact{
		"A": {OleanExportHash: "a-c1", SourceHash: "src-a-c1"},
		"B": {OleanExportHash: "b-c1", SourceHash: "src-b-c1"},
	})

	wt := filepath.Join(t.TempDir(), "wt")
	runGit(t, repo, "worktree", "add", "--detach", wt, c1)
	wtLayout := &ProjectLayout{
		ProjectRoot:     wt,
		OverlayRoot:     OverlayDir(t.TempDir()),
		DonorOverlayLib: OverlayLibDir(filepath.Join(string(repoLayout.OverlayRoot), "lib", "lean")),
	}
	wtStore := NewBaselineStore()
	if loaded := wtStore.Load(wtLayout); loaded["A"].OleanExportHash != "a-c1" || loaded["B"].UpstreamSourceHashes["A"] != "src-a-c1" {
		t.Fatalf("expected clean donor baseline at c1, got %+v", loaded)
	}

	mustWriteFile(t, filepath.Join(repo, "Dirty.lean"), "def dirty := 1\n")
	store.Update(repoLayout, &CheckPlan{Levels: [][]PlannedModule{{{Module: "Dirty", HasAnalysis: true}}}}, map[string]bool{"Dirty": true}, map[string]ResolvedModuleArtifact{
		"Dirty": {OleanExportHash: "dirty-1"},
	})

	aPlan := &CheckPlan{Levels: [][]PlannedModule{{{Module: "A", HasAnalysis: true}}}}
	wtStore.Update(wtLayout, aPlan, map[string]bool{"A": true}, map[string]ResolvedModuleArtifact{
		"A": {OleanExportHash: "a-c1", SourceHash: "src-a-c1"},
	})
	after := NewBaselineStore().Load(wtLayout)
	if after["A"].OleanExportHash != "a-c1" || after["B"].UpstreamSourceHashes["A"] != "src-a-c1" || after["B"].GitHead != c1 {
		t.Fatalf("expected Update to materialize B from loaded donor snapshot after mid-check donor dirtying, got %+v", after)
	}
}
