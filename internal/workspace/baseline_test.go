package workspace

import (
	"context"
	"crypto/sha256"
	"encoding/json"
	"errors"
	"fmt"
	"math/rand"
	"os"
	"path/filepath"
	"reflect"
	"slices"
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
		gotFiles, gotMods, err := NextRippleTargets(plan, BaselineSnapshotFromMap(pre), wave, &rd, map[string]bool{}, nil)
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
		files, mods, err := NextRippleTargets(plan, BaselineSnapshotFromMap(pre), wave, &revPtr, nil, nil)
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
		gotFiles1, gotMods1, err := NextRippleTargets(plan, BaselineSnapshotFromMap(pre), wave1, &rd, promoted, nil)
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
		gotFiles2, gotMods2, err := NextRippleTargets(plan2, BaselineSnapshotFromMap(pre), wave2, &rd, promoted, nil)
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
		gotFiles, gotMods, err := NextRippleTargets(plan, BaselineSnapshotFromMap(preBaseline), waveResolved, &rd, alreadyPromoted, nil)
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
	gotExpB, gotPrivB, okExpB := pre.ObservedExportHash("Demo.B", "Demo.A")
	gotAxB, okAxB := pre.ObservedAxiomDigest("Demo.B", "Demo.A")
	if !okExpB || gotExpB != "priv-a1" || !gotPrivB || !okAxB || gotAxB != "ax-a1" {
		t.Fatalf("unexpected loaded baseline: exp=%q priv=%v ok=%v ax=%q ok=%v", gotExpB, gotPrivB, okExpB, gotAxB, okAxB)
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
	origB, _ := pre.Get("Demo.B")
	origBExp, origBPriv, origBExpOK := pre.ObservedExportHash("Demo.B", "Demo.A")
	origBAx, origBAxOK := pre.ObservedAxiomDigest("Demo.B", "Demo.A")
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
	curB, _ := pre.Get("Demo.B")
	curBExp, curBPriv, curBExpOK := pre.ObservedExportHash("Demo.B", "Demo.A")
	curBAx, curBAxOK := pre.ObservedAxiomDigest("Demo.B", "Demo.A")
	if !reflect.DeepEqual(curB, origB) || curBExp != origBExp || curBPriv != origBPriv || curBExpOK != origBExpOK || curBAx != origBAx || curBAxOK != origBAxOK {
		t.Fatalf("prior Load snapshot was mutated by later Update: got %+v exp=%q/%v/%v ax=%q/%v", curB, curBExp, curBPriv, curBExpOK, curBAx, curBAxOK)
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
	extA, _ := loadedExt.Get("Demo.A")
	extKeep, _ := loadedExt.Get("Demo.Ext")
	if extA.OleanExportHash != "external-a" || extKeep.OleanExportHash != "ext-keep" {
		t.Fatalf("expected Load to observe external rewrite, got A=%+v Ext=%+v", extA, extKeep)
	}
	// Update for Demo.A must preserve Demo.Ext and overwrite Demo.A back to resolved value.
	store.Update(layout, plan, map[string]bool{"Demo.A": true}, resolved)
	afterMerge := store.Load(layout)
	mergedA, _ := afterMerge.Get("Demo.A")
	mergedExt, _ := afterMerge.Get("Demo.Ext")
	if mergedA.OleanExportHash != "pub-a1" || mergedExt.OleanExportHash != "ext-keep" {
		t.Fatalf("expected Update to merge with external file, got A=%+v Ext=%+v", mergedA, mergedExt)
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
		if got := store.Load(layout); got.Len() != 0 {
			t.Fatalf("expected empty Load on %q file, got len=%d", bad, got.Len())
		}
		store.Update(layout, plan, okAll, resolved)
		raw, err := os.ReadFile(hashesPath)
		if err != nil {
			t.Fatal(err)
		}
		parsed, ok := decodeBaselineFile(raw)
		if !ok || parsed.Version != baselineSchemaVersion || parsed.Modules["Demo.A"].OleanExportHash != "pub-a1" {
			t.Fatalf("expected Update to repair %q file as v2, got raw=%q ok=%v", bad, string(raw), ok)
		}
	}

	// Missing file after warm cache must invalidate cache and be recreated on Update.
	if err := os.Remove(hashesPath); err != nil {
		t.Fatal(err)
	}
	if got := store.Load(layout); got.Len() != 0 {
		t.Fatalf("expected empty Load after deleting last_hashes.json, got len=%d", got.Len())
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
	pgA, _ := preGitMerged.Get("Demo.A")
	pgDonor, _ := preGitMerged.Get("Demo.Donor")
	if pgA.OleanExportHash != "donor-a" || pgDonor.OleanExportHash != "donor-only" {
		t.Fatalf("expected pre-git local entry to be ignored in favor of donor, got A=%+v Donor=%+v", pgA, pgDonor)
	}
	// Recording local Demo.A at the repo's current HEAD overrides donor Demo.A while keeping donor entries.
	localOnlyLayout := &ProjectLayout{ProjectRoot: repoDir, OverlayRoot: layout.OverlayRoot}
	store.Update(localOnlyLayout, plan, map[string]bool{"Demo.A": true}, resolved)
	merged := store.Load(layout)
	mA, _ := merged.Get("Demo.A")
	mDonor, _ := merged.Get("Demo.Donor")
	if mA.OleanExportHash != "pub-a1" || mDonor.OleanExportHash != "donor-only" {
		t.Fatalf("unexpected donor+worktree merge: A=%+v Donor=%+v", mA, mDonor)
	}
	if err := fsutil.WriteJSONAtomic(donorHashesPath, map[string]ModuleBaseline{
		"Demo.A":         {OleanExportHash: "donor-a", CleanGitHead: head},
		"Demo.Donor":     {OleanExportHash: "donor-only", CleanGitHead: head},
		"Demo.StaleHead": {OleanExportHash: "donor-stale", CleanGitHead: "0000000000000000000000000000000000000000"},
	}); err != nil {
		t.Fatal(err)
	}
	mixed := store.Load(layout)
	if mixed.Has("Demo.Donor") {
		t.Fatalf("unexpectedly inherited partial donor baseline with stale head")
	}
	if err := fsutil.WriteJSONAtomic(donorHashesPath, map[string]ModuleBaseline{
		"Demo.A":     {OleanExportHash: "donor-a", CleanGitHead: head},
		"Demo.Donor": {OleanExportHash: "donor-only", CleanGitHead: head},
		"Demo.Dirty": {OleanExportHash: "donor-dirty"},
	}); err != nil {
		t.Fatal(err)
	}
	dirty := store.Load(layout)
	if dirty.Has("Demo.Donor") {
		t.Fatalf("unexpectedly inherited partial donor baseline with dirty entry")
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
	preSnap := BaselineSnapshotFromMap(pre)

	t.Run("skips_builder_and_ignores_builder_error_when_unchanged", func(t *testing.T) {
		wave := map[string]ResolvedModuleArtifact{
			"Base": {Module: "Base", IsModule: true, OleanExportHash: "pub1", PrivateExportHash: "priv1", AxiomDigest: "ax1"},
		}
		calls := 0
		var revPtr *WorkspaceReverseDeps
		files, mods, err := NextRippleTargets(plan, preSnap, wave, &revPtr, nil, func(*ProjectLayout) (*WorkspaceReverseDeps, error) {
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
		gotFiles, gotMods, err := NextRippleTargets(plan, preSnap, wave, &revPtr, map[string]bool{}, builder)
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
		if _, _, err := NextRippleTargets(plan, preSnap, wave, &revPtr, map[string]bool{"User": true}, builder); err != nil {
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
		_, _, err := NextRippleTargets(plan, preSnap, wave, &revPtr, nil, func(*ProjectLayout) (*WorkspaceReverseDeps, error) {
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
	if loaded.Len() != initialCount {
		t.Fatalf("saved %d baseline records out of %d", loaded.Len(), initialCount)
	}
	for i := range initialCount {
		name := fmt.Sprintf("Mod.%02d", i)
		mb, _ := loaded.Get(name)
		if got, want := mb.OleanExportHash, "v1-"+name; got != want {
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
	if loaded2.Len() != 30 {
		t.Fatalf("saved %d baseline records out of 30", loaded2.Len())
	}
	for i := range 15 {
		name := fmt.Sprintf("Mod.%02d", i)
		mb, _ := loaded2.Get(name)
		if got, want := mb.OleanExportHash, "v1-"+name; got != want {
			t.Fatalf("%s hash = %q, want %q", name, got, want)
		}
	}
	for i := 15; i < 30; i++ {
		name := fmt.Sprintf("Mod.%02d", i)
		mb, _ := loaded2.Get(name)
		if got, want := mb.OleanExportHash, "v2-"+name; got != want {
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
		lA, _ := loaded.Get("Demo.A")
		lB, _ := loaded.Get("Demo.B")
		if lA.OleanExportHash != "pub-a" || lB.OleanExportHash != "pub-b" {
			t.Fatalf("expected merged baseline with Demo.A and Demo.B, got A=%+v B=%+v", lA, lB)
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
		lA, _ := loaded.Get("Demo.A")
		if loaded.Len() != 1 || lA.OleanExportHash != "pub-a" {
			t.Fatalf("timed-out Update must leave existing baseline intact, got len=%d A=%+v", loaded.Len(), lA)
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
			mb, _ := got.Get(m)
			if mb.OleanExportHash == "" || mb.CleanGitHead != want {
				t.Errorf("%s clean commit = %q, want %q (local hash %q)", m, mb.CleanGitHead, want, mb.OleanExportHash)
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
		mb, _ := store.Load(layout).Get(mod)
		return mb.CleanGitHead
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
	if got, ok := loaded.ObservedSourceHash("Demo.B", "Demo.A"); !ok || got != "src-a1" {
		t.Fatalf("ObservedSourceHash(Demo.B, Demo.A) = %q (ok=%v), want src-a1", got, ok)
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

	// Changing resolved SourceHash must trigger a rewrite and update ObservedSourceHash.
	resolved2 := mapsCloneResolved(resolved)
	a := resolved2["Demo.A"]
	a.SourceHash = "src-a2"
	resolved2["Demo.A"] = a
	store.Update(layout, plan, okAll, resolved2)
	if st, err := os.Stat(hashesPath); err != nil || st.ModTime().Equal(past) {
		t.Fatalf("SourceHash change did not rewrite last_hashes.json (err=%v)", err)
	}
	if got, ok := store.Load(layout).ObservedSourceHash("Demo.B", "Demo.A"); !ok || got != "src-a2" {
		t.Fatalf("updated ObservedSourceHash(Demo.B, Demo.A) = %q (ok=%v), want src-a2", got, ok)
	}
}

func TestBaselineStoreNonModuleEmptyAndPartialPrivateExportDeps(t *testing.T) {
	wtDir := t.TempDir()
	layout := &ProjectLayout{OverlayRoot: OverlayDir(wtDir)}
	hashesPath := filepath.Join(wtDir, "last_hashes.json")

	plan := &CheckPlan{
		Layout: layout,
		Levels: [][]PlannedModule{
			{
				{Module: "Demo.A", HasAnalysis: true},
				{Module: "Demo.B", HasAnalysis: true},
			},
			{
				{
					Module:         "Demo.EmptyPriv",
					HasAnalysis:    true,
					LocalDeps:      []string{"Demo.A"},
					TransitiveDeps: []string{"Demo.A"},
				},
				{
					Module:            "Demo.PartialPriv",
					HasAnalysis:       true,
					LocalDeps:         []string{"Demo.A", "Demo.B"},
					TransitiveDeps:    []string{"Demo.A", "Demo.B"},
					PrivateExportDeps: map[string]bool{"Demo.A": true},
				},
			},
		},
	}
	resolved := map[string]ResolvedModuleArtifact{
		"Demo.A":           {Module: "Demo.A", OleanExportHash: "pub-a1", PrivateExportHash: "priv-a1", SourceHash: "src-a1"},
		"Demo.B":           {Module: "Demo.B", OleanExportHash: "pub-b1", PrivateExportHash: "priv-b1", SourceHash: "src-b1"},
		"Demo.EmptyPriv":   {Module: "Demo.EmptyPriv", OleanExportHash: "pub-e1", PrivateExportHash: "priv-e1", SourceHash: "src-e1"},
		"Demo.PartialPriv": {Module: "Demo.PartialPriv", OleanExportHash: "pub-p1", PrivateExportHash: "priv-p1", SourceHash: "src-p1"},
	}
	okAll := map[string]bool{
		"Demo.A":           true,
		"Demo.B":           true,
		"Demo.EmptyPriv":   true,
		"Demo.PartialPriv": true,
	}

	store := NewBaselineStore()
	store.Update(layout, plan, okAll, resolved)
	loaded := NewBaselineStore().Load(layout)
	if got, isPriv, ok := loaded.ObservedExportHash("Demo.EmptyPriv", "Demo.A"); !ok || !isPriv || got != "priv-a1" {
		t.Fatalf("ObservedExportHash(Demo.EmptyPriv, Demo.A) = (%q, %v, %v), want (priv-a1, true, true)", got, isPriv, ok)
	}
	if got, isPriv, ok := loaded.ObservedExportHash("Demo.PartialPriv", "Demo.A"); !ok || !isPriv || got != "priv-a1" {
		t.Fatalf("ObservedExportHash(Demo.PartialPriv, Demo.A) = (%q, %v, %v), want (priv-a1, true, true)", got, isPriv, ok)
	}
	if got, isPriv, ok := loaded.ObservedExportHash("Demo.PartialPriv", "Demo.B"); !ok || !isPriv || got != "priv-b1" {
		t.Fatalf("ObservedExportHash(Demo.PartialPriv, Demo.B) = (%q, %v, %v), want (priv-b1, true, true)", got, isPriv, ok)
	}

	past := time.Now().Add(-10 * time.Second).Truncate(time.Second)
	if err := os.Chtimes(hashesPath, past, past); err != nil {
		t.Fatal(err)
	}
	_ = store.Load(layout)
	store.Update(layout, plan, okAll, resolved)
	if st, err := os.Stat(hashesPath); err != nil || !st.ModTime().Equal(past) {
		t.Fatalf("no-op Update rewrote last_hashes.json (err=%v)", err)
	}

	resolved2 := mapsCloneResolved(resolved)
	a := resolved2["Demo.A"]
	a.PrivateExportHash = "priv-a2"
	resolved2["Demo.A"] = a
	store.Update(layout, plan, map[string]bool{"Demo.A": true}, resolved2)
	headers := map[string]ParsedHeader{
		"Demo.A":           {IsModule: false},
		"Demo.B":           {IsModule: false},
		"Demo.EmptyPriv":   {IsModule: false, Imports: []leanlex.ImportSpec{{Module: "Demo.A"}}},
		"Demo.PartialPriv": {IsModule: false, Imports: []leanlex.ImportSpec{{Module: "Demo.A"}, {Module: "Demo.B"}}},
	}
	rd := buildTestRevDepsFromHeaders(headers, nil)
	planA := &CheckPlan{Layout: layout, Levels: [][]PlannedModule{{{Module: "Demo.A", AbsFile: "/ws/Demo/A.lean", HasAnalysis: true}}}}
	snapStale := NewBaselineStore().Load(layout)
	_, staleMods, err := NextRippleTargets(planA, snapStale, map[string]ResolvedModuleArtifact{"Demo.A": a}, &rd, nil, nil)
	if err != nil || !slices.Contains(staleMods, "Demo.EmptyPriv") || !slices.Contains(staleMods, "Demo.PartialPriv") {
		t.Fatalf("stale non-module consumers missed after private-only Demo.A advance: mods=%v err=%v", staleMods, err)
	}

	store.Update(layout, plan, okAll, resolved2)
	if st, err := os.Stat(hashesPath); err != nil || st.ModTime().Equal(past) {
		t.Fatalf("PrivateExportHash change did not rewrite last_hashes.json (err=%v)", err)
	}
	loaded2 := NewBaselineStore().Load(layout)
	if got, isPriv, ok := loaded2.ObservedExportHash("Demo.EmptyPriv", "Demo.A"); !ok || !isPriv || got != "priv-a2" {
		t.Fatalf("updated ObservedExportHash(Demo.EmptyPriv, Demo.A) = (%q, %v, %v), want (priv-a2, true, true)", got, isPriv, ok)
	}
}

func TestBaselineStorePartialPlanPreservesTransitiveObservations(t *testing.T) {
	wtDir := t.TempDir()
	layout := &ProjectLayout{OverlayRoot: OverlayDir(wtDir)}
	hashesPath := filepath.Join(wtDir, "last_hashes.json")

	partialPlan := &CheckPlan{
		Layout: layout,
		Levels: [][]PlannedModule{
			{
				{
					Module:            "Demo.C",
					AbsFile:           "/ws/Demo/C.lean",
					HasAnalysis:       true,
					Header:            ParsedHeader{IsModule: false, Imports: []leanlex.ImportSpec{{Module: "Demo.B"}}},
					LocalDeps:         []string{"Demo.B"},
					TransitiveDeps:    []string{"Demo.A", "Demo.B"},
					PrivateExportDeps: map[string]bool{"Demo.A": true, "Demo.B": true},
					InspectsAxioms:    true,
					PrintsProofs:      true,
				},
			},
		},
	}
	res1 := map[string]ResolvedModuleArtifact{
		"Demo.A": {Module: "Demo.A", OleanExportHash: "pub-a1", PrivateExportHash: "priv-a1", AxiomDigest: "ax-a1", SourceHash: "src-a1"},
		"Demo.B": {Module: "Demo.B", OleanExportHash: "pub-b1", PrivateExportHash: "priv-b1", AxiomDigest: "ax-b1", SourceHash: "src-b1"},
		"Demo.C": {Module: "Demo.C", OleanExportHash: "pub-c1", PrivateExportHash: "priv-c1", AxiomDigest: "ax-c1", SourceHash: "src-c1"},
	}

	store := NewBaselineStore()
	store.Update(layout, partialPlan, map[string]bool{"Demo.C": true}, res1)
	snap := NewBaselineStore().Load(layout)
	if h, isPriv, ok := snap.ObservedExportHash("Demo.C", "Demo.A"); !ok || !isPriv || h != "priv-a1" {
		t.Fatalf("cold partial ObservedExportHash(Demo.C, Demo.A) = (%q, %v, %v), want (priv-a1, true, true)", h, isPriv, ok)
	}
	if h, ok := snap.ObservedAxiomDigest("Demo.C", "Demo.A"); !ok || h != "ax-a1" {
		t.Fatalf("cold partial ObservedAxiomDigest(Demo.C, Demo.A) = (%q, %v), want (ax-a1, true)", h, ok)
	}
	if h, ok := snap.ObservedSourceHash("Demo.C", "Demo.A"); !ok || h != "src-a1" {
		t.Fatalf("cold partial ObservedSourceHash(Demo.C, Demo.A) = (%q, %v), want (src-a1, true)", h, ok)
	}

	past := time.Now().Add(-10 * time.Second).Truncate(time.Second)
	if err := os.Chtimes(hashesPath, past, past); err != nil {
		t.Fatal(err)
	}
	_ = store.Load(layout)
	store.Update(layout, partialPlan, map[string]bool{"Demo.C": true}, res1)
	if st, err := os.Stat(hashesPath); err != nil || !st.ModTime().Equal(past) {
		t.Fatalf("no-op partial Update rewrote last_hashes.json (err=%v)", err)
	}

	headers := map[string]ParsedHeader{
		"Demo.A": {IsModule: false},
		"Demo.B": {IsModule: false, Imports: []leanlex.ImportSpec{{Module: "Demo.A"}}},
		"Demo.C": {IsModule: false, Imports: []leanlex.ImportSpec{{Module: "Demo.B"}}},
	}
	rd := buildTestRevDepsFromHeaders(headers, map[string]bool{"Demo.C": true})
	rd.PrintsProofs = map[string]bool{"Demo.C": true}
	resA2 := mapsCloneResolved(res1)
	a2 := resA2["Demo.A"]
	a2.PrivateExportHash = "priv-a2"
	resA2["Demo.A"] = a2
	planA := &CheckPlan{
		Layout: layout,
		Levels: [][]PlannedModule{{{Module: "Demo.A", AbsFile: "/ws/Demo/A.lean", HasAnalysis: true}}},
	}
	_, mods, err := NextRippleTargets(planA, snap, map[string]ResolvedModuleArtifact{"Demo.A": a2}, &rd, nil, nil)
	if err != nil || !slices.Contains(mods, "Demo.C") {
		t.Fatalf("stale Demo.C not promoted on Demo.A private change: mods=%v err=%v", mods, err)
	}

	wtDir2 := t.TempDir()
	layout2 := &ProjectLayout{OverlayRoot: OverlayDir(wtDir2)}
	nodes := map[string]*PlannedModule{
		"Demo.A": {Module: "Demo.A", AbsFile: "/ws/Demo/A.lean", HasAnalysis: true, Header: headers["Demo.A"]},
		"Demo.B": {Module: "Demo.B", AbsFile: "/ws/Demo/B.lean", HasAnalysis: true, Header: headers["Demo.B"], LocalDeps: []string{"Demo.A"}},
		"Demo.C": {Module: "Demo.C", AbsFile: "/ws/Demo/C.lean", HasAnalysis: true, Header: headers["Demo.C"], LocalDeps: []string{"Demo.B"}, InspectsAxioms: true, PrintsProofs: true},
	}
	lvls, err := levelModuleGraph(nodes)
	if err != nil {
		t.Fatal(err)
	}
	fullPlan := &CheckPlan{Layout: layout2, Levels: make([][]PlannedModule, len(lvls))}
	for i, names := range lvls {
		for _, m := range names {
			fullPlan.Levels[i] = append(fullPlan.Levels[i], *nodes[m])
		}
	}
	store2 := NewBaselineStore()
	store2.Update(layout2, fullPlan, map[string]bool{"Demo.A": true, "Demo.B": true, "Demo.C": true}, res1)
	res2 := map[string]ResolvedModuleArtifact{
		"Demo.A": {Module: "Demo.A", OleanExportHash: "pub-a2", PrivateExportHash: "priv-a2", AxiomDigest: "ax-a2", SourceHash: "src-a2"},
		"Demo.B": {Module: "Demo.B", OleanExportHash: "pub-b2", PrivateExportHash: "priv-b2", AxiomDigest: "ax-b2", SourceHash: "src-b2"},
		"Demo.C": {Module: "Demo.C", OleanExportHash: "pub-c2", PrivateExportHash: "priv-c2", AxiomDigest: "ax-c2", SourceHash: "src-c2"},
	}
	partialPlan2 := &CheckPlan{Layout: layout2, Levels: partialPlan.Levels}
	store2.Update(layout2, partialPlan2, map[string]bool{"Demo.C": true}, res2)
	snap2 := NewBaselineStore().Load(layout2)
	if h, isPriv, ok := snap2.ObservedExportHash("Demo.C", "Demo.A"); !ok || !isPriv || h != "priv-a2" {
		t.Fatalf("post-full partial ObservedExportHash(Demo.C, Demo.A) = (%q, %v, %v), want (priv-a2, true, true)", h, isPriv, ok)
	}
	if h, ok := snap2.ObservedAxiomDigest("Demo.C", "Demo.A"); !ok || h != "ax-a2" {
		t.Fatalf("post-full partial ObservedAxiomDigest(Demo.C, Demo.A) = (%q, %v), want (ax-a2, true)", h, ok)
	}
	if h, ok := snap2.ObservedSourceHash("Demo.C", "Demo.A"); !ok || h != "src-a2" {
		t.Fatalf("post-full partial ObservedSourceHash(Demo.C, Demo.A) = (%q, %v), want (src-a2, true)", h, ok)
	}

	store2.Update(layout2, fullPlan, map[string]bool{"Demo.A": true, "Demo.B": true, "Demo.C": true}, res2)
	rawFull, ok := store2.readFile(filepath.Join(wtDir2, "last_hashes.json"))
	if !ok {
		t.Fatal("failed to read re-compacted baseline")
	}
	if rawFull.Modules["Demo.C"].CheckedGen == 0 || rawFull.Modules["Demo.C"].hasOverrides() {
		t.Fatalf("expected full plan to re-compact Demo.C, got %+v", rawFull.Modules["Demo.C"])
	}

	wtDir3 := t.TempDir()
	layout3 := &ProjectLayout{OverlayRoot: OverlayDir(wtDir3)}
	modPartialPlan := &CheckPlan{
		Layout: layout3,
		Levels: [][]PlannedModule{
			{
				{
					Module:            "Demo.C",
					AbsFile:           "/ws/Demo/C.lean",
					HasAnalysis:       true,
					Header:            ParsedHeader{IsModule: true, Imports: []leanlex.ImportSpec{{Module: "Demo.B", ImportAll: true}}},
					LocalDeps:         []string{"Demo.B"},
					TransitiveDeps:    []string{"Demo.A", "Demo.B"},
					PrivateExportDeps: map[string]bool{"Demo.A": true, "Demo.B": true},
				},
			},
		},
	}
	NewBaselineStore().Update(layout3, modPartialPlan, map[string]bool{"Demo.C": true}, res1)
	snap3 := NewBaselineStore().Load(layout3)
	if h, isPriv, ok := snap3.ObservedExportHash("Demo.C", "Demo.A"); !ok || !isPriv || h != "priv-a1" {
		t.Fatalf("module partial ObservedExportHash(Demo.C, Demo.A) = (%q, %v, %v), want (priv-a1, true, true)", h, isPriv, ok)
	}

	wtDir4 := t.TempDir()
	layout4 := &ProjectLayout{OverlayRoot: OverlayDir(wtDir4)}
	hashesPath4 := filepath.Join(wtDir4, "last_hashes.json")
	fullPlan4 := &CheckPlan{Layout: layout4, Levels: fullPlan.Levels}
	store4 := NewBaselineStore()
	store4.Update(layout4, fullPlan4, map[string]bool{"Demo.A": true, "Demo.B": true, "Demo.C": true}, res1)
	resMissingB := map[string]ResolvedModuleArtifact{
		"Demo.A": res2["Demo.A"],
		"Demo.C": res2["Demo.C"],
	}
	store4.Update(layout4, fullPlan4, map[string]bool{"Demo.C": true}, resMissingB)
	snap4 := NewBaselineStore().Load(layout4)
	if h, isPriv, ok := snap4.ObservedExportHash("Demo.C", "Demo.A"); !ok || !isPriv || h != "priv-a2" {
		t.Fatalf("missing-intermediate ObservedExportHash(Demo.C, Demo.A) = (%q, %v, %v), want (priv-a2, true, true)", h, isPriv, ok)
	}
	if h, _, ok := snap4.ObservedExportHash("Demo.C", "Demo.B"); ok || h != "" {
		t.Fatalf("missing-intermediate ObservedExportHash(Demo.C, Demo.B) = (%q, %v), want empty", h, ok)
	}
	past4 := time.Now().Add(-10 * time.Second).Truncate(time.Second)
	if err := os.Chtimes(hashesPath4, past4, past4); err != nil {
		t.Fatal(err)
	}
	_ = store4.Load(layout4)
	store4.Update(layout4, fullPlan4, map[string]bool{"Demo.C": true}, resMissingB)
	if st, err := os.Stat(hashesPath4); err != nil || !st.ModTime().Equal(past4) {
		t.Fatalf("no-op Update with missing resolved dep rewrote last_hashes.json (err=%v)", err)
	}
}

func TestBaselineStoreGCHashHistoryIsFieldSensitive(t *testing.T) {
	t.Run("non_module_chain_source_only_edits_without_proof_printers", func(t *testing.T) {
		plan, okMods, resolved := buildSyntheticChainPlan(16, false)
		wtDir := t.TempDir()
		layout := &ProjectLayout{OverlayRoot: OverlayDir(wtDir)}
		plan.Layout = layout
		hashesPath := filepath.Join(wtDir, "last_hashes.json")

		store := NewBaselineStore()
		store.Update(layout, plan, okMods, resolved)

		edited := mapsCloneResolved(resolved)
		for k := 1; k < 16; k++ {
			r0 := edited["Demo.C0000"]
			r0.SourceHash = fmt.Sprintf("src-edit-%d", k)
			edited["Demo.C0000"] = r0
			mod := fmt.Sprintf("Demo.C%04d", k)
			rk := edited[mod]
			rk.SourceHash = fmt.Sprintf("src-consumer-%d", k)
			edited[mod] = rk
			store.Update(layout, plan, map[string]bool{"Demo.C0000": true, mod: true}, edited)
		}

		raw, ok := store.readFile(hashesPath)
		if !ok {
			t.Fatal("failed to read last_hashes.json")
		}
		if len(raw.Modules["Demo.C0000"].HashHistory) != 0 {
			t.Fatalf("expected zero HashHistory spans after source-only edits with no proof printers, got %d: %+v",
				len(raw.Modules["Demo.C0000"].HashHistory), raw.Modules["Demo.C0000"].HashHistory)
		}
	})

	t.Run("non_module_chain_single_proof_printer_retains_one_span", func(t *testing.T) {
		plan, okMods, resolved := buildSyntheticChainPlan(12, false)
		plan.Levels[5][0].PrintsProofs = true
		wtDir := t.TempDir()
		layout := &ProjectLayout{OverlayRoot: OverlayDir(wtDir)}
		plan.Layout = layout
		hashesPath := filepath.Join(wtDir, "last_hashes.json")

		store := NewBaselineStore()
		store.Update(layout, plan, okMods, resolved)

		edited := mapsCloneResolved(resolved)
		for k := 1; k < 12; k++ {
			r0 := edited["Demo.C0000"]
			r0.SourceHash = fmt.Sprintf("src-edit-%d", k)
			edited["Demo.C0000"] = r0
			mod := fmt.Sprintf("Demo.C%04d", k)
			rk := edited[mod]
			rk.SourceHash = fmt.Sprintf("src-consumer-%d", k)
			edited[mod] = rk
			store.Update(layout, plan, map[string]bool{"Demo.C0000": true, mod: true}, edited)
		}

		raw, ok := store.readFile(hashesPath)
		if !ok {
			t.Fatal("failed to read last_hashes.json")
		}
		if len(raw.Modules["Demo.C0000"].HashHistory) != 1 {
			t.Fatalf("expected exactly 1 HashHistory span for single proof printer, got %d: %+v",
				len(raw.Modules["Demo.C0000"].HashHistory), raw.Modules["Demo.C0000"].HashHistory)
		}
		snap := NewBaselineStore().Load(layout)
		if got, ok := snap.ObservedSourceHash("Demo.C0005", "Demo.C0000"); !ok || got != "src-edit-5" {
			t.Fatalf("ObservedSourceHash(Demo.C0005, Demo.C0000) = (%q, %v), want (src-edit-5, true)", got, ok)
		}
		if got, isPriv, ok := snap.ObservedExportHash("Demo.C0011", "Demo.C0000"); !ok || !isPriv || got != resolved["Demo.C0000"].PrivateExportHash {
			t.Fatalf("ObservedExportHash(Demo.C0011, Demo.C0000) = (%q, %v, %v), want (%q, true, true)",
				got, isPriv, ok, resolved["Demo.C0000"].PrivateExportHash)
		}
	})

	t.Run("module_chain_private_axiom_source_edits_without_observers", func(t *testing.T) {
		plan, okMods, resolved := buildSyntheticChainPlan(12, true)
		wtDir := t.TempDir()
		layout := &ProjectLayout{OverlayRoot: OverlayDir(wtDir)}
		plan.Layout = layout
		hashesPath := filepath.Join(wtDir, "last_hashes.json")

		store := NewBaselineStore()
		store.Update(layout, plan, okMods, resolved)

		edited := mapsCloneResolved(resolved)
		for k := 1; k < 12; k++ {
			r0 := edited["Demo.C0000"]
			r0.PrivateExportHash = fmt.Sprintf("priv-edit-%d", k)
			r0.AxiomDigest = fmt.Sprintf("ax-edit-%d", k)
			r0.SourceHash = fmt.Sprintf("src-edit-%d", k)
			edited["Demo.C0000"] = r0
			mod := fmt.Sprintf("Demo.C%04d", k)
			rk := edited[mod]
			rk.SourceHash = fmt.Sprintf("src-consumer-%d", k)
			edited[mod] = rk
			store.Update(layout, plan, map[string]bool{"Demo.C0000": true, mod: true}, edited)
		}

		raw, ok := store.readFile(hashesPath)
		if !ok {
			t.Fatal("failed to read last_hashes.json")
		}
		if len(raw.Modules["Demo.C0000"].HashHistory) != 0 {
			t.Fatalf("expected zero HashHistory spans on module chain for unobserved private/axiom/source edits, got %d: %+v",
				len(raw.Modules["Demo.C0000"].HashHistory), raw.Modules["Demo.C0000"].HashHistory)
		}
		snap := NewBaselineStore().Load(layout)
		if got, isPriv, ok := snap.ObservedExportHash("Demo.C0001", "Demo.C0000"); !ok || isPriv || got != resolved["Demo.C0000"].OleanExportHash {
			t.Fatalf("ObservedExportHash(Demo.C0001, Demo.C0000) = (%q, %v, %v), want (%q, false, true)",
				got, isPriv, ok, resolved["Demo.C0000"].OleanExportHash)
		}
	})

	t.Run("sentinel_empty_private_not_merged_with_nonempty_public", func(t *testing.T) {
		f := &baselineFile{
			Version: baselineSchemaVersion,
			Gen:     3,
			Modules: map[string]baselineRecord{
				"A": {
					OleanExportHash:   "pub-3",
					PrivateExportHash: "priv-3",
					CheckedGen:        3,
					HashHistory: []baselineHashSpan{
						{UntilGen: 2},
						{UntilGen: 3, OleanExportHash: "pub-2", PrivateExportHash: "priv-2"},
					},
				},
				"PrivConsumer": {
					OleanExportHash: "pc-1",
					CheckedGen:      1,
					AllDepsPrivate:  true,
					LocalDeps:       []string{"A"},
				},
				"PubConsumer": {
					OleanExportHash: "pubc-2",
					CheckedGen:      2,
					LocalDeps:       []string{"A"},
				},
			},
		}
		gcBaselineFile(f)
		snap := newBaselineSnapshot(f)
		if h, _, ok := snap.ObservedExportHash("PrivConsumer", "A"); ok || h != "" {
			t.Fatalf("PrivConsumer at sentinel gen 1 observed (%q, %v), want empty", h, ok)
		}
		if h, isPriv, ok := snap.ObservedExportHash("PubConsumer", "A"); !ok || isPriv || h != "pub-2" {
			t.Fatalf("PubConsumer at gen 2 observed (%q, %v, %v), want (pub-2, false, true)", h, isPriv, ok)
		}
	})

	t.Run("plain_module_chain_drops_unobserved_deps_history", func(t *testing.T) {
		f := &baselineFile{
			Version: baselineSchemaVersion,
			Gen:     3,
			Modules: map[string]baselineRecord{
				"A": {OleanExportHash: "a1", CheckedGen: 1},
				"B": {
					OleanExportHash: "b1",
					CheckedGen:      2,
					LocalDeps:       []string{"A"},
					DepsHistory: []baselineDepsSpan{
						{UntilGen: 2, LocalDeps: nil},
					},
				},
				"C": {
					OleanExportHash: "c1",
					CheckedGen:      1,
					LocalDeps:       []string{"B"},
				},
			},
		}
		gcBaselineFile(f)
		if len(f.Modules["B"].DepsHistory) != 0 {
			t.Fatalf("expected plain module chain to drop unobserved DepsHistory on B, got %+v", f.Modules["B"].DepsHistory)
		}
	})

	t.Run("retained_import_all_history_preserves_stale_detection", func(t *testing.T) {
		wtDir := t.TempDir()
		layout := &ProjectLayout{OverlayRoot: OverlayDir(wtDir)}
		hInitial := map[string]ParsedHeader{
			"A": {IsModule: true},
			"B": {IsModule: true, Imports: []leanlex.ImportSpec{{Module: "A", ImportAll: true}}},
			"C": {IsModule: true, Imports: []leanlex.ImportSpec{{Module: "B", ImportAll: true}}},
		}
		hDropped := map[string]ParsedHeader{
			"A": {IsModule: true},
			"B": {IsModule: true},
			"C": {IsModule: true, Imports: []leanlex.ImportSpec{{Module: "B", ImportAll: true}}},
		}
		buildPlan := func(hdrs map[string]ParsedHeader) *CheckPlan {
			nodes := make(map[string]*PlannedModule, len(hdrs))
			for mod, hdr := range hdrs {
				var local []string
				for _, imp := range hdr.Imports {
					local = append(local, imp.Module)
				}
				nodes[mod] = &PlannedModule{
					Module:      mod,
					AbsFile:     "/ws/" + mod + ".lean",
					HasAnalysis: true,
					Header:      hdr,
					LocalDeps:   local,
				}
			}
			lvls, err := levelModuleGraph(nodes)
			if err != nil {
				t.Fatal(err)
			}
			p := &CheckPlan{Layout: layout, Levels: make([][]PlannedModule, len(lvls))}
			for i, names := range lvls {
				for _, m := range names {
					p.Levels[i] = append(p.Levels[i], *nodes[m])
				}
			}
			return p
		}
		res1 := map[string]ResolvedModuleArtifact{
			"A": {Module: "A", IsModule: true, OleanExportHash: "pub-a1", PrivateExportHash: "priv-a1", SourceHash: "sa1"},
			"B": {Module: "B", IsModule: true, OleanExportHash: "pub-b1", PrivateExportHash: "priv-b1", SourceHash: "sb1"},
			"C": {Module: "C", IsModule: true, OleanExportHash: "pub-c1", PrivateExportHash: "priv-c1", SourceHash: "sc1"},
		}
		store := NewBaselineStore()
		store.Update(layout, buildPlan(hInitial), map[string]bool{"A": true, "B": true, "C": true}, res1)

		res2 := mapsCloneResolved(res1)
		a2 := res2["A"]
		a2.PrivateExportHash = "priv-a2"
		res2["A"] = a2
		store.Update(layout, buildPlan(hDropped), map[string]bool{"A": true, "B": true}, res2)

		snap := NewBaselineStore().Load(layout)
		rd := buildTestRevDepsFromHeaders(hInitial, nil)
		planA := &CheckPlan{Layout: layout, Levels: [][]PlannedModule{{{Module: "A", AbsFile: "/ws/A.lean", HasAnalysis: true}}}}
		_, mods, err := NextRippleTargets(planA, snap, map[string]ResolvedModuleArtifact{"A": a2}, &rd, nil, nil)
		if err != nil || !slices.Contains(mods, "C") {
			t.Fatalf("stale import-all consumer C missed after B dropped import A: mods=%v err=%v", mods, err)
		}
	})
}

func TestBaselineStoreExplicitFallbackPreservesAllObservations(t *testing.T) {
	t.Run("partial_plan_import_all_without_private_export_deps", func(t *testing.T) {
		wtDir := t.TempDir()
		layout := &ProjectLayout{OverlayRoot: OverlayDir(wtDir)}
		hashesPath := filepath.Join(wtDir, "last_hashes.json")
		partialPlan := &CheckPlan{
			Layout: layout,
			Levels: [][]PlannedModule{
				{
					{
						Module:      "Demo.M",
						AbsFile:     "/ws/Demo/M.lean",
						HasAnalysis: true,
						Header: ParsedHeader{
							IsModule: true,
							Imports:  []leanlex.ImportSpec{{Module: "Demo.B", ImportAll: true}},
						},
						LocalDeps: []string{"Demo.B"},
					},
				},
			},
		}
		res1 := map[string]ResolvedModuleArtifact{
			"Demo.B": {Module: "Demo.B", IsModule: true, OleanExportHash: "pub-b1", PrivateExportHash: "priv-b1"},
			"Demo.M": {Module: "Demo.M", IsModule: true, OleanExportHash: "pub-m1", PrivateExportHash: "priv-m1"},
		}
		store := NewBaselineStore()
		store.Update(layout, partialPlan, map[string]bool{"Demo.M": true}, res1)
		snap := NewBaselineStore().Load(layout)
		if h, isPriv, ok := snap.ObservedExportHash("Demo.M", "Demo.B"); !ok || !isPriv || h != "priv-b1" {
			t.Fatalf("ObservedExportHash(Demo.M, Demo.B) = (%q, %v, %v), want (priv-b1, true, true)", h, isPriv, ok)
		}

		past := time.Now().Add(-10 * time.Second).Truncate(time.Second)
		if err := os.Chtimes(hashesPath, past, past); err != nil {
			t.Fatal(err)
		}
		_ = store.Load(layout)
		store.Update(layout, partialPlan, map[string]bool{"Demo.M": true}, res1)
		if st, err := os.Stat(hashesPath); err != nil || !st.ModTime().Equal(past) {
			t.Fatalf("no-op import-all partial Update rewrote last_hashes.json (err=%v)", err)
		}

		headers := map[string]ParsedHeader{
			"Demo.B": {IsModule: true},
			"Demo.M": {IsModule: true, Imports: []leanlex.ImportSpec{{Module: "Demo.B", ImportAll: true}}},
		}
		rd := buildTestRevDepsFromHeaders(headers, nil)
		b2 := res1["Demo.B"]
		b2.PrivateExportHash = "priv-b2"
		planB := &CheckPlan{Layout: layout, Levels: [][]PlannedModule{{{Module: "Demo.B", AbsFile: "/ws/Demo/B.lean", HasAnalysis: true}}}}
		_, mods, err := NextRippleTargets(planB, snap, map[string]ResolvedModuleArtifact{"Demo.B": b2}, &rd, nil, nil)
		if err != nil || !slices.Contains(mods, "Demo.M") {
			t.Fatalf("private-only Demo.B edit did not ripple to Demo.M: mods=%v err=%v", mods, err)
		}
	})

	t.Run("non_module_transitive_dep_with_empty_or_partial_private_export_deps", func(t *testing.T) {
		wtDir := t.TempDir()
		layout := &ProjectLayout{OverlayRoot: OverlayDir(wtDir)}
		hashesPath := filepath.Join(wtDir, "last_hashes.json")
		plan := &CheckPlan{
			Layout: layout,
			Levels: [][]PlannedModule{
				{{Module: "Demo.A", AbsFile: "/ws/Demo/A.lean", HasAnalysis: true}},
				{{Module: "Demo.B", AbsFile: "/ws/Demo/B.lean", HasAnalysis: true, LocalDeps: []string{"Demo.A"}, TransitiveDeps: []string{"Demo.A"}}},
				{
					{
						Module:         "Demo.CEmpty",
						AbsFile:        "/ws/Demo/CEmpty.lean",
						HasAnalysis:    true,
						LocalDeps:      []string{"Demo.B"},
						TransitiveDeps: []string{"Demo.A", "Demo.B"},
					},
					{
						Module:            "Demo.CPartial",
						AbsFile:           "/ws/Demo/CPartial.lean",
						HasAnalysis:       true,
						LocalDeps:         []string{"Demo.B"},
						TransitiveDeps:    []string{"Demo.A", "Demo.B"},
						PrivateExportDeps: map[string]bool{"Demo.B": true},
					},
				},
			},
		}
		res1 := map[string]ResolvedModuleArtifact{
			"Demo.A":        {Module: "Demo.A", OleanExportHash: "pub-a1", PrivateExportHash: "priv-a1"},
			"Demo.B":        {Module: "Demo.B", OleanExportHash: "pub-b1", PrivateExportHash: "priv-b1"},
			"Demo.CEmpty":   {Module: "Demo.CEmpty", OleanExportHash: "pub-ce1", PrivateExportHash: "priv-ce1"},
			"Demo.CPartial": {Module: "Demo.CPartial", OleanExportHash: "pub-cp1", PrivateExportHash: "priv-cp1"},
		}
		okAll := map[string]bool{"Demo.A": true, "Demo.B": true, "Demo.CEmpty": true, "Demo.CPartial": true}
		store := NewBaselineStore()
		store.Update(layout, plan, okAll, res1)
		snap := NewBaselineStore().Load(layout)
		for _, consumer := range []string{"Demo.CEmpty", "Demo.CPartial"} {
			if h, isPriv, ok := snap.ObservedExportHash(consumer, "Demo.A"); !ok || !isPriv || h != "priv-a1" {
				t.Fatalf("ObservedExportHash(%s, Demo.A) = (%q, %v, %v), want (priv-a1, true, true)", consumer, h, isPriv, ok)
			}
		}

		past := time.Now().Add(-10 * time.Second).Truncate(time.Second)
		if err := os.Chtimes(hashesPath, past, past); err != nil {
			t.Fatal(err)
		}
		_ = store.Load(layout)
		store.Update(layout, plan, okAll, res1)
		if st, err := os.Stat(hashesPath); err != nil || !st.ModTime().Equal(past) {
			t.Fatalf("no-op non-module Update rewrote last_hashes.json (err=%v)", err)
		}

		res2 := mapsCloneResolved(res1)
		a2 := res2["Demo.A"]
		a2.PrivateExportHash = "priv-a2"
		res2["Demo.A"] = a2
		store.Update(layout, plan, map[string]bool{"Demo.A": true}, res2)
		headers := map[string]ParsedHeader{
			"Demo.A":        {IsModule: false},
			"Demo.B":        {IsModule: false, Imports: []leanlex.ImportSpec{{Module: "Demo.A"}}},
			"Demo.CEmpty":   {IsModule: false, Imports: []leanlex.ImportSpec{{Module: "Demo.B"}}},
			"Demo.CPartial": {IsModule: false, Imports: []leanlex.ImportSpec{{Module: "Demo.B"}}},
		}
		rd := buildTestRevDepsFromHeaders(headers, nil)
		planA := &CheckPlan{Layout: layout, Levels: [][]PlannedModule{{{Module: "Demo.A", AbsFile: "/ws/Demo/A.lean", HasAnalysis: true}}}}
		_, mods, err := NextRippleTargets(planA, NewBaselineStore().Load(layout), map[string]ResolvedModuleArtifact{"Demo.A": a2}, &rd, nil, nil)
		if err != nil || !slices.Contains(mods, "Demo.CEmpty") || !slices.Contains(mods, "Demo.CPartial") {
			t.Fatalf("private-only Demo.A edit missed non-module transitive consumers: mods=%v err=%v", mods, err)
		}

		partialWt := t.TempDir()
		partialLayout := &ProjectLayout{OverlayRoot: OverlayDir(partialWt)}
		partialPlan := &CheckPlan{
			Layout: partialLayout,
			Levels: [][]PlannedModule{{plan.Levels[2][0]}},
		}
		NewBaselineStore().Update(partialLayout, partialPlan, map[string]bool{"Demo.CEmpty": true}, res1)
		partialSnap := NewBaselineStore().Load(partialLayout)
		if h, isPriv, ok := partialSnap.ObservedExportHash("Demo.CEmpty", "Demo.A"); !ok || !isPriv || h != "priv-a1" {
			t.Fatalf("partial ObservedExportHash(Demo.CEmpty, Demo.A) = (%q, %v, %v), want (priv-a1, true, true)", h, isPriv, ok)
		}
	})

	t.Run("partial_plan_local_deps_without_transitive_deps_preserves_ax_and_src", func(t *testing.T) {
		wtDir := t.TempDir()
		layout := &ProjectLayout{OverlayRoot: OverlayDir(wtDir)}
		hashesPath := filepath.Join(wtDir, "last_hashes.json")
		partialPlan := &CheckPlan{
			Layout: layout,
			Levels: [][]PlannedModule{
				{
					{
						Module:         "Demo.C",
						AbsFile:        "/ws/Demo/C.lean",
						HasAnalysis:    true,
						LocalDeps:      []string{"Demo.B"},
						InspectsAxioms: true,
						PrintsProofs:   true,
					},
				},
			},
		}
		res := map[string]ResolvedModuleArtifact{
			"Demo.B": {Module: "Demo.B", OleanExportHash: "pub-b1", PrivateExportHash: "priv-b1", AxiomDigest: "ax-b1", SourceHash: "src-b1"},
			"Demo.C": {Module: "Demo.C", OleanExportHash: "pub-c1", PrivateExportHash: "priv-c1", AxiomDigest: "ax-c1", SourceHash: "src-c1"},
		}
		store := NewBaselineStore()
		store.Update(layout, partialPlan, map[string]bool{"Demo.C": true}, res)
		snap := NewBaselineStore().Load(layout)
		if h, ok := snap.ObservedAxiomDigest("Demo.C", "Demo.B"); !ok || h != "ax-b1" {
			t.Fatalf("ObservedAxiomDigest(Demo.C, Demo.B) = (%q, %v), want (ax-b1, true)", h, ok)
		}
		if h, ok := snap.ObservedSourceHash("Demo.C", "Demo.B"); !ok || h != "src-b1" {
			t.Fatalf("ObservedSourceHash(Demo.C, Demo.B) = (%q, %v), want (src-b1, true)", h, ok)
		}

		past := time.Now().Add(-10 * time.Second).Truncate(time.Second)
		if err := os.Chtimes(hashesPath, past, past); err != nil {
			t.Fatal(err)
		}
		_ = store.Load(layout)
		store.Update(layout, partialPlan, map[string]bool{"Demo.C": true}, res)
		if st, err := os.Stat(hashesPath); err != nil || !st.ModTime().Equal(past) {
			t.Fatalf("no-op LocalDeps-only partial Update rewrote last_hashes.json (err=%v)", err)
		}
	})

	t.Run("explicit_fallback_uses_planned_source_hash_when_resolved_empty", func(t *testing.T) {
		wtDir := t.TempDir()
		layout := &ProjectLayout{OverlayRoot: OverlayDir(wtDir)}
		hashesPath := filepath.Join(wtDir, "last_hashes.json")
		srcHashB := Hash256(sha256.Sum256([]byte("theorem b : True := trivial\n")))
		plan := &CheckPlan{
			Layout: layout,
			Levels: [][]PlannedModule{
				{
					{
						Module:      "Demo.B",
						AbsFile:     "/ws/Demo/B.lean",
						HasAnalysis: true,
						SourceHash:  srcHashB,
					},
				},
				{
					{
						Module:         "Demo.C",
						AbsFile:        "/ws/Demo/C.lean",
						HasAnalysis:    true,
						LocalDeps:      []string{"Demo.B", "Demo.Missing"},
						TransitiveDeps: []string{"Demo.B", "Demo.Missing"},
						PrintsProofs:   true,
					},
				},
			},
		}
		res := map[string]ResolvedModuleArtifact{
			"Demo.B": {Module: "Demo.B", OleanExportHash: "pub-b1", PrivateExportHash: "priv-b1"},
			"Demo.C": {Module: "Demo.C", OleanExportHash: "pub-c1", PrivateExportHash: "priv-c1", SourceHash: "src-c1"},
		}
		store := NewBaselineStore()
		store.Update(layout, plan, map[string]bool{"Demo.C": true}, res)
		snap := NewBaselineStore().Load(layout)
		if h, ok := snap.ObservedSourceHash("Demo.C", "Demo.B"); !ok || h != srcHashB.Hex() {
			t.Fatalf("ObservedSourceHash(Demo.C, Demo.B) = (%q, %v), want (%q, true)", h, ok, srcHashB.Hex())
		}

		past := time.Now().Add(-10 * time.Second).Truncate(time.Second)
		if err := os.Chtimes(hashesPath, past, past); err != nil {
			t.Fatal(err)
		}
		_ = store.Load(layout)
		store.Update(layout, plan, map[string]bool{"Demo.C": true}, res)
		if st, err := os.Stat(hashesPath); err != nil || !st.ModTime().Equal(past) {
			t.Fatalf("no-op planned-SourceHash explicit Update rewrote last_hashes.json (err=%v)", err)
		}
	})

	t.Run("partial_update_removing_resolved_dep_invalidates_compact_ax_and_src", func(t *testing.T) {
		wtDir := t.TempDir()
		layout := &ProjectLayout{OverlayRoot: OverlayDir(wtDir)}
		plan := &CheckPlan{
			Layout: layout,
			Levels: [][]PlannedModule{
				{{Module: "Demo.A", AbsFile: "/ws/Demo/A.lean", HasAnalysis: true, Header: ParsedHeader{IsModule: true}}},
				{{Module: "Demo.B", AbsFile: "/ws/Demo/B.lean", HasAnalysis: true, Header: ParsedHeader{IsModule: true}, LocalDeps: []string{"Demo.A"}}},
				{{Module: "Demo.C", AbsFile: "/ws/Demo/C.lean", HasAnalysis: true, Header: ParsedHeader{IsModule: true}, LocalDeps: []string{"Demo.B"}, InspectsAxioms: true, PrintsProofs: true}},
			},
		}
		resFull := map[string]ResolvedModuleArtifact{
			"Demo.A": {Module: "Demo.A", IsModule: true, OleanExportHash: "pub-a1", PrivateExportHash: "priv-a1", AxiomDigest: "ax-a1", SourceHash: "src-a1"},
			"Demo.B": {Module: "Demo.B", IsModule: true, OleanExportHash: "pub-b1", PrivateExportHash: "priv-b1", AxiomDigest: "ax-b1", SourceHash: "src-b1"},
			"Demo.C": {Module: "Demo.C", IsModule: true, OleanExportHash: "pub-c1", PrivateExportHash: "priv-c1", AxiomDigest: "ax-c1", SourceHash: "src-c1"},
		}
		store := NewBaselineStore()
		store.Update(layout, plan, map[string]bool{"Demo.A": true, "Demo.B": true, "Demo.C": true}, resFull)

		resPartial := map[string]ResolvedModuleArtifact{
			"Demo.B": resFull["Demo.B"],
			"Demo.C": resFull["Demo.C"],
		}
		store.Update(layout, plan, map[string]bool{"Demo.C": true}, resPartial)
		snap := NewBaselineStore().Load(layout)
		if h, ok := snap.ObservedAxiomDigest("Demo.C", "Demo.A"); ok || h != "" {
			t.Fatalf("ObservedAxiomDigest(Demo.C, Demo.A) = (%q, %v), want empty after removing Demo.A from resolved", h, ok)
		}
		if h, ok := snap.ObservedSourceHash("Demo.C", "Demo.A"); ok || h != "" {
			t.Fatalf("ObservedSourceHash(Demo.C, Demo.A) = (%q, %v), want empty after removing Demo.A from resolved", h, ok)
		}
		if h, ok := snap.ObservedAxiomDigest("Demo.C", "Demo.B"); !ok || h != "ax-b1" {
			t.Fatalf("ObservedAxiomDigest(Demo.C, Demo.B) = (%q, %v), want (ax-b1, true)", h, ok)
		}
		if h, ok := snap.ObservedSourceHash("Demo.C", "Demo.B"); !ok || h != "src-b1" {
			t.Fatalf("ObservedSourceHash(Demo.C, Demo.B) = (%q, %v), want (src-b1, true)", h, ok)
		}
	})

	t.Run("intermediate_transitive_only_dep_preserved_in_explicit_fallback", func(t *testing.T) {
		wtDir := t.TempDir()
		layout := &ProjectLayout{OverlayRoot: OverlayDir(wtDir)}
		hashesPath := filepath.Join(wtDir, "last_hashes.json")
		plan := &CheckPlan{
			Layout: layout,
			Levels: [][]PlannedModule{
				{{Module: "Demo.B", AbsFile: "/ws/Demo/B.lean", HasAnalysis: true, TransitiveDeps: []string{"Demo.A"}}},
				{{Module: "Demo.C", AbsFile: "/ws/Demo/C.lean", HasAnalysis: true, LocalDeps: []string{"Demo.B"}, InspectsAxioms: true, PrintsProofs: true}},
			},
		}
		res := map[string]ResolvedModuleArtifact{
			"Demo.A": {Module: "Demo.A", OleanExportHash: "pub-a1", PrivateExportHash: "priv-a1", AxiomDigest: "ax-a1", SourceHash: "src-a1"},
			"Demo.B": {Module: "Demo.B", OleanExportHash: "pub-b1", PrivateExportHash: "priv-b1", AxiomDigest: "ax-b1", SourceHash: "src-b1"},
			"Demo.C": {Module: "Demo.C", OleanExportHash: "pub-c1", PrivateExportHash: "priv-c1", AxiomDigest: "ax-c1", SourceHash: "src-c1"},
		}
		store := NewBaselineStore()
		store.Update(layout, plan, map[string]bool{"Demo.C": true}, res)
		snap := NewBaselineStore().Load(layout)
		if h, isPriv, ok := snap.ObservedExportHash("Demo.C", "Demo.A"); !ok || !isPriv || h != "priv-a1" {
			t.Fatalf("ObservedExportHash(Demo.C, Demo.A) = (%q, %v, %v), want (priv-a1, true, true)", h, isPriv, ok)
		}
		if h, ok := snap.ObservedAxiomDigest("Demo.C", "Demo.A"); !ok || h != "ax-a1" {
			t.Fatalf("ObservedAxiomDigest(Demo.C, Demo.A) = (%q, %v), want (ax-a1, true)", h, ok)
		}
		if h, ok := snap.ObservedSourceHash("Demo.C", "Demo.A"); !ok || h != "src-a1" {
			t.Fatalf("ObservedSourceHash(Demo.C, Demo.A) = (%q, %v), want (src-a1, true)", h, ok)
		}

		past := time.Now().Add(-10 * time.Second).Truncate(time.Second)
		if err := os.Chtimes(hashesPath, past, past); err != nil {
			t.Fatal(err)
		}
		_ = store.Load(layout)
		store.Update(layout, plan, map[string]bool{"Demo.C": true}, res)
		if st, err := os.Stat(hashesPath); err != nil || !st.ModTime().Equal(past) {
			t.Fatalf("no-op intermediate-TransitiveDeps Update rewrote last_hashes.json (err=%v)", err)
		}
	})

	t.Run("partial_module_import_all_with_transitive_dep_and_empty_local_deps", func(t *testing.T) {
		wtDir := t.TempDir()
		layout := &ProjectLayout{OverlayRoot: OverlayDir(wtDir)}
		hashesPath := filepath.Join(wtDir, "last_hashes.json")
		partialPlan := &CheckPlan{
			Layout: layout,
			Levels: [][]PlannedModule{
				{
					{
						Module:      "Demo.M",
						AbsFile:     "/ws/Demo/M.lean",
						HasAnalysis: true,
						Header: ParsedHeader{
							IsModule: true,
							Imports:  []leanlex.ImportSpec{{Module: "Demo.B", ImportAll: true}},
						},
						TransitiveDeps: []string{"Demo.B"},
					},
				},
			},
		}
		res := map[string]ResolvedModuleArtifact{
			"Demo.B": {Module: "Demo.B", IsModule: true, OleanExportHash: "pub-b1", PrivateExportHash: "priv-b1"},
			"Demo.M": {Module: "Demo.M", IsModule: true, OleanExportHash: "pub-m1", PrivateExportHash: "priv-m1"},
		}
		store := NewBaselineStore()
		store.Update(layout, partialPlan, map[string]bool{"Demo.M": true}, res)
		snap := NewBaselineStore().Load(layout)
		if h, isPriv, ok := snap.ObservedExportHash("Demo.M", "Demo.B"); !ok || !isPriv || h != "priv-b1" {
			t.Fatalf("ObservedExportHash(Demo.M, Demo.B) = (%q, %v, %v), want (priv-b1, true, true)", h, isPriv, ok)
		}

		past := time.Now().Add(-10 * time.Second).Truncate(time.Second)
		if err := os.Chtimes(hashesPath, past, past); err != nil {
			t.Fatal(err)
		}
		_ = store.Load(layout)
		store.Update(layout, partialPlan, map[string]bool{"Demo.M": true}, res)
		if st, err := os.Stat(hashesPath); err != nil || !st.ModTime().Equal(past) {
			t.Fatalf("no-op import-all TransitiveDeps-only partial Update rewrote last_hashes.json (err=%v)", err)
		}
	})
}

func TestBaselineStoreGCHashHistoryExcludesExplicitOverrides(t *testing.T) {
	t.Run("overridden_private_axiom_and_source_drops_unused_spans", func(t *testing.T) {
		f := &baselineFile{
			Version: baselineSchemaVersion,
			Gen:     10,
			Modules: map[string]baselineRecord{
				"Base": {
					OleanExportHash:   "pub-10",
					PrivateExportHash: "priv-10",
					AxiomDigest:       "ax-10",
					SourceHash:        "src-10",
					CheckedGen:        10,
					HashHistory: []baselineHashSpan{
						{UntilGen: 2, OleanExportHash: "pub-1", PrivateExportHash: "priv-1", AxiomDigest: "ax-1", SourceHash: "src-1"},
						{UntilGen: 3, OleanExportHash: "pub-2", PrivateExportHash: "priv-2", AxiomDigest: "ax-2", SourceHash: "src-2"},
						{UntilGen: 4, OleanExportHash: "pub-3", PrivateExportHash: "priv-3", AxiomDigest: "ax-3", SourceHash: "src-3"},
						{UntilGen: 5, OleanExportHash: "pub-4", PrivateExportHash: "priv-4", AxiomDigest: "ax-4", SourceHash: "src-4"},
					},
				},
				"Mid": {
					OleanExportHash:   "pub-m",
					PrivateExportHash: "priv-m",
					CheckedGen:        1,
					LocalDeps:         []string{"Base"},
					ImportAllDeps:     []string{"Base"},
					UpstreamExportHashes: map[string]string{
						"Base": "override-mid",
					},
					PrivateExportDeps: map[string]bool{
						"Base": true,
					},
				},
				"NonMod": {
					OleanExportHash: "pub-nm",
					CheckedGen:      2,
					AllDepsPrivate:  true,
					InspectsAxioms:  true,
					PrintsProofs:    true,
					LocalDeps:       []string{"Mid"},
					UpstreamExportHashes: map[string]string{
						"Base": "override-nm-priv",
					},
					PrivateExportDeps: map[string]bool{
						"Base": true,
					},
					UpstreamAxiomDigests: map[string]string{
						"Base": "override-nm-ax",
					},
					UpstreamSourceHashes: map[string]string{
						"Base": "override-nm-src",
					},
				},
				"ImpAll": {
					OleanExportHash: "pub-ia",
					CheckedGen:      3,
					ImportAllDeps:   []string{"Mid"},
					LocalDeps:       []string{"Mid"},
					UpstreamExportHashes: map[string]string{
						"Base": "override-ia-priv",
					},
					PrivateExportDeps: map[string]bool{
						"Base": true,
					},
				},
				"Inspector": {
					OleanExportHash: "pub-ins",
					CheckedGen:      4,
					InspectsAxioms:  true,
					PrintsProofs:    true,
					LocalDeps:       []string{"Mid"},
					UpstreamAxiomDigests: map[string]string{
						"Base": "override-ins-ax",
					},
					UpstreamSourceHashes: map[string]string{
						"Base": "override-ins-src",
					},
				},
			},
		}
		gcBaselineFile(f)
		if len(f.Modules["Base"].HashHistory) != 0 {
			t.Fatalf("expected Base HashHistory pruned when every consumer overrides Base, got %+v", f.Modules["Base"].HashHistory)
		}
		snap := newBaselineSnapshot(f)
		if h, isPriv, ok := snap.ObservedExportHash("NonMod", "Base"); !ok || !isPriv || h != "override-nm-priv" {
			t.Fatalf("NonMod->Base export = (%q, %v, %v), want (override-nm-priv, true, true)", h, isPriv, ok)
		}
		if h, ok := snap.ObservedAxiomDigest("Inspector", "Base"); !ok || h != "override-ins-ax" {
			t.Fatalf("Inspector->Base axiom = (%q, %v), want (override-ins-ax, true)", h, ok)
		}
		if h, ok := snap.ObservedSourceHash("Inspector", "Base"); !ok || h != "override-ins-src" {
			t.Fatalf("Inspector->Base source = (%q, %v), want (override-ins-src, true)", h, ok)
		}
	})

	t.Run("same_gen_mixed_overrides_preserves_unoverridden_and_deps_history", func(t *testing.T) {
		f := &baselineFile{
			Version: baselineSchemaVersion,
			Gen:     2,
			Modules: map[string]baselineRecord{
				"A": {
					OleanExportHash:   "pub-a2",
					PrivateExportHash: "priv-a2",
					CheckedGen:        2,
					HashHistory: []baselineHashSpan{
						{UntilGen: 2, OleanExportHash: "pub-a1", PrivateExportHash: "priv-a1"},
					},
				},
				"B": {
					OleanExportHash:   "pub-b2",
					PrivateExportHash: "priv-b2",
					CheckedGen:        2,
					HashHistory: []baselineHashSpan{
						{UntilGen: 2, OleanExportHash: "pub-b1", PrivateExportHash: "priv-b1"},
					},
					DepsHistory: []baselineDepsSpan{
						{UntilGen: 2, LocalDeps: []string{"A"}},
					},
				},
				"X": {
					OleanExportHash:   "pub-x2",
					PrivateExportHash: "priv-x2",
					CheckedGen:        2,
					HashHistory: []baselineHashSpan{
						{UntilGen: 2, OleanExportHash: "pub-x1", PrivateExportHash: "priv-x1"},
					},
				},
				"C1": {
					OleanExportHash: "c1",
					CheckedGen:      1,
					AllDepsPrivate:  true,
					LocalDeps:       []string{"B"},
					UpstreamExportHashes: map[string]string{
						"A": "ov-a",
						"B": "ov-b1",
					},
					PrivateExportDeps: map[string]bool{"A": true, "B": true},
				},
				"C2": {
					OleanExportHash: "c2",
					CheckedGen:      1,
					AllDepsPrivate:  true,
					LocalDeps:       []string{"B"},
					UpstreamExportHashes: map[string]string{
						"B": "ov-b2",
					},
					PrivateExportDeps: map[string]bool{"B": true},
				},
				"C3": {
					OleanExportHash: "c3",
					CheckedGen:      1,
					AllDepsPrivate:  true,
					LocalDeps:       []string{"X"},
					UpstreamExportHashes: map[string]string{
						"X": "ov-x",
					},
					PrivateExportDeps: map[string]bool{"X": true},
				},
			},
		}
		gcBaselineFile(f)
		if len(f.Modules["A"].HashHistory) != 1 {
			t.Fatalf("expected A HashHistory retained for unoverridden C2, got %+v", f.Modules["A"].HashHistory)
		}
		if len(f.Modules["B"].HashHistory) != 0 {
			t.Fatalf("expected B HashHistory pruned when both C1 and C2 override B, got %+v", f.Modules["B"].HashHistory)
		}
		if len(f.Modules["B"].DepsHistory) != 1 {
			t.Fatalf("expected B DepsHistory retained so C2 reaches A at gen 1, got %+v", f.Modules["B"].DepsHistory)
		}
		if len(f.Modules["X"].HashHistory) != 0 {
			t.Fatalf("expected X HashHistory pruned when sole consumer C3 overrides X, got %+v", f.Modules["X"].HashHistory)
		}
		snap := newBaselineSnapshot(f)
		if h, isPriv, ok := snap.ObservedExportHash("C2", "A"); !ok || !isPriv || h != "priv-a1" {
			t.Fatalf("C2->A = (%q, %v, %v), want (priv-a1, true, true)", h, isPriv, ok)
		}
		if h, isPriv, ok := snap.ObservedExportHash("C1", "A"); !ok || !isPriv || h != "ov-a" {
			t.Fatalf("C1->A = (%q, %v, %v), want (ov-a, true, true)", h, isPriv, ok)
		}
		if h, isPriv, ok := snap.ObservedExportHash("C2", "B"); !ok || !isPriv || h != "ov-b2" {
			t.Fatalf("C2->B = (%q, %v, %v), want (ov-b2, true, true)", h, isPriv, ok)
		}
	})

	t.Run("disjoint_overridden_chains_and_cycle_same_gen", func(t *testing.T) {
		const chainLen = 400
		mods := make(map[string]baselineRecord, 2*chainLen+5)
		ov1 := make(map[string]string, chainLen)
		priv1 := make(map[string]bool, chainLen)
		ov2 := make(map[string]string, chainLen)
		priv2 := make(map[string]bool, chainLen)
		for i := range chainLen {
			aName := fmt.Sprintf("ChainA.%04d", i)
			bName := fmt.Sprintf("ChainB.%04d", i)
			var aDeps, bDeps []string
			if i > 0 {
				aDeps = []string{fmt.Sprintf("ChainA.%04d", i-1)}
				bDeps = []string{fmt.Sprintf("ChainB.%04d", i-1)}
			} else {
				aDeps = []string{"SharedLeaf"}
				bDeps = []string{"SharedLeaf"}
			}
			mods[aName] = baselineRecord{
				OleanExportHash:   "pub2",
				PrivateExportHash: "priv2",
				CheckedGen:        2,
				LocalDeps:         aDeps,
				HashHistory:       []baselineHashSpan{{UntilGen: 2, OleanExportHash: "pub1", PrivateExportHash: "priv1"}},
			}
			mods[bName] = baselineRecord{
				OleanExportHash:   "pub2",
				PrivateExportHash: "priv2",
				CheckedGen:        2,
				LocalDeps:         bDeps,
				HashHistory:       []baselineHashSpan{{UntilGen: 2, OleanExportHash: "pub1", PrivateExportHash: "priv1"}},
			}
			ov1[aName] = "ov-a"
			priv1[aName] = true
			ov2[bName] = "ov-b"
			priv2[bName] = true
		}
		ov1["SharedLeaf"] = "ov-shared"
		priv1["SharedLeaf"] = true
		mods["SharedLeaf"] = baselineRecord{
			OleanExportHash:   "pub-s2",
			PrivateExportHash: "priv-s2",
			CheckedGen:        2,
			HashHistory:       []baselineHashSpan{{UntilGen: 2, OleanExportHash: "pub-s1", PrivateExportHash: "priv-s1"}},
		}
		mods["CycX"] = baselineRecord{
			OleanExportHash:   "pub-x2",
			PrivateExportHash: "priv-x2",
			CheckedGen:        2,
			LocalDeps:         []string{"CycY"},
			HashHistory:       []baselineHashSpan{{UntilGen: 2, OleanExportHash: "pub-x1", PrivateExportHash: "priv-x1"}},
		}
		mods["CycY"] = baselineRecord{
			OleanExportHash:   "pub-y2",
			PrivateExportHash: "priv-y2",
			CheckedGen:        2,
			LocalDeps:         []string{"CycX"},
			HashHistory:       []baselineHashSpan{{UntilGen: 2, OleanExportHash: "pub-y1", PrivateExportHash: "priv-y1"}},
		}
		mods["Consumer1"] = baselineRecord{
			OleanExportHash:      "c1",
			CheckedGen:           1,
			AllDepsPrivate:       true,
			LocalDeps:            []string{fmt.Sprintf("ChainA.%04d", chainLen-1), "CycX"},
			UpstreamExportHashes: ov1,
			PrivateExportDeps:    priv1,
		}
		ov2["CycY"] = "ov-cycy"
		priv2["CycY"] = true
		mods["Consumer2"] = baselineRecord{
			OleanExportHash:      "c2",
			CheckedGen:           1,
			AllDepsPrivate:       true,
			LocalDeps:            []string{fmt.Sprintf("ChainB.%04d", chainLen-1), "CycX"},
			UpstreamExportHashes: ov2,
			PrivateExportDeps:    priv2,
		}
		f := &baselineFile{Version: baselineSchemaVersion, Gen: 2, Modules: mods}
		gcBaselineFile(f)
		for i := range chainLen {
			aName := fmt.Sprintf("ChainA.%04d", i)
			bName := fmt.Sprintf("ChainB.%04d", i)
			if len(f.Modules[aName].HashHistory) != 0 {
				t.Fatalf("expected %s HashHistory pruned, got %+v", aName, f.Modules[aName].HashHistory)
			}
			if len(f.Modules[bName].HashHistory) != 0 {
				t.Fatalf("expected %s HashHistory pruned, got %+v", bName, f.Modules[bName].HashHistory)
			}
		}
		if len(f.Modules["SharedLeaf"].HashHistory) != 1 {
			t.Fatalf("expected SharedLeaf HashHistory retained for unoverridden Consumer2, got %+v", f.Modules["SharedLeaf"].HashHistory)
		}
		if len(f.Modules["CycY"].HashHistory) != 1 {
			t.Fatalf("expected CycY HashHistory retained for unoverridden Consumer1 through cycle, got %+v", f.Modules["CycY"].HashHistory)
		}
		snap := newBaselineSnapshot(f)
		if h, isPriv, ok := snap.ObservedExportHash("Consumer2", "SharedLeaf"); !ok || !isPriv || h != "priv-s1" {
			t.Fatalf("Consumer2->SharedLeaf = (%q, %v, %v), want (priv-s1, true, true)", h, isPriv, ok)
		}
		if h, isPriv, ok := snap.ObservedExportHash("Consumer1", "CycY"); !ok || !isPriv || h != "priv-y1" {
			t.Fatalf("Consumer1->CycY = (%q, %v, %v), want (priv-y1, true, true)", h, isPriv, ok)
		}
	})

	t.Run("divergent_verified_dep_update_prunes_overridden_history", func(t *testing.T) {
		wtDir := t.TempDir()
		layout := &ProjectLayout{OverlayRoot: OverlayDir(wtDir)}
		hashesPath := filepath.Join(wtDir, "last_hashes.json")

		headers := map[string]ParsedHeader{
			"Demo.A": {IsModule: false},
		}
		inspects := map[string]bool{}
		prints := map[string]bool{}
		const nConsumers = 6
		for i := range nConsumers {
			name := fmt.Sprintf("Demo.C%d", i)
			headers[name] = ParsedHeader{
				IsModule: false,
				Imports:  []leanlex.ImportSpec{{Module: "Demo.A"}},
			}
			inspects[name] = true
			prints[name] = true
		}
		nodes := make(map[string]*PlannedModule, len(headers))
		for mod, hdr := range headers {
			var local []string
			for _, imp := range hdr.Imports {
				local = append(local, imp.Module)
			}
			nodes[mod] = &PlannedModule{
				Module:         mod,
				AbsFile:        "/ws/" + mod + ".lean",
				HasAnalysis:    true,
				Header:         hdr,
				LocalDeps:      local,
				InspectsAxioms: inspects[mod],
				PrintsProofs:   prints[mod],
			}
		}
		lvls, err := levelModuleGraph(nodes)
		if err != nil {
			t.Fatal(err)
		}
		plan := &CheckPlan{Layout: layout, Levels: make([][]PlannedModule, len(lvls))}
		for i, names := range lvls {
			for _, m := range names {
				plan.Levels[i] = append(plan.Levels[i], *nodes[m])
			}
		}
		resolved := map[string]ResolvedModuleArtifact{
			"Demo.A": {Module: "Demo.A", OleanExportHash: "pub-a0", PrivateExportHash: "priv-a0", AxiomDigest: "ax-a0", SourceHash: "src-a0"},
		}
		for i := range nConsumers {
			name := fmt.Sprintf("Demo.C%d", i)
			resolved[name] = ResolvedModuleArtifact{
				Module:            name,
				OleanExportHash:   fmt.Sprintf("pub-c%d", i),
				PrivateExportHash: fmt.Sprintf("priv-c%d", i),
				AxiomDigest:       fmt.Sprintf("ax-c%d", i),
				SourceHash:        fmt.Sprintf("src-c%d", i),
			}
		}

		store := NewBaselineStore()
		store.Update(layout, plan, map[string]bool{"Demo.A": true}, resolved)
		for i := range nConsumers {
			v := i + 1
			resolved["Demo.A"] = ResolvedModuleArtifact{
				Module:            "Demo.A",
				OleanExportHash:   fmt.Sprintf("pub-a%d", v),
				PrivateExportHash: fmt.Sprintf("priv-a%d", v),
				AxiomDigest:       fmt.Sprintf("ax-a%d", v),
				SourceHash:        fmt.Sprintf("src-a%d", v),
			}
			consumer := fmt.Sprintf("Demo.C%d", i)
			store.Update(layout, plan, map[string]bool{consumer: true}, resolved)
			store.Update(layout, plan, map[string]bool{"Demo.A": true}, resolved)
		}

		raw, ok := store.readFile(hashesPath)
		if !ok {
			t.Fatal("failed to read last_hashes.json")
		}
		if len(raw.Modules["Demo.A"].HashHistory) != 0 {
			t.Fatalf("expected Demo.A HashHistory pruned when every consumer has explicit overrides, got %d spans: %+v",
				len(raw.Modules["Demo.A"].HashHistory), raw.Modules["Demo.A"].HashHistory)
		}
		snap := NewBaselineStore().Load(layout)
		for i := range nConsumers {
			consumer := fmt.Sprintf("Demo.C%d", i)
			wantV := i + 1
			if h, isPriv, ok := snap.ObservedExportHash(consumer, "Demo.A"); !ok || !isPriv || h != fmt.Sprintf("priv-a%d", wantV) {
				t.Fatalf("%s->Demo.A export = (%q, %v, %v), want (priv-a%d, true, true)", consumer, h, isPriv, ok, wantV)
			}
			if h, ok := snap.ObservedAxiomDigest(consumer, "Demo.A"); !ok || h != fmt.Sprintf("ax-a%d", wantV) {
				t.Fatalf("%s->Demo.A axiom = (%q, %v), want (ax-a%d, true)", consumer, h, ok, wantV)
			}
			if h, ok := snap.ObservedSourceHash(consumer, "Demo.A"); !ok || h != fmt.Sprintf("src-a%d", wantV) {
				t.Fatalf("%s->Demo.A source = (%q, %v), want (src-a%d, true)", consumer, h, ok, wantV)
			}
		}
	})

	t.Run("many_import_all_edges_preserve_pub_and_priv_observations", func(t *testing.T) {
		const nDeps = 1000
		localDeps := make([]string, nDeps)
		impAllDeps := make([]string, 0, nDeps/2)
		mods := make(map[string]baselineRecord, nDeps+1)
		for i := range nDeps {
			name := fmt.Sprintf("Demo.D%04d", i)
			localDeps[i] = name
			if i%2 == 0 {
				impAllDeps = append(impAllDeps, name)
			}
			mods[name] = baselineRecord{
				OleanExportHash:   fmt.Sprintf("pub2-%d", i),
				PrivateExportHash: fmt.Sprintf("priv2-%d", i),
				CheckedGen:        2,
				HashHistory: []baselineHashSpan{
					{UntilGen: 2, OleanExportHash: fmt.Sprintf("pub1-%d", i), PrivateExportHash: fmt.Sprintf("priv1-%d", i)},
				},
			}
		}
		mods["Demo.Consumer"] = baselineRecord{
			OleanExportHash: "c1",
			CheckedGen:      1,
			LocalDeps:       localDeps,
			ImportAllDeps:   impAllDeps,
		}
		f := &baselineFile{Version: baselineSchemaVersion, Gen: 2, Modules: mods}
		gcBaselineFile(f)
		snap := newBaselineSnapshot(f)
		if h, isPriv, ok := snap.ObservedExportHash("Demo.Consumer", "Demo.D0000"); !ok || !isPriv || h != "priv1-0" {
			t.Fatalf("import-all dep observed (%q, %v, %v), want (priv1-0, true, true)", h, isPriv, ok)
		}
		if h, isPriv, ok := snap.ObservedExportHash("Demo.Consumer", "Demo.D0001"); !ok || isPriv || h != "pub1-1" {
			t.Fatalf("public dep observed (%q, %v, %v), want (pub1-1, false, true)", h, isPriv, ok)
		}
	})

	t.Run("overridden_dep_only_leaf_survives_gc_for_donor_merge", func(t *testing.T) {
		local := &baselineFile{
			Version: baselineSchemaVersion,
			Gen:     2,
			Modules: map[string]baselineRecord{
				"B": {
					OleanExportHash:   "pub-b2",
					PrivateExportHash: "priv-b2",
					DepOnly:           true,
					HashHistory: []baselineHashSpan{
						{UntilGen: 2, OleanExportHash: "pub-b1", PrivateExportHash: "priv-b1"},
					},
				},
				"C": {
					OleanExportHash: "pub-c1",
					CheckedGen:      1,
					AllDepsPrivate:  true,
					LocalDeps:       []string{"B"},
					UpstreamExportHashes: map[string]string{
						"B": "ov-b",
					},
					PrivateExportDeps: map[string]bool{"B": true},
				},
			},
		}
		gcBaselineFile(local)
		if _, ok := local.Modules["B"]; !ok {
			t.Fatal("expected overridden DepOnly leaf B to remain so empty LocalDeps shadows donor")
		}
		if len(local.Modules["B"].HashHistory) != 0 {
			t.Fatalf("expected B HashHistory pruned, got %+v", local.Modules["B"].HashHistory)
		}

		donor := &baselineFile{
			Version: baselineSchemaVersion,
			Gen:     1,
			Modules: map[string]baselineRecord{
				"X": {OleanExportHash: "pub-x", PrivateExportHash: "priv-x", CheckedGen: 1},
				"B": {OleanExportHash: "pub-b-donor", PrivateExportHash: "priv-b-donor", CheckedGen: 1, LocalDeps: []string{"X"}, AllDepsPrivate: true},
			},
		}
		merged := mergeBaselineFiles(donor, local, "", "", false, "")
		snap := newBaselineSnapshot(merged)
		if h, _, ok := snap.ObservedExportHash("C", "X"); ok || h != "" {
			t.Fatalf("C observed donor dep X through shadowed DepOnly leaf B: (%q, %v), want empty", h, ok)
		}
		if h, isPriv, ok := snap.ObservedExportHash("C", "B"); !ok || !isPriv || h != "ov-b" {
			t.Fatalf("C->B = (%q, %v, %v), want (ov-b, true, true)", h, isPriv, ok)
		}
	})

	t.Run("local_deps_only_divergent_indirect_dep_does_not_rewrite_on_noop", func(t *testing.T) {
		wtDir := t.TempDir()
		layout := &ProjectLayout{OverlayRoot: OverlayDir(wtDir)}
		hashesPath := filepath.Join(wtDir, "last_hashes.json")
		store := NewBaselineStore()

		initPlan := &CheckPlan{
			Layout: layout,
			Levels: [][]PlannedModule{
				{{Module: "Demo.X", AbsFile: "/ws/Demo/X.lean", HasAnalysis: true}},
				{{Module: "Demo.A", AbsFile: "/ws/Demo/A.lean", HasAnalysis: true}},
				{{Module: "Demo.B", AbsFile: "/ws/Demo/B.lean", HasAnalysis: true, LocalDeps: []string{"Demo.A"}, PrivateExportDeps: map[string]bool{"Demo.A": true}}},
				{{Module: "Demo.C", AbsFile: "/ws/Demo/C.lean", HasAnalysis: true, LocalDeps: []string{"Demo.B"}, PrivateExportDeps: map[string]bool{"Demo.B": true}}},
			},
		}
		res := map[string]ResolvedModuleArtifact{
			"Demo.X": {Module: "Demo.X", OleanExportHash: "pub-x", PrivateExportHash: "priv-x"},
			"Demo.A": {Module: "Demo.A", OleanExportHash: "pub-a", PrivateExportHash: "priv-a"},
			"Demo.B": {Module: "Demo.B", OleanExportHash: "pub-b", PrivateExportHash: "priv-b"},
			"Demo.C": {Module: "Demo.C", OleanExportHash: "pub-c", PrivateExportHash: "priv-c"},
		}
		store.Update(layout, initPlan, map[string]bool{"Demo.X": true, "Demo.A": true, "Demo.B": true, "Demo.C": true}, res)

		divPlan := &CheckPlan{
			Layout: layout,
			Levels: [][]PlannedModule{
				{{Module: "Demo.X", AbsFile: "/ws/Demo/X.lean", HasAnalysis: true}},
				{{Module: "Demo.A", AbsFile: "/ws/Demo/A.lean", HasAnalysis: true, LocalDeps: []string{"Demo.X"}, PrivateExportDeps: map[string]bool{"Demo.X": true}}},
				{{Module: "Demo.B", AbsFile: "/ws/Demo/B.lean", HasAnalysis: true, LocalDeps: []string{"Demo.A"}, PrivateExportDeps: map[string]bool{"Demo.A": true}}},
				{{Module: "Demo.C", AbsFile: "/ws/Demo/C.lean", HasAnalysis: true, LocalDeps: []string{"Demo.B"}, PrivateExportDeps: map[string]bool{"Demo.B": true}}},
			},
		}
		store.Update(layout, divPlan, map[string]bool{"Demo.C": true}, res)

		past := time.Now().Add(-10 * time.Second).Truncate(time.Second)
		if err := os.Chtimes(hashesPath, past, past); err != nil {
			t.Fatal(err)
		}
		_ = store.Load(layout)
		store.Update(layout, divPlan, map[string]bool{"Demo.C": true}, res)
		if st, err := os.Stat(hashesPath); err != nil || !st.ModTime().Equal(past) {
			t.Fatalf("no-op Update with indirect divergent graph rewrote last_hashes.json (err=%v)", err)
		}
	})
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
	gotC0 := store.Load(wtLayout)
	gotA0, _ := gotC0.Get("A")
	if gotA0.OleanExportHash != "a-c0-dirty" || gotA0.GitHead != c0 || gotA0.CleanGitHead != "" {
		t.Fatalf("expected dirty c0 local baseline on c0, got %+v", gotA0)
	}

	// Switching wt to c1 discards local c0 records and inherits donor's clean c1 snapshot.
	runGit(t, wt, "checkout", "--force", c1)
	loadedC1 := store.Load(wtLayout)
	c1A, _ := loadedC1.Get("A")
	c1BExp, _, c1BExpOK := loadedC1.ObservedExportHash("B", "A")
	if c1A.OleanExportHash != "a-c1" || !c1BExpOK || c1BExp != "a-c1" {
		t.Fatalf("expected c0 local entry discarded and c1 donor inherited, got A=%+v B->A=%q/%v", c1A, c1BExp, c1BExpOK)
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
	adA, _ := afterDonorDirty.Get("A")
	adB, _ := afterDonorDirty.Get("B")
	adBExp, _, adBExpOK := afterDonorDirty.ObservedExportHash("B", "A")
	adBSrc, adBSrcOK := afterDonorDirty.ObservedSourceHash("B", "A")
	if adA.OleanExportHash != "a-c1" ||
		!adBExpOK || adBExp != "a-c1" ||
		!adBSrcOK || adBSrc != "src-a-c1" ||
		adB.GitHead != c1 ||
		adB.CleanGitHead != "" {
		t.Fatalf("expected materialized B to survive donor ineligibility with GitHead=%s CleanGitHead=\"\", got A=%+v B=%+v exp=%q/%v src=%q/%v", c1, adA, adB, adBExp, adBExpOK, adBSrc, adBSrcOK)
	}

	// Moving wt to a new commit c2 discards all c1 local records (including materialized B).
	runGit(t, wt, "add", ".")
	runGit(t, wt, "commit", "-m", "c2")
	if got := store.Load(wtLayout); got.Len() != 0 {
		t.Fatalf("expected empty baseline after moving to new commit c2, got len=%d", got.Len())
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
	if got := canceledStore.Load(wtLayout); got.Len() != 0 {
		t.Fatalf("expected canceled Load to return empty baseline, got len=%d", got.Len())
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
	rawAtC1, ok := store.readFile(filepath.Join(string(repoLayout.OverlayRoot), "last_hashes.json"))
	if !ok || rawAtC1.verifiedCount() != 1 || rawAtC1.Modules["B"].GitHead != c1 {
		t.Fatalf("expected Update at c1 to prune verified c0 entry A, got %+v", rawAtC1)
	}
	if recA, hasA := rawAtC1.Modules["A"]; hasA && !recA.DepOnly {
		t.Fatalf("expected Update at c1 to prune verified c0 entry A, got %+v", rawAtC1)
	}

	runGit(t, repo, "checkout", "--force", c0)
	if got := store.Load(repoLayout); got.Len() != 0 {
		t.Fatalf("expected empty baseline after switching back to c0 (no torn A without B), got len=%d", got.Len())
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
	loadedDonor := wtStore.Load(wtLayout)
	ldA, _ := loadedDonor.Get("A")
	ldBSrc, ldBSrcOK := loadedDonor.ObservedSourceHash("B", "A")
	if ldA.OleanExportHash != "a-c1" || !ldBSrcOK || ldBSrc != "src-a-c1" {
		t.Fatalf("expected clean donor baseline at c1, got A=%+v B->A src=%q/%v", ldA, ldBSrc, ldBSrcOK)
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
	afA, _ := after.Get("A")
	afB, _ := after.Get("B")
	afBSrc, afBSrcOK := after.ObservedSourceHash("B", "A")
	if afA.OleanExportHash != "a-c1" || !afBSrcOK || afBSrc != "src-a-c1" || afB.GitHead != c1 {
		t.Fatalf("expected Update to materialize B from loaded donor snapshot after mid-check donor dirtying, got A=%+v B=%+v src=%q/%v", afA, afB, afBSrc, afBSrcOK)
	}
}

func buildSyntheticLayeredPlan(layers, perLayer int) (*CheckPlan, map[string]bool, map[string]ResolvedModuleArtifact) {
	total := layers * perLayer
	nodes := make(map[string]*PlannedModule, total)
	okMods := make(map[string]bool, total)
	resolved := make(map[string]ResolvedModuleArtifact, total)
	for lv := 0; lv < layers; lv++ {
		for i := 0; i < perLayer; i++ {
			mod := fmt.Sprintf("Demo.L%02d.M%03d", lv, i)
			var imps []leanlex.ImportSpec
			var localDeps []string
			if lv > 0 {
				d1 := fmt.Sprintf("Demo.L%02d.M%03d", lv-1, i)
				imps = append(imps, leanlex.ImportSpec{Module: d1})
				localDeps = append(localDeps, d1)
				if perLayer > 1 {
					d2 := fmt.Sprintf("Demo.L%02d.M%03d", lv-1, (i+1)%perLayer)
					imps = append(imps, leanlex.ImportSpec{Module: d2})
					localDeps = append(localDeps, d2)
				}
			}
			nodes[mod] = &PlannedModule{
				Module:      mod,
				AbsFile:     "/ws/" + mod + ".lean",
				HasAnalysis: true,
				Header:      ParsedHeader{IsModule: false, Imports: imps},
				LocalDeps:   localDeps,
				IsTarget:    true,
			}
			okMods[mod] = true
			h := fmt.Sprintf("%064x", lv*perLayer+i+1)
			resolved[mod] = ResolvedModuleArtifact{
				Module:            mod,
				OleanExportHash:   h,
				PrivateExportHash: h,
				AxiomDigest:       h,
				SourceHash:        h,
			}
		}
	}
	levelNames, err := levelModuleGraph(nodes)
	if err != nil {
		panic(err)
	}
	plan := &CheckPlan{All: true, Levels: make([][]PlannedModule, len(levelNames))}
	for lv, names := range levelNames {
		plan.Levels[lv] = make([]PlannedModule, 0, len(names))
		for _, mod := range names {
			plan.Levels[lv] = append(plan.Levels[lv], *nodes[mod])
		}
	}
	return plan, okMods, resolved
}

func TestBaselineStoreCompactLinearScaling(t *testing.T) {
	measure := func(layers, perLayer int) int64 {
		t.Helper()
		wtDir := t.TempDir()
		layout := &ProjectLayout{OverlayRoot: OverlayDir(wtDir)}
		plan, okMods, resolved := buildSyntheticLayeredPlan(layers, perLayer)
		plan.Layout = layout
		store := NewBaselineStore()
		store.Update(layout, plan, okMods, resolved)
		st, err := os.Stat(filepath.Join(wtDir, "last_hashes.json"))
		if err != nil {
			t.Fatal(err)
		}
		snap := NewBaselineStore().Load(layout)
		if snap.Len() != layers*perLayer {
			t.Fatalf("loaded %d modules, want %d", snap.Len(), layers*perLayer)
		}
		topMod := fmt.Sprintf("Demo.L%02d.M000", layers-1)
		baseMod := "Demo.L00.M000"
		h, isPriv, ok := snap.ObservedExportHash(topMod, baseMod)
		if !ok || !isPriv || h != resolved[baseMod].OleanExportHash {
			t.Fatalf("ObservedExportHash(%s, %s) = (%q, %v, %v), want (%q, true, true)", topMod, baseMod, h, isPriv, ok, resolved[baseMod].OleanExportHash)
		}
		return st.Size()
	}

	chain100 := measure(100, 1)
	chain400 := measure(400, 1)
	if chain400 > chain100*5 {
		t.Fatalf("last_hashes.json grew superlinearly: 100=%d bytes, 400=%d bytes (ratio %.2fx)", chain100, chain400, float64(chain400)/float64(chain100))
	}
	deep1000 := measure(25, 40)
	if deep1000 > 1<<20 {
		t.Fatalf("expected 1000-module Deep25x40 last_hashes.json under 1 MiB, got %d bytes", deep1000)
	}
}

func TestBaselineStoreEpochHistoryDepsHistoryAndDepOnlyGC(t *testing.T) {
	wtDir := t.TempDir()
	layout := &ProjectLayout{OverlayRoot: OverlayDir(wtDir)}
	hashesPath := filepath.Join(wtDir, "last_hashes.json")

	makePlan := func(headers map[string]ParsedHeader, targets map[string]bool, inspects, prints map[string]bool) *CheckPlan {
		nodes := make(map[string]*PlannedModule, len(headers))
		for mod, hdr := range headers {
			var local []string
			for _, imp := range hdr.Imports {
				local = append(local, imp.Module)
			}
			nodes[mod] = &PlannedModule{
				Module:         mod,
				AbsFile:        "/ws/" + mod + ".lean",
				HasAnalysis:    true,
				Header:         hdr,
				LocalDeps:      local,
				IsTarget:       targets[mod],
				InspectsAxioms: inspects[mod],
				PrintsProofs:   prints[mod],
			}
		}
		lvls, err := levelModuleGraph(nodes)
		if err != nil {
			t.Fatal(err)
		}
		plan := &CheckPlan{Layout: layout, Levels: make([][]PlannedModule, len(lvls))}
		for i, names := range lvls {
			for _, m := range names {
				plan.Levels[i] = append(plan.Levels[i], *nodes[m])
			}
		}
		return plan
	}

	headers := map[string]ParsedHeader{
		"A": {IsModule: false},
		"B": {IsModule: false, Imports: []leanlex.ImportSpec{{Module: "A"}}},
		"C": {IsModule: false, Imports: []leanlex.ImportSpec{{Module: "B"}}},
	}
	rd := buildTestRevDepsFromHeaders(headers, nil)
	store := NewBaselineStore()

	res1 := map[string]ResolvedModuleArtifact{
		"A": {Module: "A", OleanExportHash: "a1", PrivateExportHash: "a1", AxiomDigest: "ax-a1", SourceHash: "s-a1"},
		"B": {Module: "B", OleanExportHash: "b1", PrivateExportHash: "b1", AxiomDigest: "ax-b1", SourceHash: "s-b1"},
		"C": {Module: "C", OleanExportHash: "c1", PrivateExportHash: "c1", AxiomDigest: "ax-c1", SourceHash: "s-c1"},
	}
	planAll := makePlan(headers, map[string]bool{"A": true, "B": true, "C": true}, nil, nil)
	store.Update(layout, planAll, map[string]bool{"A": true, "B": true, "C": true}, res1)

	// Gen 2: update only A to a2 while B and C remain at gen 1.
	res2 := mapsCloneResolved(res1)
	res2["A"] = ResolvedModuleArtifact{Module: "A", OleanExportHash: "a2", PrivateExportHash: "a2", AxiomDigest: "ax-a1", SourceHash: "s-a2"}
	store.Update(layout, planAll, map[string]bool{"A": true}, res2)

	snap2 := NewBaselineStore().Load(layout)
	if h, isPriv, ok := snap2.ObservedExportHash("C", "A"); !ok || !isPriv || h != "a1" {
		t.Fatalf("gen2 C->A = (%q, %v, %v), want (a1, true, true)", h, isPriv, ok)
	}
	// Checking A at a2 (unchanged vs preBaseline[A]) must detect stale B and C.
	planA := makePlan(map[string]ParsedHeader{"A": headers["A"]}, map[string]bool{"A": true}, nil, nil)
	_, mods, err := NextRippleTargets(planA, snap2, map[string]ResolvedModuleArtifact{"A": res2["A"]}, &rd, nil, nil)
	if err != nil || !reflect.DeepEqual(mods, []string{"B", "C"}) {
		t.Fatalf("gen2 stale ripple = %v (err=%v), want [B C]", mods, err)
	}

	// Revert A back to a1: B and C already observed a1, so NextRippleTargets must skip both.
	_, modsRev, err := NextRippleTargets(planA, snap2, map[string]ResolvedModuleArtifact{"A": res1["A"]}, &rd, nil, nil)
	if err != nil || len(modsRev) != 0 {
		t.Fatalf("revert to a1 should skip current B/C, got %v (err=%v)", modsRev, err)
	}

	// Gen 3: update B against a2 while C remains at gen 1.
	store.Update(layout, planAll, map[string]bool{"B": true}, res2)
	snap3 := NewBaselineStore().Load(layout)
	_, mods3, err := NextRippleTargets(planA, snap3, map[string]ResolvedModuleArtifact{"A": res2["A"]}, &rd, nil, nil)
	if err != nil || !reflect.DeepEqual(mods3, []string{"C"}) {
		t.Fatalf("gen3 stale ripple = %v (err=%v), want [C]", mods3, err)
	}

	// Gen 4: update C against a2; GC must clear obsolete HashHistory on A.
	store.Update(layout, planAll, map[string]bool{"C": true}, res2)
	rawFile, ok := store.readFile(hashesPath)
	if !ok || len(rawFile.Modules["A"].HashHistory) != 0 {
		t.Fatalf("expected GC to clear obsolete HashHistory after all consumers caught up, got %+v", rawFile.Modules["A"].HashHistory)
	}

	// DepsHistory: B adds import A after C was checked without it.
	wtDeps := t.TempDir()
	depsLayout := &ProjectLayout{OverlayRoot: OverlayDir(wtDeps)}
	hNoEdge := map[string]ParsedHeader{
		"A": {IsModule: false},
		"B": {IsModule: false},
		"C": {IsModule: false, Imports: []leanlex.ImportSpec{{Module: "B"}}},
	}
	store.Update(depsLayout, makePlan(hNoEdge, map[string]bool{"A": true, "B": true, "C": true}, nil, nil), map[string]bool{"A": true, "B": true, "C": true}, res1)
	store.Update(depsLayout, makePlan(headers, map[string]bool{"B": true}, nil, nil), map[string]bool{"B": true}, res1)
	snapDeps := NewBaselineStore().Load(depsLayout)
	if h, _, ok := snapDeps.ObservedExportHash("C", "A"); ok || h != "" {
		t.Fatalf("C checked before B imported A must not observe A, got (%q, %v)", h, ok)
	}
	if h, isPriv, ok := snapDeps.ObservedExportHash("B", "A"); !ok || !isPriv || h != "a1" {
		t.Fatalf("B after adding import A must observe a1, got (%q, %v, %v)", h, isPriv, ok)
	}

	// DepOnly cold dependency tracking and GC when C drops B.
	wtCold := t.TempDir()
	coldLayout := &ProjectLayout{OverlayRoot: OverlayDir(wtCold)}
	store.Update(coldLayout, planAll, map[string]bool{"C": true}, res1)
	snapCold := NewBaselineStore().Load(coldLayout)
	if snapCold.Has("A") || snapCold.Has("B") || !snapCold.Has("C") || snapCold.Len() != 1 {
		t.Fatalf("expected only C verified (A/B dep_only), got len=%d hasA=%v hasB=%v hasC=%v", snapCold.Len(), snapCold.Has("A"), snapCold.Has("B"), snapCold.Has("C"))
	}
	if h, isPriv, ok := snapCold.ObservedExportHash("C", "A"); !ok || !isPriv || h != "a1" {
		t.Fatalf("cold C->A = (%q, %v, %v), want (a1, true, true)", h, isPriv, ok)
	}
	_, coldRipple, err := NextRippleTargets(planA, snapCold, map[string]ResolvedModuleArtifact{"A": res1["A"]}, &rd, nil, nil)
	if err != nil || !reflect.DeepEqual(coldRipple, []string{"B"}) {
		t.Fatalf("cold A check with matching C must promote only B, got %v (err=%v)", coldRipple, err)
	}
	cSolo := makePlan(map[string]ParsedHeader{"C": {IsModule: false}}, map[string]bool{"C": true}, nil, nil)
	store.Update(coldLayout, cSolo, map[string]bool{"C": true}, res1)
	coldRaw, ok := store.readFile(filepath.Join(wtCold, "last_hashes.json"))
	if !ok || len(coldRaw.Modules) != 1 || coldRaw.Modules["C"].DepOnly {
		t.Fatalf("expected unreachable DepOnly A/B GC'd after C dropped imports, got %+v", coldRaw.Modules)
	}
}

func TestBaselineStoreGCIsolatesUnrelatedAndIntermediateHistory(t *testing.T) {
	wtDir := t.TempDir()
	layout := &ProjectLayout{OverlayRoot: OverlayDir(wtDir)}
	hashesPath := filepath.Join(wtDir, "last_hashes.json")

	headers := map[string]ParsedHeader{
		"Unrelated": {IsModule: false},
		"Leaf":      {IsModule: false},
		"Base":      {IsModule: false},
		"Consumer":  {IsModule: false, Imports: []leanlex.ImportSpec{{Module: "Base"}}},
	}
	nodes := make(map[string]*PlannedModule, len(headers))
	for mod, hdr := range headers {
		var local []string
		for _, imp := range hdr.Imports {
			local = append(local, imp.Module)
		}
		nodes[mod] = &PlannedModule{
			Module:      mod,
			AbsFile:     "/ws/" + mod + ".lean",
			HasAnalysis: true,
			Header:      hdr,
			LocalDeps:   local,
			IsTarget:    true,
		}
	}
	lvls, err := levelModuleGraph(nodes)
	if err != nil {
		t.Fatal(err)
	}
	plan := &CheckPlan{Layout: layout, Levels: make([][]PlannedModule, len(lvls))}
	for i, names := range lvls {
		for _, m := range names {
			plan.Levels[i] = append(plan.Levels[i], *nodes[m])
		}
	}

	resolved := map[string]ResolvedModuleArtifact{
		"Unrelated": {Module: "Unrelated", OleanExportHash: "u1", PrivateExportHash: "u1", SourceHash: "su1"},
		"Leaf":      {Module: "Leaf", OleanExportHash: "l0", PrivateExportHash: "l0", SourceHash: "sl0"},
		"Base":      {Module: "Base", OleanExportHash: "b0", PrivateExportHash: "b0", SourceHash: "sb0"},
		"Consumer":  {Module: "Consumer", OleanExportHash: "c0", PrivateExportHash: "c0", SourceHash: "sc0"},
	}
	store := NewBaselineStore()
	store.Update(layout, plan, map[string]bool{"Unrelated": true, "Leaf": true, "Base": true, "Consumer": true}, resolved)

	for i := 1; i <= 15; i++ {
		lh := fmt.Sprintf("l%d", i)
		bh := fmt.Sprintf("b%d", i)
		resolved["Leaf"] = ResolvedModuleArtifact{Module: "Leaf", OleanExportHash: lh, PrivateExportHash: lh, SourceHash: "s" + lh}
		resolved["Base"] = ResolvedModuleArtifact{Module: "Base", OleanExportHash: bh, PrivateExportHash: bh, SourceHash: "s" + bh}
		store.Update(layout, plan, map[string]bool{"Leaf": true, "Base": true}, resolved)
	}

	raw, ok := store.readFile(hashesPath)
	if !ok {
		t.Fatal("failed to read last_hashes.json")
	}
	if len(raw.Modules["Leaf"].HashHistory) != 0 || len(raw.Modules["Leaf"].DepsHistory) != 0 {
		t.Fatalf("leaf module with zero consumers retained history: hash=%+v deps=%+v", raw.Modules["Leaf"].HashHistory, raw.Modules["Leaf"].DepsHistory)
	}
	if len(raw.Modules["Base"].HashHistory) != 1 {
		t.Fatalf("expected Base to keep only 1 live span for Consumer, got %d: %+v", len(raw.Modules["Base"].HashHistory), raw.Modules["Base"].HashHistory)
	}
	snap := NewBaselineStore().Load(layout)
	if h, isPriv, ok := snap.ObservedExportHash("Consumer", "Base"); !ok || !isPriv || h != "b0" {
		t.Fatalf("Consumer->Base = (%q, %v, %v), want (b0, true, true)", h, isPriv, ok)
	}

	store.Update(layout, plan, map[string]bool{"Consumer": true}, resolved)
	rawAfter, ok := store.readFile(hashesPath)
	if !ok {
		t.Fatal("failed to read last_hashes.json after consumer catch-up")
	}
	if len(rawAfter.Modules["Base"].HashHistory) != 0 {
		t.Fatalf("expected Base history cleared despite older Unrelated module, got %+v", rawAfter.Modules["Base"].HashHistory)
	}
}

func TestBaselineStoreLegacyV1UpgradeCompactsQuadraticMaps(t *testing.T) {
	plan, okMods, resolved := buildSyntheticLayeredPlan(20, 1)
	wtDir := t.TempDir()
	layout := &ProjectLayout{OverlayRoot: OverlayDir(wtDir)}
	plan.Layout = layout
	hashesPath := filepath.Join(wtDir, "last_hashes.json")

	legacy := make(map[string]ModuleBaseline, 20)
	for _, lvl := range plan.Levels {
		for _, pm := range lvl {
			res := resolved[pm.Module]
			upExp := make(map[string]string, len(pm.TransitiveDeps))
			privDeps := make(map[string]bool, len(pm.TransitiveDeps))
			for _, td := range pm.TransitiveDeps {
				upExp[td] = resolved[td].PrivateExportHash
				privDeps[td] = true
			}
			legacy[pm.Module] = ModuleBaseline{
				OleanExportHash:      res.OleanExportHash,
				PrivateExportHash:    res.PrivateExportHash,
				AxiomDigest:          res.AxiomDigest,
				SourceHash:           res.SourceHash,
				PrivateExportDeps:    privDeps,
				UpstreamExportHashes: upExp,
			}
		}
	}
	rawV1, err := json.Marshal(legacy)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(hashesPath, rawV1, 0o644); err != nil {
		t.Fatal(err)
	}

	store := NewBaselineStore()
	topMod := "Demo.L19.M000"
	edited := mapsCloneResolved(resolved)
	rTop := edited[topMod]
	rTop.OleanExportHash, rTop.PrivateExportHash = "edited-top", "edited-top"
	edited[topMod] = rTop
	store.Update(layout, plan, map[string]bool{topMod: true}, edited)

	store.Update(layout, plan, okMods, edited)
	rawV2, ok := store.readFile(hashesPath)
	if !ok || rawV2.Version != baselineSchemaVersion {
		t.Fatalf("expected upgraded v2 file, ok=%v version=%d", ok, rawV2.Version)
	}
	for mod, rec := range rawV2.Modules {
		if rec.DepOnly {
			continue
		}
		if rec.CheckedGen == 0 {
			t.Fatalf("module %s still has CheckedGen=0 after upgrade", mod)
		}
		if rec.hasOverrides() {
			t.Fatalf("module %s retained legacy override maps after upgrade: %+v", mod, rec.UpstreamExportHashes)
		}
	}

	past := time.Now().Add(-10 * time.Second).Truncate(time.Second)
	if err := os.Chtimes(hashesPath, past, past); err != nil {
		t.Fatal(err)
	}
	NewBaselineStore().Update(layout, plan, okMods, edited)
	if st, err := os.Stat(hashesPath); err != nil || !st.ModTime().Equal(past) {
		t.Fatalf("expected post-upgrade no-op Update to preserve mtime, err=%v", err)
	}
}

func TestMergeBaselineFilesShadowedDepOnlyHistoryAndImportDivergence(t *testing.T) {
	donor := &baselineFile{
		Version: baselineSchemaVersion,
		Gen:     5,
		Modules: map[string]baselineRecord{
			"A": {OleanExportHash: "a1", SourceHash: "sa1", CheckedGen: 5, AllDepsPrivate: true},
			"B": {OleanExportHash: "b1", SourceHash: "sb1", CheckedGen: 5, AllDepsPrivate: true, LocalDeps: []string{"A"}},
		},
	}

	localImportDiv := &baselineFile{
		Version: baselineSchemaVersion,
		Gen:     1,
		Modules: map[string]baselineRecord{
			"B": {OleanExportHash: "b1", SourceHash: "sb1", DepOnly: true, AllDepsPrivate: true},
			"C": {OleanExportHash: "c1", SourceHash: "sc1", CheckedGen: 1, AllDepsPrivate: true, LocalDeps: []string{"B"}},
		},
	}
	mergedDiv := mergeBaselineFiles(donor, localImportDiv, "", "", false, "")
	snapDiv := newBaselineSnapshot(mergedDiv)
	if h, isPriv, ok := snapDiv.ObservedExportHash("C", "B"); !ok || !isPriv || h != "b1" {
		t.Fatalf("C->B = (%q, %v, %v), want (b1, true, true)", h, isPriv, ok)
	}
	if h, _, ok := snapDiv.ObservedExportHash("C", "A"); ok || h != "" {
		t.Fatalf("C must not acquire false observation of A from donor B->A edge, got (%q, %v)", h, ok)
	}

	localRevert := &baselineFile{
		Version: baselineSchemaVersion,
		Gen:     3,
		Modules: map[string]baselineRecord{
			"B": {
				OleanExportHash: "b1",
				SourceHash:      "sb1",
				DepOnly:         true,
				AllDepsPrivate:  true,
				LocalDeps:       []string{"A"},
				HashHistory: []baselineHashSpan{
					{UntilGen: 2, OleanExportHash: "b2", SourceHash: "sb2"},
					{UntilGen: 3, OleanExportHash: "b3", SourceHash: "sb3"},
				},
			},
			"A":  {OleanExportHash: "a1", SourceHash: "sa1", DepOnly: true, AllDepsPrivate: true},
			"C1": {OleanExportHash: "c1", SourceHash: "sc1", CheckedGen: 1, AllDepsPrivate: true, LocalDeps: []string{"B"}},
			"C2": {OleanExportHash: "c2", SourceHash: "sc2", CheckedGen: 2, AllDepsPrivate: true, LocalDeps: []string{"B"}},
			"C3": {OleanExportHash: "c3", SourceHash: "sc3", CheckedGen: 3, AllDepsPrivate: true, LocalDeps: []string{"B"}},
		},
	}
	mergedRev := mergeBaselineFiles(donor, localRevert, "", "", false, "")
	snapRev := newBaselineSnapshot(mergedRev)
	for _, tc := range []struct {
		consumer string
		want     string
	}{
		{"C1", "b2"},
		{"C2", "b3"},
		{"C3", "b1"},
	} {
		if h, isPriv, ok := snapRev.ObservedExportHash(tc.consumer, "B"); !ok || !isPriv || h != tc.want {
			t.Fatalf("%s->B = (%q, %v, %v), want (%q, true, true)", tc.consumer, h, isPriv, ok, tc.want)
		}
	}
}

func TestBaselineStoreSourceOnlyEditFastPathOnNonModuleChain(t *testing.T) {
	plan, okMods, resolved := buildSyntheticLayeredPlan(200, 1)
	wtDir := t.TempDir()
	layout := &ProjectLayout{OverlayRoot: OverlayDir(wtDir)}
	plan.Layout = layout
	hashesPath := filepath.Join(wtDir, "last_hashes.json")

	store := NewBaselineStore()
	store.Update(layout, plan, okMods, resolved)

	edited := mapsCloneResolved(resolved)
	baseMod := "Demo.L00.M000"
	rBase := edited[baseMod]
	rBase.SourceHash = "source-only-edit-hash"
	edited[baseMod] = rBase
	store.Update(layout, plan, map[string]bool{baseMod: true}, edited)

	past := time.Now().Add(-10 * time.Second).Truncate(time.Second)
	if err := os.Chtimes(hashesPath, past, past); err != nil {
		t.Fatal(err)
	}
	start := time.Now()
	NewBaselineStore().Update(layout, plan, okMods, edited)
	elapsed := time.Since(start)
	if st, err := os.Stat(hashesPath); err != nil || !st.ModTime().Equal(past) {
		t.Fatalf("expected source-only edit warm Update to be a no-op for non-proof-printing chain, err=%v", err)
	}
	if elapsed > 2*time.Second {
		t.Fatalf("source-only edit no-op Update took %v, expected linear fast path", elapsed)
	}

	plan.Levels[199][0].PrintsProofs = true
	NewBaselineStore().Update(layout, plan, okMods, edited)
	if st, err := os.Stat(hashesPath); err != nil || st.ModTime().Equal(past) {
		t.Fatalf("expected proof-printing top consumer to rewrite baseline after upstream source-only edit, err=%v", err)
	}
	snap := NewBaselineStore().Load(layout)
	if h, ok := snap.ObservedSourceHash("Demo.L199.M000", baseMod); !ok || h != "source-only-edit-hash" {
		t.Fatalf("proof-printing consumer ObservedSourceHash = (%q, %v), want (source-only-edit-hash, true)", h, ok)
	}
}

func TestBaselineStoreBottomSourceEditKeepsUnchangedModuleChainCompact(t *testing.T) {
	plan, okMods, resolved := buildSyntheticChainPlan(80, true)
	wtDir := t.TempDir()
	layout := &ProjectLayout{OverlayRoot: OverlayDir(wtDir)}
	plan.Layout = layout
	hashesPath := filepath.Join(wtDir, "last_hashes.json")

	store := NewBaselineStore()
	store.Update(layout, plan, okMods, resolved)
	beforeRaw, ok := store.readFile(hashesPath)
	if !ok {
		t.Fatal("failed to read initial baseline")
	}
	genBefore := beforeRaw.Modules["Demo.C0079"].CheckedGen

	edited := mapsCloneResolved(resolved)
	r0 := edited["Demo.C0000"]
	r0.SourceHash = "source-only-edit"
	edited["Demo.C0000"] = r0
	store.Update(layout, plan, okMods, edited)

	afterRaw, ok := store.readFile(hashesPath)
	if !ok {
		t.Fatal("failed to read updated baseline")
	}
	if afterRaw.Modules["Demo.C0000"].SourceHash != "source-only-edit" {
		t.Fatalf("bottom source hash = %q, want source-only-edit", afterRaw.Modules["Demo.C0000"].SourceHash)
	}
	if afterRaw.Modules["Demo.C0079"].CheckedGen != genBefore {
		t.Fatalf("unchanged module importer CheckedGen = %d, want %d", afterRaw.Modules["Demo.C0079"].CheckedGen, genBefore)
	}

	r0.PrivateExportHash = "priv-only-edit"
	edited["Demo.C0000"] = r0
	store.Update(layout, plan, okMods, edited)
	afterPrivRaw, ok := store.readFile(hashesPath)
	if !ok {
		t.Fatal("failed to read baseline after private-only edit")
	}
	if afterPrivRaw.Modules["Demo.C0000"].effectivePrivateExportHash() != "priv-only-edit" {
		t.Fatalf("bottom private hash = %q, want priv-only-edit", afterPrivRaw.Modules["Demo.C0000"].effectivePrivateExportHash())
	}
	if afterPrivRaw.Modules["Demo.C0079"].CheckedGen != genBefore {
		t.Fatalf("plain module importer CheckedGen after private-only edit = %d, want %d", afterPrivRaw.Modules["Demo.C0079"].CheckedGen, genBefore)
	}

	plan.Levels[79][0].PrintsProofs = true
	store.Update(layout, plan, okMods, edited)
	snap := NewBaselineStore().Load(layout)
	if got, ok := snap.ObservedSourceHash("Demo.C0079", "Demo.C0000"); !ok || got != "source-only-edit" {
		t.Fatalf("top proof printer ObservedSourceHash = (%q, %v), want (source-only-edit, true)", got, ok)
	}

	nonModPlan, nonModOK, nonModRes := buildSyntheticChainPlan(6, false)
	pmTop := &nonModPlan.Levels[5][0]
	allPriv, _, irregular := classifyBaselinePrivateDeps(pmTop, canonicalUniqueStrings(pmTop.LocalDeps))
	if !allPriv || irregular {
		t.Fatalf("derived non-module chain top classified as allPriv=%v irregular=%v, want true/false", allPriv, irregular)
	}
	pmTop.PrivateExportDeps = map[string]bool{"Demo.C0000": true}
	allPrivMut, _, irregularMut := classifyBaselinePrivateDeps(pmTop, canonicalUniqueStrings(pmTop.LocalDeps))
	if allPrivMut || !irregularMut {
		t.Fatalf("mutated PrivateExportDeps classified as allPriv=%v irregular=%v, want false/true", allPrivMut, irregularMut)
	}
	_ = nonModOK
	_ = nonModRes
}

func TestMergeBaselineFilesShadowedDepOnlyStaysCompactAcrossChainAndV1Donor(t *testing.T) {
	const chainLen = 60
	donor := &baselineFile{
		Version: baselineSchemaVersion,
		Gen:     5,
		Modules: map[string]baselineRecord{
			"Demo.C0000": {
				OleanExportHash: "pub-donor-0",
				SourceHash:      "src-donor-0",
				CheckedGen:      5,
				AllDepsPrivate:  true,
			},
			"Demo.DonorConsumer": {
				OleanExportHash: "pub-donor-consumer",
				SourceHash:      "src-donor-consumer",
				CheckedGen:      5,
				AllDepsPrivate:  true,
				LocalDeps:       []string{"Demo.C0000"},
			},
		},
	}
	local := &baselineFile{
		Version: baselineSchemaVersion,
		Gen:     2,
		Modules: make(map[string]baselineRecord, chainLen),
	}
	local.Modules["Demo.C0000"] = baselineRecord{
		OleanExportHash: "pub-local-0-v2",
		SourceHash:      "src-local-0-v2",
		DepOnly:         true,
		AllDepsPrivate:  true,
		HashHistory: []baselineHashSpan{
			{UntilGen: 2, OleanExportHash: "pub-local-0-v1", SourceHash: "src-local-0-v1"},
		},
	}
	for i := 1; i < chainLen; i++ {
		mod := fmt.Sprintf("Demo.C%04d", i)
		prev := fmt.Sprintf("Demo.C%04d", i-1)
		gen := uint64(2)
		if i == 1 {
			gen = 1
		}
		local.Modules[mod] = baselineRecord{
			OleanExportHash: fmt.Sprintf("pub-%d", i),
			SourceHash:      fmt.Sprintf("src-%d", i),
			CheckedGen:      gen,
			AllDepsPrivate:  true,
			LocalDeps:       []string{prev},
		}
	}

	merged := mergeBaselineFiles(donor, local, "", "", false, "")
	for i := 1; i < chainLen; i++ {
		mod := fmt.Sprintf("Demo.C%04d", i)
		rec := merged.Modules[mod]
		if rec.CheckedGen == 0 || rec.hasOverrides() {
			t.Fatalf("%s lost compact epoch representation: CheckedGen=%d overrides=%v", mod, rec.CheckedGen, rec.hasOverrides())
		}
	}
	snap := newBaselineSnapshot(merged)
	if mb, ok := snap.Get("Demo.C0000"); !ok || mb.OleanExportHash != "pub-donor-0" {
		t.Fatalf("Get(Demo.C0000) = (%+v, %v), want donor pub-donor-0", mb, ok)
	}
	if h, isPriv, ok := snap.ObservedExportHash("Demo.DonorConsumer", "Demo.C0000"); !ok || !isPriv || h != "pub-donor-0" {
		t.Fatalf("donor consumer observed (%q, %v, %v), want (pub-donor-0, true, true)", h, isPriv, ok)
	}
	if h, isPriv, ok := snap.ObservedExportHash("Demo.C0001", "Demo.C0000"); !ok || !isPriv || h != "pub-local-0-v1" {
		t.Fatalf("C0001 observed (%q, %v, %v), want (pub-local-0-v1, true, true)", h, isPriv, ok)
	}
	if h, isPriv, ok := snap.ObservedExportHash("Demo.C0059", "Demo.C0000"); !ok || !isPriv || h != "pub-local-0-v2" {
		t.Fatalf("C0059 observed (%q, %v, %v), want (pub-local-0-v2, true, true)", h, isPriv, ok)
	}

	legacyDonor := &baselineFile{
		Version: 1,
		Modules: map[string]baselineRecord{
			"Demo.C0000": {
				OleanExportHash: "pub-v1-donor-0",
				SourceHash:      "src-v1-donor-0",
			},
			"Demo.LegacyConsumer": {
				OleanExportHash:      "pub-v1-consumer",
				PrivateExportDeps:    map[string]bool{"Demo.C0000": true},
				UpstreamExportHashes: map[string]string{"Demo.C0000": "pub-v1-donor-0"},
			},
		},
	}
	mergedLegacy := mergeBaselineFiles(legacyDonor, local, "", "", false, "")
	snapLegacy := newBaselineSnapshot(mergedLegacy)
	if mb, ok := snapLegacy.Get("Demo.C0000"); !ok || mb.OleanExportHash != "pub-v1-donor-0" {
		t.Fatalf("legacy Get(Demo.C0000) = (%+v, %v), want pub-v1-donor-0", mb, ok)
	}
	if h, isPriv, ok := snapLegacy.ObservedExportHash("Demo.LegacyConsumer", "Demo.C0000"); !ok || !isPriv || h != "pub-v1-donor-0" {
		t.Fatalf("legacy consumer observed (%q, %v, %v), want (pub-v1-donor-0, true, true)", h, isPriv, ok)
	}
	if h, isPriv, ok := snapLegacy.ObservedExportHash("Demo.C0059", "Demo.C0000"); !ok || !isPriv || h != "pub-local-0-v2" {
		t.Fatalf("v2 consumer over legacy donor observed (%q, %v, %v), want (pub-local-0-v2, true, true)", h, isPriv, ok)
	}
}

func TestBaselineStoreShadowedDepOnlyMaterializeAndCatchUpGC(t *testing.T) {
	donorRepo := t.TempDir()
	mustWriteFile(t, filepath.Join(donorRepo, "A.lean"), "def a := 1\n")
	mustWriteFile(t, filepath.Join(donorRepo, "B.lean"), "import A\ndef b := a\n")
	mustWriteFile(t, filepath.Join(donorRepo, "C.lean"), "import B\ndef c := b\n")
	mustWriteFile(t, filepath.Join(donorRepo, "D.lean"), "def d := 1\n")
	runGit(t, donorRepo, "init")
	runGit(t, donorRepo, "add", ".")
	runGit(t, donorRepo, "commit", "-m", "init")
	head := runGit(t, donorRepo, "rev-parse", "HEAD")

	donorOverlay := t.TempDir()
	wtOverlay := t.TempDir()
	donorLayout := &ProjectLayout{ProjectRoot: donorRepo, OverlayRoot: OverlayDir(donorOverlay)}
	wtNoDonorLayout := &ProjectLayout{ProjectRoot: donorRepo, OverlayRoot: OverlayDir(wtOverlay)}
	wtLayout := &ProjectLayout{
		ProjectRoot:     donorRepo,
		OverlayRoot:     OverlayDir(wtOverlay),
		DonorOverlayLib: OverlayLibDir(filepath.Join(donorOverlay, "lib", "lean")),
	}

	headers := map[string]ParsedHeader{
		"A": {IsModule: false},
		"B": {IsModule: false, Imports: []leanlex.ImportSpec{{Module: "A"}}},
		"C": {IsModule: false, Imports: []leanlex.ImportSpec{{Module: "B"}}},
		"D": {IsModule: false},
	}
	buildPlan := func(layout *ProjectLayout) *CheckPlan {
		nodes := make(map[string]*PlannedModule, len(headers))
		for mod, hdr := range headers {
			var local []string
			for _, imp := range hdr.Imports {
				local = append(local, imp.Module)
			}
			abs := filepath.Join(donorRepo, mod+".lean")
			src, err := os.ReadFile(abs)
			if err != nil {
				t.Fatal(err)
			}
			nodes[mod] = &PlannedModule{
				Module:      mod,
				AbsFile:     abs,
				Source:      src,
				HasAnalysis: true,
				Header:      hdr,
				LocalDeps:   local,
				IsTarget:    true,
			}
		}
		lvls, err := levelModuleGraph(nodes)
		if err != nil {
			t.Fatal(err)
		}
		p := &CheckPlan{All: true, Layout: layout, Levels: make([][]PlannedModule, len(lvls))}
		for i, names := range lvls {
			for _, m := range names {
				p.Levels[i] = append(p.Levels[i], *nodes[m])
			}
		}
		return p
	}

	donorRes := map[string]ResolvedModuleArtifact{
		"A": {Module: "A", OleanExportHash: "a1", PrivateExportHash: "a1", SourceHash: "sa1"},
		"B": {Module: "B", OleanExportHash: "b1", PrivateExportHash: "b1", SourceHash: "sb1"},
		"C": {Module: "C", OleanExportHash: "c1", PrivateExportHash: "c1", SourceHash: "sc1"},
		"D": {Module: "D", OleanExportHash: "d1", PrivateExportHash: "d1", SourceHash: "sd1"},
	}
	NewBaselineStore().Update(donorLayout, buildPlan(donorLayout), map[string]bool{"A": true, "B": true}, donorRes)

	localRes := mapsCloneResolved(donorRes)
	localRes["A"] = ResolvedModuleArtifact{Module: "A", OleanExportHash: "a2", PrivateExportHash: "a2", SourceHash: "sa2"}
	localRes["B"] = ResolvedModuleArtifact{Module: "B", OleanExportHash: "b2", PrivateExportHash: "b2", SourceHash: "sb2"}
	NewBaselineStore().Update(wtNoDonorLayout, buildPlan(wtNoDonorLayout), map[string]bool{"C": true}, localRes)

	wtStore := NewBaselineStore()
	wtStore.Update(wtLayout, buildPlan(wtLayout), map[string]bool{"D": true}, localRes)

	rawMat, ok := wtStore.readFile(filepath.Join(wtOverlay, "last_hashes.json"))
	if !ok {
		t.Fatal("failed to read materialized baseline")
	}
	if rawMat.Modules["C"].CheckedGen == 0 || rawMat.Modules["C"].hasOverrides() {
		t.Fatalf("expected materialized C to stay compact without overrides, got %+v", rawMat.Modules["C"])
	}

	snap1 := NewBaselineStore().Load(wtLayout)
	if mb, ok := snap1.Get("A"); !ok || mb.OleanExportHash != "a1" || mb.GitHead != head {
		t.Fatalf("after materialize Get(A) = (%+v, %v), want a1 at head %s", mb, ok, head)
	}
	if h, isPriv, ok := snap1.ObservedExportHash("B", "A"); !ok || !isPriv || h != "a1" {
		t.Fatalf("donor B->A = (%q, %v, %v), want (a1, true, true)", h, isPriv, ok)
	}
	if h, isPriv, ok := snap1.ObservedExportHash("C", "A"); !ok || !isPriv || h != "a2" {
		t.Fatalf("local C->A = (%q, %v, %v), want (a2, true, true)", h, isPriv, ok)
	}
	if h, isPriv, ok := snap1.ObservedExportHash("C", "B"); !ok || !isPriv || h != "b2" {
		t.Fatalf("local C->B = (%q, %v, %v), want (b2, true, true)", h, isPriv, ok)
	}

	wtStore.Update(wtLayout, buildPlan(wtLayout), map[string]bool{"A": true, "B": true, "C": true}, localRes)
	rawAfter, ok := wtStore.readFile(filepath.Join(wtOverlay, "last_hashes.json"))
	if !ok {
		t.Fatal("failed to read materialized baseline after catch-up")
	}
	for _, mod := range []string{"A", "B", "C", "D"} {
		rec := rawAfter.Modules[mod]
		if len(rec.HashHistory) != 0 || len(rec.DepsHistory) != 0 || rec.hasOverrides() {
			t.Fatalf("expected clean compacted %s after catch-up, got %+v", mod, rec)
		}
	}
}

func TestBaselineStoreRandomizedOracleEquivalence(t *testing.T) {
	rng := rand.New(rand.NewSource(99))

	oracleUpdate := func(oracle map[string]ModuleBaseline, plan *CheckPlan, okMods map[string]bool, resolved map[string]ResolvedModuleArtifact) {
		for _, lvl := range plan.Levels {
			for _, pm := range lvl {
				if !okMods[pm.Module] {
					continue
				}
				res, ok := resolved[pm.Module]
				if !ok {
					continue
				}
				upExp := map[string]string{}
				privDeps := map[string]bool{}
				for _, d := range pm.LocalDeps {
					if dr, ok := resolved[d]; ok {
						if h := EffectiveUpstreamExportHash(&pm, d, dr); h != "" {
							upExp[d] = h
						}
					}
				}
				for d, isPriv := range pm.PrivateExportDeps {
					if isPriv {
						privDeps[d] = true
						if dr, ok := resolved[d]; ok {
							if h := EffectiveUpstreamExportHash(&pm, d, dr); h != "" {
								upExp[d] = h
							}
						}
					}
				}
				var upAx, upSrc map[string]string
				if pm.InspectsAxioms {
					upAx = map[string]string{}
					for _, td := range pm.TransitiveDeps {
						if r, ok := resolved[td]; ok && r.AxiomDigest != "" {
							upAx[td] = r.AxiomDigest
						}
					}
				}
				if pm.PrintsProofs {
					upSrc = map[string]string{}
					for _, td := range pm.TransitiveDeps {
						if r, ok := resolved[td]; ok && r.SourceHash != "" {
							upSrc[td] = r.SourceHash
						}
					}
				}
				oracle[pm.Module] = ModuleBaseline{
					OleanExportHash:      res.OleanExportHash,
					PrivateExportHash:    res.effectivePrivateExportHash(),
					AxiomDigest:          res.AxiomDigest,
					SourceHash:           effectiveSourceHash(&pm, res),
					PrivateExportDeps:    privDeps,
					UpstreamExportHashes: upExp,
					UpstreamAxiomDigests: upAx,
					UpstreamSourceHashes: upSrc,
				}
			}
		}
	}

	for trial := 0; trial < 40; trial++ {
		n := 4 + rng.Intn(8)
		mods := make([]string, n)
		for i := range n {
			mods[i] = fmt.Sprintf("M%02d", i)
		}
		wtDir := t.TempDir()
		layout := &ProjectLayout{OverlayRoot: OverlayDir(wtDir)}
		store := NewBaselineStore()
		oracle := map[string]ModuleBaseline{}

		headers := make(map[string]ParsedHeader, n)
		inspects := make(map[string]bool)
		prints := make(map[string]bool)
		resolved := make(map[string]ResolvedModuleArtifact, n)

		rebuildGraph := func() {
			for i, m := range mods {
				isMod := rng.Float64() < 0.5
				var imps []leanlex.ImportSpec
				for j := 0; j < i; j++ {
					if rng.Float64() < 0.35 {
						imps = append(imps, leanlex.ImportSpec{
							Module:     mods[j],
							ImportAll:  rng.Float64() < 0.4,
							IsExported: rng.Float64() < 0.5,
						})
					}
				}
				headers[m] = ParsedHeader{IsModule: isMod, Imports: imps}
				inspects[m] = rng.Float64() < 0.2
				prints[m] = rng.Float64() < 0.2
			}
		}
		rebuildGraph()
		for _, m := range mods {
			resolved[m] = ResolvedModuleArtifact{
				Module:            m,
				IsModule:          headers[m].IsModule,
				OleanExportHash:   "pub0-" + m,
				PrivateExportHash: "priv0-" + m,
				AxiomDigest:       "ax0-" + m,
				SourceHash:        "src0-" + m,
			}
		}

		for step := 0; step < 15; step++ {
			if step > 0 && rng.Float64() < 0.25 {
				// Mutate imports on one random node to exercise DepsHistory.
				idx := 1 + rng.Intn(n-1)
				m := mods[idx]
				var imps []leanlex.ImportSpec
				for j := 0; j < idx; j++ {
					if rng.Float64() < 0.35 {
						imps = append(imps, leanlex.ImportSpec{
							Module:     mods[j],
							ImportAll:  rng.Float64() < 0.4,
							IsExported: rng.Float64() < 0.5,
						})
					}
				}
				headers[m] = ParsedHeader{IsModule: headers[m].IsModule, Imports: imps}
			}
			// Mutate hashes (including reverts to version 0/1/2).
			for _, m := range mods {
				if rng.Float64() < 0.3 {
					r := resolved[m]
					v := rng.Intn(3)
					r.OleanExportHash = fmt.Sprintf("pub%d-%s", v, m)
					if headers[m].IsModule {
						r.PrivateExportHash = fmt.Sprintf("priv%d-%s", rng.Intn(3), m)
					} else {
						r.PrivateExportHash = r.OleanExportHash
					}
					r.AxiomDigest = fmt.Sprintf("ax%d-%s", rng.Intn(3), m)
					r.SourceHash = fmt.Sprintf("src%d-%s", rng.Intn(3), m)
					resolved[m] = r
				}
			}

			nodes := make(map[string]*PlannedModule, n)
			for _, m := range mods {
				var local []string
				for _, imp := range headers[m].Imports {
					local = append(local, imp.Module)
				}
				nodes[m] = &PlannedModule{
					Module:         m,
					AbsFile:        "/ws/" + m + ".lean",
					HasAnalysis:    true,
					Header:         headers[m],
					LocalDeps:      local,
					InspectsAxioms: inspects[m],
					PrintsProofs:   prints[m],
					IsTarget:       rng.Float64() < 0.5,
				}
			}
			lvls, err := levelModuleGraph(nodes)
			if err != nil {
				t.Fatal(err)
			}
			plan := &CheckPlan{Layout: layout, Levels: make([][]PlannedModule, len(lvls))}
			for li, names := range lvls {
				for _, m := range names {
					plan.Levels[li] = append(plan.Levels[li], *nodes[m])
				}
			}

			okMods := make(map[string]bool)
			waveResolved := make(map[string]ResolvedModuleArtifact)
			for _, m := range mods {
				if rng.Float64() < 0.5 {
					okMods[m] = true
				}
				if rng.Float64() < 0.4 {
					waveResolved[m] = resolved[m]
				}
			}
			if len(okMods) == 0 {
				okMods[mods[0]] = true
			}

			// Verify NextRippleTargets against brute-force oracle BEFORE Update.
			rd := buildTestRevDepsFromHeaders(headers, inspects)
			rd.PrintsProofs = prints
			snap := NewBaselineStore().Load(layout)
			already := map[string]bool{}
			for _, m := range mods {
				if rng.Float64() < 0.15 {
					already[m] = true
				}
			}
			gotFiles, gotMods, err := NextRippleTargets(plan, snap, waveResolved, &rd, already, nil)
			if err != nil {
				t.Fatalf("trial %d step %d: NextRippleTargets error: %v", trial, step, err)
			}
			wantFiles, wantMods := refNextRippleTargets(plan, oracle, waveResolved, rd, already)
			if !reflect.DeepEqual(gotFiles, wantFiles) || !reflect.DeepEqual(gotMods, wantMods) {
				t.Fatalf("trial %d step %d: NextRippleTargets mismatch:\ngot  %v / %v\nwant %v / %v", trial, step, gotMods, gotFiles, wantMods, wantFiles)
			}

			// Update both compact store and brute-force oracle, then verify every observed upstream hash.
			store.Update(layout, plan, okMods, resolved)
			oracleUpdate(oracle, plan, okMods, resolved)
			after := NewBaselineStore().Load(layout)
			if after.Len() != len(oracle) {
				t.Fatalf("trial %d step %d: len=%d want %d", trial, step, after.Len(), len(oracle))
			}
			for c, omb := range oracle {
				for _, d := range mods {
					if d == c {
						continue
					}
					wantExp := omb.UpstreamExportHashes[d]
					wantPriv := omb.PrivateExportDeps[d]
					gotExp, gotPriv, okExp := after.ObservedExportHash(c, d)
					if (wantExp != "") != okExp || gotExp != wantExp || (wantExp != "" && gotPriv != wantPriv) {
						t.Fatalf("trial %d step %d: ObservedExportHash(%s,%s)=(%q,%v,%v) want (%q,%v)", trial, step, c, d, gotExp, gotPriv, okExp, wantExp, wantPriv)
					}
					wantAx := omb.UpstreamAxiomDigests[d]
					gotAx, okAx := after.ObservedAxiomDigest(c, d)
					if (wantAx != "") != okAx || gotAx != wantAx {
						t.Fatalf("trial %d step %d: ObservedAxiomDigest(%s,%s)=(%q,%v) want %q", trial, step, c, d, gotAx, okAx, wantAx)
					}
					wantSrc := omb.UpstreamSourceHashes[d]
					gotSrc, okSrc := after.ObservedSourceHash(c, d)
					if (wantSrc != "") != okSrc || gotSrc != wantSrc {
						t.Fatalf("trial %d step %d: ObservedSourceHash(%s,%s)=(%q,%v) want %q", trial, step, c, d, gotSrc, okSrc, wantSrc)
					}
				}
			}
		}
	}
}

func BenchmarkBaselineStore1000Modules(b *testing.B) {
	plan, okMods, resolved := buildSyntheticLayeredPlan(25, 40)
	wtDir := b.TempDir()
	layout := &ProjectLayout{OverlayRoot: OverlayDir(wtDir)}
	plan.Layout = layout
	store := NewBaselineStore()
	store.Update(layout, plan, okMods, resolved)
	st, err := os.Stat(filepath.Join(wtDir, "last_hashes.json"))
	if err != nil {
		b.Fatal(err)
	}
	fileBytes := st.Size()

	b.Run("LoadCold", func(b *testing.B) {
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			snap := NewBaselineStore().Load(layout)
			if snap.Len() != 1000 {
				b.Fatalf("len=%d", snap.Len())
			}
		}
		b.StopTimer()
		b.ReportMetric(float64(fileBytes), "baseline-bytes")
	})

	b.Run("UpdateNoopColdStore", func(b *testing.B) {
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			NewBaselineStore().Update(layout, plan, okMods, resolved)
		}
		b.StopTimer()
		b.ReportMetric(float64(fileBytes), "baseline-bytes")
	})

	b.Run("UpdateSingleEdit", func(b *testing.B) {
		editResolved := mapsCloneResolved(resolved)
		editMod := "Demo.L24.M000"
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			h := fmt.Sprintf("%064x", i+100000)
			r := editResolved[editMod]
			r.OleanExportHash, r.PrivateExportHash, r.SourceHash = h, h, h
			editResolved[editMod] = r
			NewBaselineStore().Update(layout, plan, map[string]bool{editMod: true}, editResolved)
		}
		b.StopTimer()
		b.ReportMetric(float64(fileBytes), "baseline-bytes")
	})
}

func buildSyntheticChainPlan(n int, isModule bool) (*CheckPlan, map[string]bool, map[string]ResolvedModuleArtifact) {
	nodes := make(map[string]*PlannedModule, n)
	okMods := make(map[string]bool, n)
	resolved := make(map[string]ResolvedModuleArtifact, n)
	for i := 0; i < n; i++ {
		mod := fmt.Sprintf("Demo.C%04d", i)
		var imps []leanlex.ImportSpec
		var localDeps []string
		if i > 0 {
			prev := fmt.Sprintf("Demo.C%04d", i-1)
			imps = []leanlex.ImportSpec{{Module: prev}}
			localDeps = []string{prev}
		}
		nodes[mod] = &PlannedModule{
			Module:      mod,
			AbsFile:     "/ws/" + mod + ".lean",
			HasAnalysis: true,
			Header:      ParsedHeader{IsModule: isModule, Imports: imps},
			LocalDeps:   localDeps,
			IsTarget:    true,
		}
		okMods[mod] = true
		h := fmt.Sprintf("%064x", i+1)
		resolved[mod] = ResolvedModuleArtifact{
			Module:            mod,
			IsModule:          isModule,
			OleanExportHash:   h,
			PrivateExportHash: h,
			AxiomDigest:       h,
			SourceHash:        h,
		}
	}
	levelNames, err := levelModuleGraph(nodes)
	if err != nil {
		panic(err)
	}
	plan := &CheckPlan{All: true, Levels: make([][]PlannedModule, len(levelNames))}
	for lv, names := range levelNames {
		plan.Levels[lv] = make([]PlannedModule, 0, len(names))
		for _, mod := range names {
			plan.Levels[lv] = append(plan.Levels[lv], *nodes[mod])
		}
	}
	return plan, okMods, resolved
}

func BenchmarkBaselineStoreChainScaling(b *testing.B) {
	const chainLen = 400

	b.Run("UpdateNoopNonModuleChain400", func(b *testing.B) {
		plan, okMods, resolved := buildSyntheticChainPlan(chainLen, false)
		wtDir := b.TempDir()
		layout := &ProjectLayout{OverlayRoot: OverlayDir(wtDir)}
		plan.Layout = layout
		store := NewBaselineStore()
		store.Update(layout, plan, okMods, resolved)
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			store.Update(layout, plan, okMods, resolved)
		}
	})

	b.Run("UpdateBottomSourceEditModuleChain400", func(b *testing.B) {
		plan, okMods, resolved := buildSyntheticChainPlan(chainLen, true)
		wtDir := b.TempDir()
		layout := &ProjectLayout{OverlayRoot: OverlayDir(wtDir)}
		plan.Layout = layout
		store := NewBaselineStore()
		store.Update(layout, plan, okMods, resolved)
		edited := mapsCloneResolved(resolved)
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			r0 := edited["Demo.C0000"]
			r0.SourceHash = fmt.Sprintf("%064x", i+100000)
			edited["Demo.C0000"] = r0
			store.Update(layout, plan, okMods, edited)
		}
	})

	b.Run("MergeShadowedDepOnlyNonModuleChain200", func(b *testing.B) {
		const mergeLen = 200
		donor := &baselineFile{
			Version: baselineSchemaVersion,
			Gen:     1,
			Modules: map[string]baselineRecord{
				"Demo.C0000": {
					OleanExportHash: "pub-donor-0",
					SourceHash:      "src-donor-0",
					CheckedGen:      1,
					AllDepsPrivate:  true,
				},
			},
		}
		local := &baselineFile{
			Version: baselineSchemaVersion,
			Gen:     1,
			Modules: make(map[string]baselineRecord, mergeLen),
		}
		local.Modules["Demo.C0000"] = baselineRecord{
			OleanExportHash: "pub-local-0",
			SourceHash:      "src-local-0",
			DepOnly:         true,
			AllDepsPrivate:  true,
		}
		for i := 1; i < mergeLen; i++ {
			mod := fmt.Sprintf("Demo.C%04d", i)
			prev := fmt.Sprintf("Demo.C%04d", i-1)
			local.Modules[mod] = baselineRecord{
				OleanExportHash: fmt.Sprintf("pub-%d", i),
				SourceHash:      fmt.Sprintf("src-%d", i),
				CheckedGen:      1,
				AllDepsPrivate:  true,
				LocalDeps:       []string{prev},
			}
		}
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			merged := mergeBaselineFiles(donor, local, "", "", false, "")
			if len(merged.Modules) != mergeLen {
				b.Fatalf("modules=%d", len(merged.Modules))
			}
		}
	})
}
