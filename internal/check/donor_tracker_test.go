package check

import (
	"context"
	"crypto/sha256"
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"testing"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/workspace"
)

func TestDonorTrackerMatchesDirectDonorMustElaborate(t *testing.T) {
	donorLib := filepath.Join(t.TempDir(), "donor", "lib", "lean")
	casLib := filepath.Join(t.TempDir(), "modules", "aa", "key", "lib", "lean")

	makePre := func(mod, expHash string, unstubbed bool) *workspace.ResolvedModuleArtifact {
		base := workspace.ModuleArtifactBase(donorLib, mod)
		return &workspace.ResolvedModuleArtifact{
			Module:           mod,
			BaseOleanPath:    base,
			OleanParts:       []string{base},
			OleanExportHash:  expHash,
			AxiomDigest:      "ax-" + mod,
			Unstubbed:        unstubbed,
			BackendCompiled:  true,
			DonorTraceLoaded: true,
		}
	}

	// Diamond + tail DAG: A -> B, A -> C, {B, C} -> D -> E
	buildPlan := func(withDonorBuildDir bool, aInitial workspace.ModulePlanKind) *workspace.CheckPlan {
		layout := &workspace.ProjectLayout{}
		if withDonorBuildDir {
			layout.DonorLocalBuildDir = workspace.ReadOnlySearchDir(donorLib)
		}
		aPre := makePre("Demo.A", "exp-a", true)
		bPre := makePre("Demo.B", "exp-b", true)
		cPre := makePre("Demo.C", "exp-c", true)
		dPre := makePre("Demo.D", "exp-d", true)
		ePre := makePre("Demo.E", "exp-e", true)
		aNode := workspace.PlannedModule{Module: "Demo.A", InitialPlan: aInitial, PreResolved: aPre}
		if aInitial != workspace.PlanLinkDonor {
			aNode.PreResolved = nil
		}
		return &workspace.CheckPlan{
			Layout: layout,
			Levels: [][]workspace.PlannedModule{
				{aNode},
				{
					{Module: "Demo.B", InitialPlan: workspace.PlanLinkDonor, LocalDeps: []string{"Demo.A"}, TransitiveDeps: []string{"Demo.A"}, PreResolved: bPre},
					{Module: "Demo.C", InitialPlan: workspace.PlanLinkDonor, LocalDeps: []string{"Demo.A"}, TransitiveDeps: []string{"Demo.A"}, PreResolved: cPre},
				},
				{
					{Module: "Demo.D", InitialPlan: workspace.PlanLinkDonor, LocalDeps: []string{"Demo.B", "Demo.C"}, TransitiveDeps: []string{"Demo.A", "Demo.B", "Demo.C"}, PreResolved: dPre},
				},
				{
					{Module: "Demo.E", InitialPlan: workspace.PlanLinkDonor, LocalDeps: []string{"Demo.D"}, TransitiveDeps: []string{"Demo.A", "Demo.B", "Demo.C", "Demo.D"}, PreResolved: ePre, IsTarget: true},
				},
			},
		}
	}

	type scenario struct {
		name              string
		withDonorBuildDir bool
		aInitial          workspace.ModulePlanKind
		mutateResolved    func(mod string, r *workspace.ResolvedModuleArtifact) (keep bool)
		wantMust          map[string][2]bool // [needUnstubbed=false, needUnstubbed=true]
	}

	scenarios := []scenario{
		{
			name:              "all_donor_valid",
			withDonorBuildDir: true,
			aInitial:          workspace.PlanLinkDonor,
			wantMust: map[string][2]bool{
				"Demo.A": {false, false},
				"Demo.B": {false, false},
				"Demo.C": {false, false},
				"Demo.D": {false, false},
				"Demo.E": {false, false},
			},
		},
		{
			name:              "root_diverged_cas_path_poisons_all_transitive",
			withDonorBuildDir: true,
			aInitial:          workspace.PlanLinkDonor,
			mutateResolved: func(mod string, r *workspace.ResolvedModuleArtifact) bool {
				if mod == "Demo.A" {
					r.BaseOleanPath = workspace.ModuleArtifactBase(casLib, mod)
				}
				return true
			},
			wantMust: map[string][2]bool{
				"Demo.A": {false, false},
				"Demo.B": {true, true},
				"Demo.C": {true, true},
				"Demo.D": {true, true},
				"Demo.E": {true, true},
			},
		},
		{
			name:              "mid_dag_branch_C_diverged_hash_poisons_D_and_E_only",
			withDonorBuildDir: false,
			aInitial:          workspace.PlanLinkDonor,
			mutateResolved: func(mod string, r *workspace.ResolvedModuleArtifact) bool {
				if mod == "Demo.C" {
					r.OleanExportHash = "exp-c-changed"
				}
				return true
			},
			wantMust: map[string][2]bool{
				"Demo.A": {false, false},
				"Demo.B": {false, false},
				"Demo.C": {false, false},
				"Demo.D": {true, true},
				"Demo.E": {true, true},
			},
		},
		{
			name:              "donor_build_dir_mismatch_for_non_donor_root",
			withDonorBuildDir: true,
			aInitial:          workspace.PlanElaborate,
			mutateResolved: func(mod string, r *workspace.ResolvedModuleArtifact) bool {
				if mod == "Demo.A" {
					r.BaseOleanPath = workspace.ModuleArtifactBase(casLib, mod)
				}
				return true
			},
			wantMust: map[string][2]bool{
				"Demo.A": {true, true},
				"Demo.B": {true, true},
				"Demo.C": {true, true},
				"Demo.D": {true, true},
				"Demo.E": {true, true},
			},
		},
		{
			name:              "stubbed_root_poisons_all_dependents",
			withDonorBuildDir: true,
			aInitial:          workspace.PlanLinkDonor,
			mutateResolved: func(mod string, r *workspace.ResolvedModuleArtifact) bool {
				if mod == "Demo.A" {
					r.HasStubbedTheorems = true
				}
				return true
			},
			wantMust: map[string][2]bool{
				"Demo.A": {false, false},
				"Demo.B": {true, true},
				"Demo.C": {true, true},
				"Demo.D": {true, true},
				"Demo.E": {true, true},
			},
		},
		{
			name:              "not_unstubbed_root_allows_non_unstubbed_blocks_unstubbed",
			withDonorBuildDir: true,
			aInitial:          workspace.PlanLinkDonor,
			mutateResolved: func(mod string, r *workspace.ResolvedModuleArtifact) bool {
				if mod == "Demo.A" {
					r.Unstubbed = false
				}
				return true
			},
			wantMust: map[string][2]bool{
				"Demo.A": {false, false},
				"Demo.B": {false, true},
				"Demo.C": {false, true},
				"Demo.D": {false, true},
				"Demo.E": {false, true},
			},
		},
		{
			name:              "missing_failed_branch_B_poisons_D_and_E",
			withDonorBuildDir: true,
			aInitial:          workspace.PlanLinkDonor,
			mutateResolved: func(mod string, r *workspace.ResolvedModuleArtifact) bool {
				return mod != "Demo.B"
			},
			wantMust: map[string][2]bool{
				"Demo.A": {false, false},
				"Demo.B": {false, false},
				"Demo.C": {false, false},
				"Demo.D": {true, true},
				"Demo.E": {true, true},
			},
		},
	}

	for _, sc := range scenarios {
		t.Run(sc.name, func(t *testing.T) {
			plan := buildPlan(sc.withDonorBuildDir, sc.aInitial)
			tracker := newDonorTracker(plan, 5)
			resolved := make(map[string]workspace.ResolvedModuleArtifact, 5)

			for _, lvl := range plan.Levels {
				for i := range lvl {
					pm := &lvl[i]
					for idx, needUnstubbed := range []bool{false, true} {
						gotMust, gotArt := donorMustElaborateWithTracker(plan, pm, resolved, tracker, false, false, needUnstubbed)
						directMust, directArt := donorMustElaborate(plan, pm, resolved, false, false, needUnstubbed)
						if gotMust != directMust {
							t.Fatalf("%s (needUnstubbed=%v): tracker=%v != direct=%v", pm.Module, needUnstubbed, gotMust, directMust)
						}
						if (gotArt == nil) != (directArt == nil) {
							t.Fatalf("%s (needUnstubbed=%v): art nil mismatch tracker=%v direct=%v", pm.Module, needUnstubbed, gotArt == nil, directArt == nil)
						}
						if want := sc.wantMust[pm.Module][idx]; gotMust != want {
							t.Fatalf("%s (needUnstubbed=%v): got must=%v, want %v", pm.Module, needUnstubbed, gotMust, want)
						}
					}

					art := *makePre(pm.Module, fmt.Sprintf("exp-%s", string(pm.Module[len(pm.Module)-1]-'A'+'a')), true)
					keep := true
					if sc.mutateResolved != nil {
						keep = sc.mutateResolved(pm.Module, &art)
					}
					if keep {
						resolved[pm.Module] = art
						tracker.record(pm, art)
					}
				}
			}
		})
	}

	// Synthetic plan fallback: TransitiveDeps populated with empty LocalDeps.
	t.Run("synthetic_transitive_only_deps", func(t *testing.T) {
		plan := buildPlan(true, workspace.PlanLinkDonor)
		tracker := newDonorTracker(plan, 5)
		resolved := map[string]workspace.ResolvedModuleArtifact{
			"Demo.A": *makePre("Demo.A", "exp-a", true),
			"Demo.B": *makePre("Demo.B", "exp-b", true),
		}
		pm := workspace.PlannedModule{
			Module:         "Demo.Synth",
			InitialPlan:    workspace.PlanLinkDonor,
			TransitiveDeps: []string{"Demo.A", "Demo.B"},
			PreResolved:    makePre("Demo.Synth", "exp-s", true),
		}
		gotMust, _ := donorMustElaborateWithTracker(plan, &pm, resolved, tracker, false, false, false)
		directMust, _ := donorMustElaborate(plan, &pm, resolved, false, false, false)
		if gotMust != directMust || gotMust {
			t.Fatalf("expected synthetic valid deps to link donor: tracker=%v direct=%v", gotMust, directMust)
		}
		diverged := resolved["Demo.A"]
		diverged.OleanExportHash = "exp-a-diverged"
		resolved["Demo.A"] = diverged
		gotMust, _ = donorMustElaborateWithTracker(plan, &pm, resolved, tracker, false, false, false)
		directMust, _ = donorMustElaborate(plan, &pm, resolved, false, false, false)
		if gotMust != directMust || !gotMust {
			t.Fatalf("expected synthetic diverged dep to force elaboration: tracker=%v direct=%v", gotMust, directMust)
		}
	})
}

func TestExecutePlan_MidDAGDivergenceFailedDepAndAxiomUnstubbed(t *testing.T) {
	t.Run("mid_dag_divergence_forces_downstream_to_cas", func(t *testing.T) {
		projRoot := t.TempDir()
		cacheDir := t.TempDir()
		donorLib := filepath.Join(t.TempDir(), "donor", "lib", "lean")
		tcDigest := workspace.Hash256(sha256.Sum256([]byte("test-tc")))
		layout := &workspace.ProjectLayout{
			ProjectRoot:        projRoot,
			PackageName:        "demo",
			Toolchain:          workspace.Toolchain{Digest: tcDigest},
			DonorLocalBuildDir: workspace.ReadOnlySearchDir(donorLib),
		}

		const n = 8
		const divergeAt = 3
		levels := make([][]workspace.PlannedModule, n)
		names := make([]string, n)
		resolved := make(map[string]workspace.ResolvedModuleArtifact, n)

		for i := 0; i < n; i++ {
			mod := fmt.Sprintf("Demo.M%d", i)
			names[i] = mod
			absFile := filepath.Join(projRoot, "Demo", fmt.Sprintf("M%d.lean", i))
			var localDeps, transDeps []string
			var imports []workspace.ImportSpec
			if i > 0 {
				localDeps = []string{names[i-1]}
				transDeps = append([]string(nil), names[:i]...)
				imports = []workspace.ImportSpec{{Module: names[i-1], IsExported: true}}
			}
			src := []byte(fmt.Sprintf("def x%d := %d\n", i, i))
			srcHash := workspace.Hash256(sha256.Sum256(src))
			optsHash := workspace.Hash256(sha256.Sum256([]byte("opts")))
			donorBase := workspace.ModuleArtifactBase(donorLib, mod)
			pm := workspace.PlannedModule{
				Module:         mod,
				AbsFile:        absFile,
				Header:         workspace.ParsedHeader{Imports: imports},
				Source:         src,
				SourceHash:     srcHash,
				OptsHash:       optsHash,
				LocalDeps:      localDeps,
				TransitiveDeps: transDeps,
				InitialPlan:    workspace.PlanLinkDonor,
				IsTarget:       i == n-1,
				HasAnalysis:    true,
				PreResolved: &workspace.ResolvedModuleArtifact{
					Module:           mod,
					BaseOleanPath:    donorBase,
					OleanParts:       []string{donorBase},
					OleanExportHash:  fmt.Sprintf("donor-exp-%d", i),
					AxiomDigest:      fmt.Sprintf("ax-%d", i),
					Unstubbed:        true,
					BackendCompiled:  true,
					DonorTraceLoaded: true,
				},
			}
			if i < divergeAt {
				resolved[mod] = *pm.PreResolved
				levels[i] = []workspace.PlannedModule{pm}
				continue
			}
			if i == divergeAt {
				pm.InitialPlan = workspace.PlanElaborate
				pm.PreResolved = nil
			}
			// Populate valid CAS bundle for modules >= divergeAt.
			spec := layout.SetupSpecForFile(absFile)
			casKey := workspace.ComputeModuleCASKeyForModule(tcDigest, spec.PackageName, pm, resolved)
			ovLib := workspace.ModuleCASOverlayLib(cacheDir, casKey)
			oleanPath := workspace.ModuleArtifactBase(string(ovLib), mod)
			if err := os.MkdirAll(filepath.Dir(oleanPath), 0o755); err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(oleanPath, []byte("cas-olean"), 0o644); err != nil {
				t.Fatal(err)
			}
			upExpDigest, _ := workspace.ComputeUpstreamExportsDigest(pm, resolved)
			casExp := fmt.Sprintf("cas-exp-%d", i)
			meta := workspace.FastModuleMeta{
				SchemaVersion:         workspace.FastMetaSchemaVersion,
				Module:                mod,
				DirectImports:         imports,
				SourceHash:            srcHash.Hex(),
				SemanticOptsHash:      optsHash.Hex(),
				UpstreamExportsDigest: upExpDigest,
				OleanExportHash:       casExp,
				AxiomDigest:           fmt.Sprintf("ax-%d", i),
				Unstubbed:             true,
				BackendCompiled:       true,
				OleanParts:            []string{oleanPath},
			}
			if err := workspace.SaveFastModuleMeta(ovLib, meta); err != nil {
				t.Fatal(err)
			}
			resolved[mod] = workspace.ResolvedModuleArtifact{
				Module:          mod,
				BaseOleanPath:   oleanPath,
				OleanParts:      []string{oleanPath},
				OleanExportHash: casExp,
				AxiomDigest:     fmt.Sprintf("ax-%d", i),
				Unstubbed:       true,
				BackendCompiled: true,
			}
			levels[i] = []workspace.PlannedModule{pm}
		}

		plan := &workspace.CheckPlan{Layout: layout, Levels: levels}
		w := &waveExecContext{cacheDir: cacheDir, canonProj: projRoot}
		mods, okMods, gotRes, allOK, _, fail := w.executePlan(context.Background(), plan)
		if !allOK || fail != nil || len(mods) != n || len(okMods) != n {
			t.Fatalf("executePlan failed: allOK=%v fail=%v mods=%d ok=%d", allOK, fail, len(mods), len(okMods))
		}
		for i := 0; i < divergeAt; i++ {
			want := fmt.Sprintf("donor-exp-%d", i)
			if got := gotRes[names[i]].OleanExportHash; got != want {
				t.Fatalf("%s: expected donor %q, got %q", names[i], want, got)
			}
		}
		for i := divergeAt; i < n; i++ {
			want := fmt.Sprintf("cas-exp-%d", i)
			if got := gotRes[names[i]].OleanExportHash; got != want {
				t.Fatalf("%s: expected CAS %q after divergence at %d, got %q", names[i], want, divergeAt, got)
			}
		}
	})

	t.Run("failed_upstream_skips_all_downstream", func(t *testing.T) {
		projRoot := t.TempDir()
		donorLib := filepath.Join(t.TempDir(), "donor", "lib", "lean")
		makeDonor := func(mod string, localDeps, transDeps []string) workspace.PlannedModule {
			base := workspace.ModuleArtifactBase(donorLib, mod)
			return workspace.PlannedModule{
				Module:         mod,
				AbsFile:        filepath.Join(projRoot, mod+".lean"),
				LocalDeps:      localDeps,
				TransitiveDeps: transDeps,
				InitialPlan:    workspace.PlanLinkDonor,
				HasAnalysis:    true,
				PreResolved: &workspace.ResolvedModuleArtifact{
					Module:           mod,
					BaseOleanPath:    base,
					OleanParts:       []string{base},
					OleanExportHash:  "exp-" + mod,
					Unstubbed:        true,
					BackendCompiled:  true,
					DonorTraceLoaded: true,
				},
			}
		}
		plan := &workspace.CheckPlan{
			Layout: &workspace.ProjectLayout{
				ProjectRoot:        projRoot,
				DonorLocalBuildDir: workspace.ReadOnlySearchDir(donorLib),
			},
			Levels: [][]workspace.PlannedModule{
				{makeDonor("Demo.A", nil, nil)},
				{makeDonor("Demo.B", []string{"Demo.Missing"}, []string{"Demo.Missing"})},
				{makeDonor("Demo.C", []string{"Demo.B"}, []string{"Demo.Missing", "Demo.B"})},
				{makeDonor("Demo.D", []string{"Demo.A", "Demo.C"}, []string{"Demo.A", "Demo.Missing", "Demo.B", "Demo.C"})},
			},
		}
		w := &waveExecContext{canonProj: projRoot}
		mods, okMods, gotRes, allOK, _, fail := w.executePlan(context.Background(), plan)
		if allOK || fail != nil || len(mods) != 4 {
			t.Fatalf("unexpected executePlan outcome: allOK=%v fail=%v len=%d", allOK, fail, len(mods))
		}
		if !okMods["Demo.A"] || okMods["Demo.B"] || okMods["Demo.C"] || okMods["Demo.D"] {
			t.Fatalf("unexpected okMods: %+v", okMods)
		}
		if _, hasA := gotRes["Demo.A"]; !hasA {
			t.Fatalf("expected Demo.A resolved")
		}
		if mods[0].Skipped {
			t.Fatalf("expected Demo.A not skipped, got %+v", mods[0])
		}
		for _, idx := range []int{1, 2, 3} {
			if mods[idx].Passed || !mods[idx].Skipped || len(mods[idx].Diagnostics) != 1 ||
				mods[idx].Diagnostics[0].Message != "skipped because an upstream dependency failed" {
				t.Fatalf("module %s: expected upstream-skip diagnostic, got %+v", mods[idx].Module, mods[idx])
			}
		}
	})

	t.Run("axiom_inspection_propagates_unstubbed_transitively", func(t *testing.T) {
		projRoot := t.TempDir()
		cacheDir := t.TempDir()
		donorLib := filepath.Join(t.TempDir(), "donor", "lib", "lean")
		tcDigest := workspace.Hash256(sha256.Sum256([]byte("test-tc")))
		layout := &workspace.ProjectLayout{
			ProjectRoot:        projRoot,
			PackageName:        "demo",
			Toolchain:          workspace.Toolchain{Digest: tcDigest},
			DonorLocalBuildDir: workspace.ReadOnlySearchDir(donorLib),
		}

		// A (donor has Unstubbed=false) -> B (donor Unstubbed=true) -> C (InspectsAxioms=true)
		// Because C inspects axioms, A and B must require unstubbed; A cannot link donor and falls back to CAS.
		srcA := []byte("def a := 1\n")
		srcB := []byte("import Demo.A\ndef b := a\n")
		srcC := []byte("import Demo.B\n#print axioms b\n")
		optsHash := workspace.Hash256(sha256.Sum256([]byte("opts")))

		pmA := workspace.PlannedModule{
			Module:      "Demo.A",
			AbsFile:     filepath.Join(projRoot, "Demo", "A.lean"),
			Source:      srcA,
			SourceHash:  workspace.Hash256(sha256.Sum256(srcA)),
			OptsHash:    optsHash,
			InitialPlan: workspace.PlanLinkDonor,
			HasAnalysis: true,
			PreResolved: &workspace.ResolvedModuleArtifact{
				Module:           "Demo.A",
				BaseOleanPath:    workspace.ModuleArtifactBase(donorLib, "Demo.A"),
				OleanParts:       []string{workspace.ModuleArtifactBase(donorLib, "Demo.A")},
				OleanExportHash:  "donor-a",
				AxiomDigest:      "ax-a",
				Unstubbed:        false,
				BackendCompiled:  true,
				DonorTraceLoaded: true,
			},
		}
		pmB := workspace.PlannedModule{
			Module:         "Demo.B",
			AbsFile:        filepath.Join(projRoot, "Demo", "B.lean"),
			Header:         workspace.ParsedHeader{Imports: []workspace.ImportSpec{{Module: "Demo.A", IsExported: true}}},
			Source:         srcB,
			SourceHash:     workspace.Hash256(sha256.Sum256(srcB)),
			OptsHash:       optsHash,
			LocalDeps:      []string{"Demo.A"},
			TransitiveDeps: []string{"Demo.A"},
			InitialPlan:    workspace.PlanLinkDonor,
			HasAnalysis:    true,
			PreResolved: &workspace.ResolvedModuleArtifact{
				Module:           "Demo.B",
				BaseOleanPath:    workspace.ModuleArtifactBase(donorLib, "Demo.B"),
				OleanParts:       []string{workspace.ModuleArtifactBase(donorLib, "Demo.B")},
				OleanExportHash:  "donor-b",
				AxiomDigest:      "ax-b",
				Unstubbed:        true,
				BackendCompiled:  true,
				DonorTraceLoaded: true,
			},
		}
		pmC := workspace.PlannedModule{
			Module:         "Demo.C",
			AbsFile:        filepath.Join(projRoot, "Demo", "C.lean"),
			Header:         workspace.ParsedHeader{Imports: []workspace.ImportSpec{{Module: "Demo.B", IsExported: true}}},
			Source:         srcC,
			SourceHash:     workspace.Hash256(sha256.Sum256(srcC)),
			OptsHash:       optsHash,
			LocalDeps:      []string{"Demo.B"},
			TransitiveDeps: []string{"Demo.A", "Demo.B"},
			InitialPlan:    workspace.PlanLinkDonor,
			IsTarget:       true,
			HasAnalysis:    true,
			InspectsAxioms: true,
			PreResolved: &workspace.ResolvedModuleArtifact{
				Module:           "Demo.C",
				BaseOleanPath:    workspace.ModuleArtifactBase(donorLib, "Demo.C"),
				OleanParts:       []string{workspace.ModuleArtifactBase(donorLib, "Demo.C")},
				OleanExportHash:  "donor-c",
				AxiomDigest:      "ax-c",
				Unstubbed:        true,
				BackendCompiled:  true,
				DonorTraceLoaded: true,
			},
		}

		// Populate unstubbed CAS entries for A, B, C.
		res := make(map[string]workspace.ResolvedModuleArtifact)
		for _, pm := range []*workspace.PlannedModule{&pmA, &pmB, &pmC} {
			spec := layout.SetupSpecForFile(pm.AbsFile)
			casKey := workspace.ComputeModuleCASKeyForModule(tcDigest, spec.PackageName, *pm, res)
			ovLib := workspace.ModuleCASOverlayLib(cacheDir, casKey)
			ol := workspace.ModuleArtifactBase(string(ovLib), pm.Module)
			if err := os.MkdirAll(filepath.Dir(ol), 0o755); err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(ol, []byte("cas"), 0o644); err != nil {
				t.Fatal(err)
			}
			upExpDigest, _ := workspace.ComputeUpstreamExportsDigest(*pm, res)
			upAxDigest, _ := workspace.ComputeUpstreamAxiomsDigest(pm.TransitiveDeps, res)
			exp := "cas-" + pm.Module
			meta := workspace.FastModuleMeta{
				SchemaVersion:         workspace.FastMetaSchemaVersion,
				Module:                pm.Module,
				DirectImports:         pm.Header.Imports,
				SourceHash:            pm.SourceHash.Hex(),
				SemanticOptsHash:      pm.OptsHash.Hex(),
				UpstreamExportsDigest: upExpDigest,
				UpstreamAxiomsDigest:  upAxDigest,
				OleanExportHash:       exp,
				AxiomDigest:           "ax-" + pm.Module,
				Unstubbed:             true,
				BackendCompiled:       true,
				OleanParts:            []string{ol},
			}
			if err := workspace.SaveFastModuleMeta(ovLib, meta); err != nil {
				t.Fatal(err)
			}
			res[pm.Module] = workspace.ResolvedModuleArtifact{
				Module:          pm.Module,
				BaseOleanPath:   ol,
				OleanParts:      []string{ol},
				OleanExportHash: exp,
				AxiomDigest:     "ax-" + pm.Module,
				Unstubbed:       true,
				BackendCompiled: true,
			}
		}

		plan := &workspace.CheckPlan{
			Layout: layout,
			Levels: [][]workspace.PlannedModule{{pmA}, {pmB}, {pmC}},
		}
		w := &waveExecContext{cacheDir: cacheDir, canonProj: projRoot}
		_, _, gotRes, allOK, _, fail := w.executePlan(context.Background(), plan)
		if !allOK || fail != nil {
			t.Fatalf("executePlan failed: allOK=%v fail=%v", allOK, fail)
		}
		for _, m := range []string{"Demo.A", "Demo.B", "Demo.C"} {
			if got := gotRes[m].OleanExportHash; got != "cas-"+m {
				t.Fatalf("%s: expected unstubbed CAS fallback %q, got %q", m, "cas-"+m, got)
			}
		}
	})
}

func donorMustElaborate(
	plan *workspace.CheckPlan,
	pm *workspace.PlannedModule,
	resolved map[string]workspace.ResolvedModuleArtifact,
	failOnWarning, denySorry, needUnstubbed bool,
) (bool, *workspace.ResolvedModuleArtifact) {
	art, ok := donorModuleEligible(plan, pm, failOnWarning, denySorry, needUnstubbed)
	if !ok {
		return true, nil
	}
	deps := pm.TransitiveDeps
	if len(deps) == 0 && len(pm.LocalDeps) > 0 {
		deps = pm.LocalDeps
	}
	if len(deps) == 0 {
		return false, art
	}
	var preByMod map[string]*workspace.ResolvedModuleArtifact
	if plan != nil && len(pm.TransitiveDeps) > 0 {
		preByMod = make(map[string]*workspace.ResolvedModuleArtifact, len(pm.TransitiveDeps))
		for _, lvl := range plan.Levels {
			for i := range lvl {
				dep := &lvl[i]
				if dep.InitialPlan == workspace.PlanLinkDonor && dep.PreResolved != nil {
					preByMod[dep.Module] = dep.PreResolved
				}
			}
		}
	}
	var donorBuildDir string
	if plan != nil && plan.Layout != nil && plan.Layout.DonorLocalBuildDir != "" {
		donorBuildDir = filepath.Clean(string(plan.Layout.DonorLocalBuildDir))
	}
	for _, d := range deps {
		r, hasRes := resolved[d]
		if !hasRes {
			return true, nil
		}
		valid, unstubbed := donorDepSelfValid(d, r, preByMod, donorBuildDir)
		if !valid || (needUnstubbed && !unstubbed) {
			return true, nil
		}
	}
	return false, art
}

func TestDisplayRootFilePathAndDiagnostics(t *testing.T) {
	base := t.TempDir()
	realProj := filepath.Join(base, "real_proj")
	if err := os.MkdirAll(filepath.Join(realProj, "Demo", "Sub"), 0o755); err != nil {
		t.Fatal(err)
	}
	symProj := filepath.Join(base, "sym_proj")
	if err := os.Symlink(realProj, symProj); err != nil {
		t.Fatal(err)
	}
	altSymProj := filepath.Join(base, "alt_sym_proj")
	if err := os.Symlink(realProj, altSymProj); err != nil {
		t.Fatal(err)
	}
	outside := filepath.Join(t.TempDir(), "Other.lean")

	layout := &workspace.ProjectLayout{ProjectRoot: symProj}
	dr := resolveDisplayRoot(layout, realProj)

	cases := []struct {
		in   string
		want string
	}{
		{"", ""},
		{"<stdin>", "<stdin>"},
		{filepath.Join(symProj, "Demo", "A.lean"), "Demo/A.lean"},
		{filepath.Join(realProj, "Demo", "Sub", "B.lean"), "Demo/Sub/B.lean"},
		{filepath.Join(altSymProj, "Demo", "A.lean"), "Demo/A.lean"},
		{filepath.Join(symProj, "Demo", "..", "Demo", "A.lean"), "Demo/A.lean"},
		{outside, filepath.Clean(outside)},
	}
	for _, tc := range cases {
		if got := dr.filePath(tc.in); got != tc.want {
			t.Fatalf("filePath(%q) = %q, want %q", tc.in, got, tc.want)
		}
	}

	modAbs := filepath.Join(symProj, "Demo", "A.lean")
	cachedDiags := []workspace.CachedModuleDiag{
		{RelFile: "Demo/A.lean", Line: 3, Col: 2, Severity: "warning", Message: "w1"},
		{RelFile: "<stdin>", Line: 1, Col: 0, Severity: "error", Message: "e1"},
	}
	gotRehyd := rehydrateDiagnosticsWithRoot(layout, dr, modAbs, cachedDiags)
	wantRehyd := []abstract.Diagnostic{
		{File: "Demo/A.lean", Line: 3, Col: 2, Severity: abstract.SeverityWarning, Message: "w1"},
		{File: "<stdin>", Line: 1, Col: 0, Severity: abstract.SeverityError, Message: "e1"},
	}
	if !reflect.DeepEqual(gotRehyd, wantRehyd) {
		t.Fatalf("rehydrate mismatch: got=%+v want=%+v", gotRehyd, wantRehyd)
	}

	rawDiags := []workerDiagJSON{
		{File: "", Line: 5, Col: 1, Severity: "warning", Message: "empty file"},
		{File: "Demo/Sub/B.lean", Line: 2, Col: 4, Severity: "info", Message: "rel file"},
		{File: filepath.Join(realProj, "Demo", "A.lean"), Line: 1, Col: 0, Severity: "error", Message: "abs file"},
		{File: "<stdin>", Line: 1, Col: 1, Severity: "warning", Message: "synthetic"},
	}
	gotNorm, gotWarns := normalizeWorkerDiagsWithRoot(dr, modAbs, rawDiags)
	wantNorm := []abstract.Diagnostic{
		{File: "<stdin>", Line: 1, Col: 1, Severity: abstract.SeverityWarning, Message: "synthetic"},
		{File: "Demo/A.lean", Line: 1, Col: 0, Severity: abstract.SeverityError, Message: "abs file"},
		{File: "Demo/A.lean", Line: 5, Col: 1, Severity: abstract.SeverityWarning, Message: "empty file"},
		{File: "Demo/Sub/B.lean", Line: 2, Col: 4, Severity: abstract.SeverityInfo, Message: "rel file"},
	}
	if gotWarns != 2 || !reflect.DeepEqual(gotNorm, wantNorm) {
		t.Fatalf("normalize mismatch: got=(%+v,%d) want=(%+v,2)", gotNorm, gotWarns, wantNorm)
	}
}

func TestMatchCASArtifactWithKeyMatchesMatchCASArtifact(t *testing.T) {
	cacheDir := t.TempDir()
	tcDigest := workspace.Hash256(sha256.Sum256([]byte("tc")))
	src := []byte("def k := 1\n")
	pm := workspace.PlannedModule{
		Module:      "Demo.K",
		Source:      src,
		SourceHash:  workspace.Hash256(sha256.Sum256(src)),
		OptsHash:    workspace.Hash256(sha256.Sum256([]byte("opts"))),
		HasAnalysis: true,
	}
	key := workspace.ComputeModuleCASKeyForModule(tcDigest, "demo", pm, nil)
	ovLib := workspace.ModuleCASOverlayLib(cacheDir, key)
	ol := workspace.ModuleArtifactBase(string(ovLib), pm.Module)
	if err := os.MkdirAll(filepath.Dir(ol), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(ol, []byte("olean"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := workspace.SaveFastModuleMeta(ovLib, workspace.FastModuleMeta{
		SchemaVersion:    workspace.FastMetaSchemaVersion,
		Module:           pm.Module,
		SourceHash:       pm.SourceHash.Hex(),
		SemanticOptsHash: pm.OptsHash.Hex(),
		OleanExportHash:  "exp-k",
		AxiomDigest:      "ax-k",
		Unstubbed:        true,
		BackendCompiled:  true,
		OleanParts:       []string{ol},
	}); err != nil {
		t.Fatal(err)
	}

	art1, _, ok1 := workspace.MatchCASArtifact(cacheDir, tcDigest, "demo", pm, nil, "")
	art2, ok2 := workspace.MatchCASArtifactWithKey(cacheDir, key, pm, nil)
	if !ok1 || !ok2 || !reflect.DeepEqual(art1, art2) {
		t.Fatalf("MatchCASArtifactWithKey mismatch: ok1=%v ok2=%v art1=%+v art2=%+v", ok1, ok2, art1, art2)
	}

	// Edge guards: short/empty key, empty cacheRoot, volatile module.
	if _, ok := workspace.MatchCASArtifactWithKey(cacheDir, "", pm, nil); ok {
		t.Fatalf("expected empty casKey to miss")
	}
	if _, ok := workspace.MatchCASArtifactWithKey(cacheDir, "a", pm, nil); ok {
		t.Fatalf("expected 1-char casKey to miss")
	}
	if _, ok := workspace.MatchCASArtifactWithKey("", key, pm, nil); ok {
		t.Fatalf("expected empty cacheRoot to miss")
	}
	volatilePM := pm
	volatilePM.IsVolatile = true
	if _, ok := workspace.MatchCASArtifactWithKey(cacheDir, key, volatilePM, nil); ok {
		t.Fatalf("expected volatile module to miss")
	}
}

func TestCheck_SymlinkedProjectRootAndVolatileStdinTarget(t *testing.T) {
	realProj, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "def a := 1\n",
	})
	symProj := filepath.Join(t.TempDir(), "sym_proj")
	if err := os.Symlink(realProj, symProj); err != nil {
		t.Fatal(err)
	}
	bin := makeFakeWorker(t, fakeWorkerSpec{})
	cfg := abstract.Config{
		ProjectDir: abstract.DirPath(symProj),
		CacheDir:   abstract.DirPath(cacheDir),
	}

	// Volatile stdin target through a symlinked project root must run worker
	// (no donor/CAS reuse), succeed, and format diagnostic/module file paths cleanly.
	res := Check(context.Background(), cfg, abstract.CheckRequest{
		StdinFile:       "Demo/A.lean",
		StdinContent:    []byte("def a := 2\n"),
		SkipReverseDeps: true,
	}, WithBaseEnv(baseEnv), withWorkerBinary(bin))
	if !res.Passed || res.Failure != nil || len(res.Modules) != 1 {
		t.Fatalf("volatile stdin check failed: %+v", res)
	}
	if res.Modules[0].ModuleCacheHit {
		t.Fatalf("expected volatile stdin target to miss cache, got cache hit")
	}
	if res.Modules[0].File != "Demo/A.lean" {
		t.Fatalf("expected relative display path Demo/A.lean, got %q", res.Modules[0].File)
	}
}
