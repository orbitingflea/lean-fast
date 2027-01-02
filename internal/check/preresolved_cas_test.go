package check

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/leanlex"
	"github.com/orbitingflea/lean-fast/internal/store"
	"github.com/orbitingflea/lean-fast/internal/tickets"
	"github.com/orbitingflea/lean-fast/internal/workspace"
)

func seedModuleCASBundle(
	t testing.TB,
	cacheDir string,
	layout *workspace.ProjectLayout,
	pkgName string,
	pm workspace.PlannedModule,
	resolved map[string]workspace.ResolvedModuleArtifact,
	expHash string,
	unstubbed bool,
	withIR bool,
) (casKey string, metaPath string, oleanParts []string, irParts []string) {
	t.Helper()
	casKey = workspace.ComputeModuleCASKeyForModule(layout.Toolchain.Digest, pkgName, pm, resolved)
	ovLib := workspace.ModuleCASOverlayLib(cacheDir, casKey)
	base := workspace.ModuleArtifactBase(string(ovLib), pm.Module)
	if err := os.MkdirAll(filepath.Dir(base), 0o755); err != nil {
		t.Fatal(err)
	}
	oleanParts = []string{base}
	if pm.Header.IsModule {
		oleanParts = append(oleanParts, base+".server", base+".private")
	}
	for _, p := range oleanParts {
		if err := os.WriteFile(p, []byte("cas-olean-"+pm.Module), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	if pm.Header.IsModule && (withIR || pm.NeedsRuntimeIR) {
		sigP := strings.TrimSuffix(base, ".olean") + ".ir.sig"
		irP := strings.TrimSuffix(base, ".olean") + ".ir"
		irParts = []string{sigP, irP}
		for _, p := range irParts {
			if err := os.WriteFile(p, []byte("cas-ir-"+pm.Module), 0o644); err != nil {
				t.Fatal(err)
			}
		}
	}
	upExpDigest, _ := workspace.ComputeUpstreamExportsDigest(pm, resolved)
	var upAxDigest string
	if pm.InspectsAxioms {
		upAxDigest, _ = workspace.ComputeUpstreamAxiomsDigest(pm.TransitiveDeps, resolved)
	}
	meta := workspace.FastModuleMeta{
		SchemaVersion:         workspace.FastMetaSchemaVersion,
		Module:                pm.Module,
		IsModule:              pm.Header.IsModule,
		HeaderPrelude:         pm.Header.Prelude,
		DirectImports:         pm.Header.Imports,
		HeaderRootStatus:      pm.HeaderRootStatus,
		HeaderRootHash:        pm.HeaderRootHash,
		WroteIR:               pm.NeedsRuntimeIR || len(irParts) > 0,
		SourceHash:            pm.SourceHash.Hex(),
		SemanticOptsHash:      pm.OptsHash.Hex(),
		UpstreamExportsDigest: upExpDigest,
		OleanExportHash:       expHash,
		PrivateExportHash:     expHash,
		ModuleAutomationHash:  "auto-" + expHash,
		AxiomDigest:           "ax-" + expHash,
		UpstreamAxiomsDigest:  upAxDigest,
		Unstubbed:             unstubbed,
		BackendCompiled:       true,
		HasStubbedTheorems:    !unstubbed,
		OleanParts:            oleanParts,
		IRParts:               irParts,
	}
	if err := workspace.SaveFastModuleMeta(ovLib, meta); err != nil {
		t.Fatal(err)
	}
	return casKey, workspace.ModuleMetaPath(ovLib, pm.Module), oleanParts, irParts
}

func TestPreResolvedCASReuseSkipsFastmetaReloadAndTouchesStore(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/Base.lean": "module\npublic def baseVal : Nat := 1\n",
		"Demo/Meta.lean": "import Demo.Base\ndef metaVal : Nat := baseVal\n",
	})
	clientEnv := buildClientEnv(baseEnv, nil)
	ctx := context.Background()

	coldPlan, err := workspace.PlanCheck(ctx, cacheDir, workspace.CheckPlanInput{
		WorktreeDir: projDir,
		All:         true,
		ClientEnv:   clientEnv,
	})
	if err != nil {
		t.Fatalf("cold PlanCheck: %v", err)
	}
	resolvedSeed := make(map[string]workspace.ResolvedModuleArtifact)
	metaPaths := make(map[string]string)
	casKeys := make(map[string]string)
	for _, lvl := range coldPlan.Levels {
		for _, pm := range lvl {
			exp := "exp-" + pm.Module
			key, mPath, oParts, iParts := seedModuleCASBundle(t, cacheDir, coldPlan.Layout, coldPlan.Layout.PackageName, pm, resolvedSeed, exp, true, pm.NeedsRuntimeIR)
			casKeys[pm.Module] = key
			metaPaths[pm.Module] = mPath
			resolvedSeed[pm.Module] = workspace.ResolvedModuleArtifact{
				Module:               pm.Module,
				IsModule:             pm.Header.IsModule,
				BaseOleanPath:        oParts[0],
				OleanParts:           oParts,
				IRParts:              iParts,
				OleanExportHash:      exp,
				PrivateExportHash:    exp,
				ModuleAutomationHash: "auto-" + exp,
				AxiomDigest:          "ax-" + exp,
				Unstubbed:            true,
				BackendCompiled:      true,
			}
		}
	}

	warmPlan, err := workspace.PlanCheck(ctx, cacheDir, workspace.CheckPlanInput{
		WorktreeDir: projDir,
		All:         true,
		ClientEnv:   clientEnv,
	})
	if err != nil {
		t.Fatalf("warm PlanCheck: %v", err)
	}
	for _, lvl := range warmPlan.Levels {
		for _, pm := range lvl {
			if pm.InitialPlan != workspace.PlanSkipOverlay || pm.PreResolved == nil || pm.PreResolvedCASKey != casKeys[pm.Module] {
				t.Fatalf("%s: expected PlanSkipOverlay with PreResolvedCASKey=%q, got plan=%s key=%q", pm.Module, casKeys[pm.Module], pm.InitialPlan, pm.PreResolvedCASKey)
			}
		}
	}

	for mod, mPath := range metaPaths {
		if err := os.Remove(mPath); err != nil {
			t.Fatalf("remove fastmeta for %s: %v", mod, err)
		}
	}

	now := time.Unix(1_700_000_000, 0).UTC()
	st, err := store.Open(cacheDir, store.WithNow(func() time.Time { return now }))
	if err != nil {
		t.Fatalf("store.Open: %v", err)
	}
	defer func() { _ = st.Close() }()

	callLog := filepath.Join(t.TempDir(), "calls")
	bin := makeFakeWorker(t, fakeWorkerSpec{CallCountPath: callLog})
	w := &waveExecContext{
		store:     st,
		cacheDir:  cacheDir,
		canonProj: projDir,
		baseEnv:   baseEnv,
		clientEnv: clientEnv,
		opts:      checkOptions{workerBin: bin},
	}

	mods, okMods, gotRes, allOK, wroteCache, fail := w.executePlan(ctx, warmPlan)
	if !allOK || fail != nil || len(mods) != 2 || len(okMods) != 2 {
		t.Fatalf("executePlan failed: allOK=%v fail=%v mods=%+v", allOK, fail, mods)
	}
	if !wroteCache {
		t.Fatalf("expected unregistered CAS bundle to be registered (wroteCache=true)")
	}
	if countLines(t, callLog) != 0 {
		t.Fatalf("expected zero worker spawns on pre-resolved CAS hit, got %d", countLines(t, callLog))
	}
	for _, m := range mods {
		if !m.Passed || !m.ModuleCacheHit {
			t.Fatalf("expected passed cache hit for %s, got %+v", m.Module, m)
		}
	}
	for mod, key := range casKeys {
		if gotRes[mod].OleanExportHash != "exp-"+mod {
			t.Fatalf("%s: got export hash %q, want %q", mod, gotRes[mod].OleanExportHash, "exp-"+mod)
		}
		touched, err := st.TouchModule(ctx, key)
		if err != nil || !touched {
			t.Fatalf("%s: expected bundle registered in store, touched=%v err=%v", mod, touched, err)
		}
	}

	now = now.Add(time.Hour)
	mods2, _, _, allOK2, wroteCache2, fail2 := w.executePlan(ctx, warmPlan)
	if !allOK2 || fail2 != nil || len(mods2) != 2 || wroteCache2 {
		t.Fatalf("second executePlan should touch existing rows without re-registering: allOK=%v fail=%v wroteCache=%v", allOK2, fail2, wroteCache2)
	}
}

func TestPreResolvedCASFallbackOnDeletedArtifactsBetweenPlanAndExecute(t *testing.T) {
	cases := []struct {
		name           string
		files          map[string]string
		deleteMod      string
		deletePart     string
		wantCacheHit   bool
		wantWorkerCall int
		wantIRParts    int
	}{
		{
			name:           "deleted_olean_non_module",
			files:          map[string]string{"Demo/A.lean": "def a : Nat := 1\n"},
			deleteMod:      "Demo.A",
			deletePart:     "olean",
			wantCacheHit:   false,
			wantWorkerCall: 1,
		},
		{
			name:           "deleted_olean_private_module",
			files:          map[string]string{"Demo/A.lean": "module\npublic def a : Nat := 1\n"},
			deleteMod:      "Demo.A",
			deletePart:     "private",
			wantCacheHit:   false,
			wantWorkerCall: 1,
		},
		{
			name: "deleted_required_ir_module",
			files: map[string]string{
				"Demo/A.lean": "module\npublic def a : Nat := 1\n",
				"Demo/B.lean": "import Demo.A\ndef b : Nat := a\n",
			},
			deleteMod:      "Demo.A",
			deletePart:     "ir",
			wantCacheHit:   false,
			wantWorkerCall: 1,
		},
		{
			name:           "deleted_optional_ir_reloads_without_dangling_ir",
			files:          map[string]string{"Demo/A.lean": "module\npublic def a : Nat := 1\n"},
			deleteMod:      "Demo.A",
			deletePart:     "ir",
			wantCacheHit:   true,
			wantWorkerCall: 0,
			wantIRParts:    0,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			projDir, cacheDir, baseEnv := makeFakeProject(t, tc.files)
			clientEnv := buildClientEnv(baseEnv, nil)
			ctx := context.Background()

			coldPlan, err := workspace.PlanCheck(ctx, cacheDir, workspace.CheckPlanInput{
				WorktreeDir: projDir,
				All:         true,
				ClientEnv:   clientEnv,
			})
			if err != nil {
				t.Fatalf("cold PlanCheck: %v", err)
			}
			resolvedSeed := make(map[string]workspace.ResolvedModuleArtifact)
			oleanByMod := make(map[string][]string)
			irByMod := make(map[string][]string)
			for _, lvl := range coldPlan.Levels {
				for _, pm := range lvl {
					exp := "exp-" + pm.Module
					_, _, oParts, iParts := seedModuleCASBundle(t, cacheDir, coldPlan.Layout, coldPlan.Layout.PackageName, pm, resolvedSeed, exp, true, pm.Header.IsModule)
					oleanByMod[pm.Module] = oParts
					irByMod[pm.Module] = iParts
					resolvedSeed[pm.Module] = workspace.ResolvedModuleArtifact{
						Module:               pm.Module,
						IsModule:             pm.Header.IsModule,
						BaseOleanPath:        oParts[0],
						OleanParts:           oParts,
						IRParts:              iParts,
						OleanExportHash:      exp,
						PrivateExportHash:    exp,
						ModuleAutomationHash: "auto-" + exp,
						AxiomDigest:          "ax-" + exp,
						Unstubbed:            true,
						BackendCompiled:      true,
					}
				}
			}

			warmPlan, err := workspace.PlanCheck(ctx, cacheDir, workspace.CheckPlanInput{
				WorktreeDir: projDir,
				All:         true,
				ClientEnv:   clientEnv,
			})
			if err != nil {
				t.Fatalf("warm PlanCheck: %v", err)
			}

			var victim string
			switch tc.deletePart {
			case "olean":
				victim = oleanByMod[tc.deleteMod][0]
			case "private":
				victim = oleanByMod[tc.deleteMod][2]
			case "ir":
				victim = irByMod[tc.deleteMod][1]
			}
			if err := os.Remove(victim); err != nil {
				t.Fatalf("remove %s: %v", victim, err)
			}

			callLog := filepath.Join(t.TempDir(), "calls")
			bin := makeFakeWorker(t, fakeWorkerSpec{
				CallCountPath: callLog,
				ExportHashByMod: map[string]string{
					tc.deleteMod: "exp-" + tc.deleteMod,
				},
			})
			session, _, acqFail := tickets.AcquireSession(ctx, cacheDir, 0)
			if acqFail != nil {
				t.Fatalf("AcquireSession: %+v", acqFail)
			}
			defer func() { _ = session.Release() }()
			st, err := store.Open(cacheDir)
			if err != nil {
				t.Fatalf("store.Open: %v", err)
			}
			defer func() { _ = st.Close() }()

			temps := runTempDirs{cacheDir: cacheDir}
			defer temps.cleanup()
			w := &waveExecContext{
				store:            st,
				gate:             &subprocessGate{qBudget: &queueBudget{}, session: session},
				cacheDir:         cacheDir,
				canonProj:        projDir,
				baseEnv:          baseEnv,
				clientEnv:        clientEnv,
				ensureScratchLib: temps.ensureScratchLib,
				addCleanupDir:    temps.addCleanupDir,
				opts:             checkOptions{workerBin: bin},
			}
			mods, _, gotRes, allOK, _, fail := w.executePlan(ctx, warmPlan)
			if !allOK || fail != nil {
				t.Fatalf("executePlan failed: allOK=%v fail=%v mods=%+v", allOK, fail, mods)
			}
			if gotCalls := countLines(t, callLog); gotCalls != tc.wantWorkerCall {
				t.Fatalf("worker calls = %d, want %d", gotCalls, tc.wantWorkerCall)
			}
			for _, m := range mods {
				if string(m.Module) != tc.deleteMod {
					continue
				}
				if m.ModuleCacheHit != tc.wantCacheHit {
					t.Fatalf("%s: ModuleCacheHit = %v, want %v", tc.deleteMod, m.ModuleCacheHit, tc.wantCacheHit)
				}
			}
			if tc.wantCacheHit && len(gotRes[tc.deleteMod].IRParts) != tc.wantIRParts {
				t.Fatalf("%s: IRParts = %v, want len %d", tc.deleteMod, gotRes[tc.deleteMod].IRParts, tc.wantIRParts)
			}
		})
	}
}

func TestPreResolvedCASFallbackOnKeyMismatchAndNeedUnstubbed(t *testing.T) {
	t.Run("package_name_key_mismatch_falls_back_to_recomputed_key", func(t *testing.T) {
		projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
			"Demo/A.lean": "def a : Nat := 1\n",
		})
		clientEnv := buildClientEnv(baseEnv, nil)
		ctx := context.Background()

		plan, err := workspace.PlanCheck(ctx, cacheDir, workspace.CheckPlanInput{
			WorktreeDir: projDir,
			All:         true,
			ClientEnv:   clientEnv,
		})
		if err != nil {
			t.Fatalf("PlanCheck: %v", err)
		}
		pm := &plan.Levels[0][0]
		planKey, _, planOlean, _ := seedModuleCASBundle(t, cacheDir, plan.Layout, "pkg-plan", *pm, nil, "exp-plan", true, false)
		execKey, _, _, _ := seedModuleCASBundle(t, cacheDir, plan.Layout, plan.Layout.PackageName, *pm, nil, "exp-exec", true, false)
		if planKey == execKey {
			t.Fatalf("expected distinct CAS keys for distinct package names")
		}
		pm.InitialPlan = workspace.PlanSkipOverlay
		pm.PreResolvedCASKey = planKey
		pm.PreResolved = &workspace.ResolvedModuleArtifact{
			Module:          pm.Module,
			BaseOleanPath:   planOlean[0],
			OleanParts:      planOlean,
			OleanExportHash: "exp-plan",
			AxiomDigest:     "ax-exp-plan",
			Unstubbed:       true,
			BackendCompiled: true,
		}

		w := &waveExecContext{
			cacheDir:  cacheDir,
			canonProj: projDir,
			baseEnv:   baseEnv,
			clientEnv: clientEnv,
		}
		mods, _, gotRes, allOK, _, fail := w.executePlan(ctx, plan)
		if !allOK || fail != nil || len(mods) != 1 || !mods[0].ModuleCacheHit {
			t.Fatalf("executePlan failed: allOK=%v fail=%v mods=%+v", allOK, fail, mods)
		}
		if got := gotRes["Demo.A"].OleanExportHash; got != "exp-exec" {
			t.Fatalf("expected fallback to recomputed CAS key (exp-exec), got %q", got)
		}
	})

	t.Run("need_unstubbed_rejects_stubbed_preresolved_hit", func(t *testing.T) {
		projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
			"Demo/A.lean": "def a : Nat := 1\n",
		})
		clientEnv := buildClientEnv(baseEnv, nil)
		ctx := context.Background()

		coldPlan, err := workspace.PlanCheck(ctx, cacheDir, workspace.CheckPlanInput{
			WorktreeDir: projDir,
			All:         true,
			ClientEnv:   clientEnv,
		})
		if err != nil {
			t.Fatalf("cold PlanCheck: %v", err)
		}
		pm := coldPlan.Levels[0][0]
		seedModuleCASBundle(t, cacheDir, coldPlan.Layout, coldPlan.Layout.PackageName, pm, nil, "exp-stubbed", false, false)

		warmPlan, err := workspace.PlanCheck(ctx, cacheDir, workspace.CheckPlanInput{
			WorktreeDir: projDir,
			All:         true,
			ClientEnv:   clientEnv,
		})
		if err != nil {
			t.Fatalf("warm PlanCheck: %v", err)
		}
		if warmPlan.Levels[0][0].InitialPlan != workspace.PlanSkipOverlay || warmPlan.Levels[0][0].PreResolved == nil {
			t.Fatalf("expected PlanSkipOverlay for stubbed CAS entry, got %+v", warmPlan.Levels[0][0])
		}

		callLog := filepath.Join(t.TempDir(), "calls")
		bin := makeFakeWorker(t, fakeWorkerSpec{CallCountPath: callLog, ExportHash: "exp-unstubbed"})
		session, _, acqFail := tickets.AcquireSession(ctx, cacheDir, 0)
		if acqFail != nil {
			t.Fatalf("AcquireSession: %+v", acqFail)
		}
		defer func() { _ = session.Release() }()
		st, err := store.Open(cacheDir)
		if err != nil {
			t.Fatalf("store.Open: %v", err)
		}
		defer func() { _ = st.Close() }()

		temps := runTempDirs{cacheDir: cacheDir}
		defer temps.cleanup()
		w := &waveExecContext{
			store:            st,
			gate:             &subprocessGate{qBudget: &queueBudget{}, session: session},
			cacheDir:         cacheDir,
			canonProj:        projDir,
			baseEnv:          baseEnv,
			clientEnv:        clientEnv,
			req:              abstract.CheckRequest{ExportOleanDir: abstract.DirPath(t.TempDir())},
			ensureScratchLib: temps.ensureScratchLib,
			addCleanupDir:    temps.addCleanupDir,
			opts:             checkOptions{workerBin: bin},
		}
		mods, _, gotRes, allOK, _, fail := w.executePlan(ctx, warmPlan)
		if !allOK || fail != nil || len(mods) != 1 {
			t.Fatalf("executePlan failed: allOK=%v fail=%v mods=%+v", allOK, fail, mods)
		}
		if mods[0].ModuleCacheHit || countLines(t, callLog) != 1 {
			t.Fatalf("expected unstubbed worker fallback, hit=%v calls=%d", mods[0].ModuleCacheHit, countLines(t, callLog))
		}
		if !gotRes["Demo.A"].Unstubbed || gotRes["Demo.A"].HasStubbedTheorems {
			t.Fatalf("expected unstubbed resolved artifact, got %+v", gotRes["Demo.A"])
		}
	})

	t.Run("donor_hit_unchanged_and_does_not_touch_store", func(t *testing.T) {
		projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
			"Demo/A.lean": "def a : Nat := 1\n",
		})
		clientEnv := buildClientEnv(baseEnv, nil)
		ctx := context.Background()

		donorLib := filepath.Join(t.TempDir(), "donor", "lib", "lean")
		donorBase := workspace.ModuleArtifactBase(donorLib, "Demo.A")
		if err := os.MkdirAll(filepath.Dir(donorBase), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(donorBase, []byte("donor-olean"), 0o644); err != nil {
			t.Fatal(err)
		}

		plan, err := workspace.PlanCheck(ctx, cacheDir, workspace.CheckPlanInput{
			WorktreeDir: projDir,
			All:         true,
			ClientEnv:   clientEnv,
		})
		if err != nil {
			t.Fatalf("PlanCheck: %v", err)
		}
		plan.Layout.DonorLocalBuildDir = workspace.ReadOnlySearchDir(donorLib)
		pm := &plan.Levels[0][0]
		pm.InitialPlan = workspace.PlanLinkDonor
		pm.PreResolvedCASKey = ""
		pm.PreResolved = &workspace.ResolvedModuleArtifact{
			Module:           "Demo.A",
			BaseOleanPath:    donorBase,
			OleanParts:       []string{donorBase},
			OleanExportHash:  "exp-donor",
			AxiomDigest:      "ax-donor",
			Unstubbed:        true,
			BackendCompiled:  true,
			DonorTraceLoaded: true,
		}

		st, err := store.Open(cacheDir)
		if err != nil {
			t.Fatalf("store.Open: %v", err)
		}
		defer func() { _ = st.Close() }()

		w := &waveExecContext{
			store:     st,
			cacheDir:  cacheDir,
			canonProj: projDir,
			baseEnv:   baseEnv,
			clientEnv: clientEnv,
		}
		mods, _, gotRes, allOK, wroteCache, fail := w.executePlan(ctx, plan)
		if !allOK || fail != nil || len(mods) != 1 || !mods[0].ModuleCacheHit || wroteCache {
			t.Fatalf("expected donor hit without store writes: allOK=%v fail=%v wroteCache=%v mods=%+v", allOK, fail, wroteCache, mods)
		}
		if got := gotRes["Demo.A"].OleanExportHash; got != "exp-donor" {
			t.Fatalf("expected donor export hash, got %q", got)
		}
	})
}

func BenchmarkCheckWarmAll1000Modules(b *testing.B) {
	runShape := func(b *testing.B, layers, perLayer int) {
		total := layers * perLayer
		files := make(map[string]string, total)
		for lv := 0; lv < layers; lv++ {
			for i := 0; i < perLayer; i++ {
				var sb strings.Builder
				if lv > 0 {
					fmt.Fprintf(&sb, "import Demo.L%02d.M%03d\n", lv-1, i)
					fmt.Fprintf(&sb, "import Demo.L%02d.M%03d\n", lv-1, (i+1)%perLayer)
				}
				fmt.Fprintf(&sb, "def v_%d_%d : Nat := %d\n", lv, i, lv*perLayer+i)
				files[fmt.Sprintf("Demo/L%02d/M%03d.lean", lv, i)] = sb.String()
			}
		}
		projDir, cacheDir, baseEnv := makeFakeProject(b, files)
		clientEnv := buildClientEnv(baseEnv, nil)
		ctx := context.Background()
		coldPlan, err := workspace.PlanCheck(ctx, cacheDir, workspace.CheckPlanInput{
			WorktreeDir: projDir,
			All:         true,
			ClientEnv:   clientEnv,
		})
		if err != nil {
			b.Fatalf("cold PlanCheck: %v", err)
		}
		resolvedSeed := make(map[string]workspace.ResolvedModuleArtifact, total)
		for _, lvl := range coldPlan.Levels {
			for _, pm := range lvl {
				sum := sha256.Sum256([]byte(pm.Module + ":" + string(pm.Source)))
				exp := hex.EncodeToString(sum[:])
				_, _, oParts, iParts := seedModuleCASBundle(b, cacheDir, coldPlan.Layout, coldPlan.Layout.PackageName, pm, resolvedSeed, exp, true, pm.NeedsRuntimeIR)
				resolvedSeed[pm.Module] = workspace.ResolvedModuleArtifact{
					Module:               pm.Module,
					IsModule:             pm.Header.IsModule,
					BaseOleanPath:        oParts[0],
					OleanParts:           oParts,
					IRParts:              iParts,
					OleanExportHash:      exp,
					PrivateExportHash:    exp,
					ModuleAutomationHash: "auto-" + exp,
					AxiomDigest:          "ax-" + exp,
					Unstubbed:            true,
					BackendCompiled:      true,
				}
			}
		}

		callLog := filepath.Join(b.TempDir(), "calls")
		bin := makeFakeWorker(b, fakeWorkerSpec{CallCountPath: callLog})
		cfg := abstract.Config{
			ProjectDir: abstract.DirPath(projDir),
			CacheDir:   abstract.DirPath(cacheDir),
		}
		req := abstract.CheckRequest{CheckAll: true}
		warmRes := Check(ctx, cfg, req, WithBaseEnv(baseEnv), withWorkerBinary(bin))
		if !warmRes.Passed || warmRes.Failure != nil || len(warmRes.Modules) != total {
			b.Fatalf("warmup Check failed: passed=%v mods=%d failure=%+v", warmRes.Passed, len(warmRes.Modules), warmRes.Failure)
		}
		for _, m := range warmRes.Modules {
			if !m.ModuleCacheHit {
				b.Fatalf("expected warmup cache hit for %s", m.Module)
			}
		}

		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			res := Check(ctx, cfg, req, WithBaseEnv(baseEnv), withWorkerBinary(bin))
			if !res.Passed || res.Failure != nil || len(res.Modules) != total {
				b.Fatalf("warm Check failed: passed=%v mods=%d failure=%+v", res.Passed, len(res.Modules), res.Failure)
			}
			for _, m := range res.Modules {
				if !m.ModuleCacheHit {
					b.Fatalf("expected cache hit for %s", m.Module)
				}
			}
		}
		b.StopTimer()
		if _, err := os.Stat(callLog); !os.IsNotExist(err) {
			b.Fatalf("expected zero worker spawns during warm benchmark, stat err=%v", err)
		}
	}

	b.Run("Layered10x100", func(b *testing.B) {
		runShape(b, 10, 100)
	})
	b.Run("Deep25x40", func(b *testing.B) {
		runShape(b, 25, 40)
	})
}

func TestPreResolvedTrackerInvalidatesDependentsOnUpstreamHashChange(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "def a : Nat := 1\n",
		"Demo/B.lean": "import Demo.A\ndef b : Nat := a + 1\n",
		"Demo/C.lean": "import Demo.B\ndef c : Nat := b + 1\n",
		"Demo/D.lean": "def d : Nat := 9\n",
	})
	clientEnv := buildClientEnv(baseEnv, nil)
	ctx := context.Background()

	coldPlan, err := workspace.PlanCheck(ctx, cacheDir, workspace.CheckPlanInput{
		WorktreeDir: projDir,
		All:         true,
		ClientEnv:   clientEnv,
	})
	if err != nil {
		t.Fatalf("cold PlanCheck: %v", err)
	}
	resolvedSeed := make(map[string]workspace.ResolvedModuleArtifact)
	oleanByMod := make(map[string][]string)
	metaByMod := make(map[string]string)
	for _, lvl := range coldPlan.Levels {
		for _, pm := range lvl {
			exp := "exp-v1-" + pm.Module
			_, mPath, oParts, iParts := seedModuleCASBundle(t, cacheDir, coldPlan.Layout, coldPlan.Layout.PackageName, pm, resolvedSeed, exp, true, pm.NeedsRuntimeIR)
			oleanByMod[pm.Module] = oParts
			metaByMod[pm.Module] = mPath
			resolvedSeed[pm.Module] = workspace.ResolvedModuleArtifact{
				Module:               pm.Module,
				IsModule:             pm.Header.IsModule,
				BaseOleanPath:        oParts[0],
				OleanParts:           oParts,
				IRParts:              iParts,
				OleanExportHash:      exp,
				PrivateExportHash:    exp,
				ModuleAutomationHash: "auto-" + exp,
				AxiomDigest:          "ax-" + exp,
				Unstubbed:            true,
				BackendCompiled:      true,
			}
		}
	}

	warmPlan, err := workspace.PlanCheck(ctx, cacheDir, workspace.CheckPlanInput{
		WorktreeDir: projDir,
		All:         true,
		ClientEnv:   clientEnv,
	})
	if err != nil {
		t.Fatalf("warm PlanCheck: %v", err)
	}

	if err := os.Remove(oleanByMod["Demo.A"][0]); err != nil {
		t.Fatal(err)
	}
	if err := os.Remove(metaByMod["Demo.D"]); err != nil {
		t.Fatal(err)
	}

	callLog := filepath.Join(t.TempDir(), "calls")
	bin := makeFakeWorker(t, fakeWorkerSpec{
		CallCountPath: callLog,
		ExportHashByMod: map[string]string{
			"Demo.A": "exp-v2-Demo.A",
			"Demo.B": "exp-v2-Demo.B",
			"Demo.C": "exp-v2-Demo.C",
		},
	})
	session, _, acqFail := tickets.AcquireSession(ctx, cacheDir, 0)
	if acqFail != nil {
		t.Fatalf("AcquireSession: %+v", acqFail)
	}
	defer func() { _ = session.Release() }()
	st, err := store.Open(cacheDir)
	if err != nil {
		t.Fatalf("store.Open: %v", err)
	}
	defer func() { _ = st.Close() }()

	temps := runTempDirs{cacheDir: cacheDir}
	defer temps.cleanup()
	w := &waveExecContext{
		store:            st,
		gate:             &subprocessGate{qBudget: &queueBudget{}, session: session},
		cacheDir:         cacheDir,
		canonProj:        projDir,
		baseEnv:          baseEnv,
		clientEnv:        clientEnv,
		ensureScratchLib: temps.ensureScratchLib,
		addCleanupDir:    temps.addCleanupDir,
		opts:             checkOptions{workerBin: bin},
	}

	mods, _, gotRes, allOK, _, fail := w.executePlan(ctx, warmPlan)
	if !allOK || fail != nil || len(mods) != 4 {
		t.Fatalf("executePlan failed: allOK=%v fail=%v mods=%+v", allOK, fail, mods)
	}
	if gotCalls := countLines(t, callLog); gotCalls != 3 {
		t.Fatalf("worker calls = %d, want 3 (Demo.A, Demo.B, Demo.C)", gotCalls)
	}
	byMod := make(map[string]abstract.ModuleResult, len(mods))
	for _, m := range mods {
		byMod[string(m.Module)] = m
	}
	for _, mod := range []string{"Demo.A", "Demo.B", "Demo.C"} {
		if byMod[mod].ModuleCacheHit {
			t.Fatalf("%s unexpectedly hit stale PreResolved cache after upstream hash change", mod)
		}
		if got := gotRes[mod].OleanExportHash; got != "exp-v2-"+mod {
			t.Fatalf("%s export hash = %q, want exp-v2-%s", mod, got, mod)
		}
	}
	if !byMod["Demo.D"].ModuleCacheHit {
		t.Fatalf("independent Demo.D should still reuse trusted PreResolved CAS entry")
	}
	if got := gotRes["Demo.D"].OleanExportHash; got != "exp-v1-Demo.D" {
		t.Fatalf("Demo.D export hash = %q, want exp-v1-Demo.D", got)
	}
}

func TestPreResolvedCASBatchTouchesStaleModulesAcrossChunks(t *testing.T) {
	const count = 600
	files := make(map[string]string, count)
	for i := 0; i < count; i++ {
		files[fmt.Sprintf("Demo/M%04d.lean", i)] = fmt.Sprintf("def m%d : Nat := %d\n", i, i)
	}
	projDir, cacheDir, baseEnv := makeFakeProject(t, files)
	clientEnv := buildClientEnv(baseEnv, nil)
	ctx := context.Background()

	coldPlan, err := workspace.PlanCheck(ctx, cacheDir, workspace.CheckPlanInput{
		WorktreeDir: projDir,
		All:         true,
		ClientEnv:   clientEnv,
	})
	if err != nil {
		t.Fatalf("cold PlanCheck: %v", err)
	}
	casKeys := make(map[string]string, count)
	for _, lvl := range coldPlan.Levels {
		for _, pm := range lvl {
			exp := "exp-" + pm.Module
			key, _, _, _ := seedModuleCASBundle(t, cacheDir, coldPlan.Layout, coldPlan.Layout.PackageName, pm, nil, exp, true, false)
			casKeys[pm.Module] = key
		}
	}
	warmPlan, err := workspace.PlanCheck(ctx, cacheDir, workspace.CheckPlanInput{
		WorktreeDir: projDir,
		All:         true,
		ClientEnv:   clientEnv,
	})
	if err != nil {
		t.Fatalf("warm PlanCheck: %v", err)
	}

	now := time.Unix(1_750_000_000, 0).UTC()
	st, err := store.Open(cacheDir, store.WithNow(func() time.Time { return now }), store.WithTouchInterval(10*time.Second))
	if err != nil {
		t.Fatalf("store.Open: %v", err)
	}
	defer func() { _ = st.Close() }()

	w := &waveExecContext{
		store:     st,
		cacheDir:  cacheDir,
		canonProj: projDir,
		baseEnv:   baseEnv,
		clientEnv: clientEnv,
	}
	mods1, _, _, allOK1, wrote1, fail1 := w.executePlan(ctx, warmPlan)
	if !allOK1 || fail1 != nil || len(mods1) != count || !wrote1 {
		t.Fatalf("first executePlan: allOK=%v fail=%v mods=%d wrote=%v", allOK1, fail1, len(mods1), wrote1)
	}

	t2 := now.Add(2 * time.Hour)
	now = t2
	mods2, _, _, allOK2, wrote2, fail2 := w.executePlan(ctx, warmPlan)
	if !allOK2 || fail2 != nil || len(mods2) != count || wrote2 {
		t.Fatalf("second executePlan: allOK=%v fail=%v mods=%d wrote=%v", allOK2, fail2, len(mods2), wrote2)
	}
	for mod, key := range casKeys {
		ent, ok, err := st.GetModule(ctx, key)
		if err != nil || !ok {
			t.Fatalf("%s GetModule(%s) = (%v, %v)", mod, key, ok, err)
		}
		if ent.LastUsedUnix != t2.Unix() {
			t.Fatalf("%s LastUsedUnix = %d, want %d", mod, ent.LastUsedUnix, t2.Unix())
		}
	}
}

func TestPreResolvedCASKeyTrustedRejectsPostPlanMutations(t *testing.T) {
	const (
		longModA = "Demo.LongNamespaceSegmentForAllocationCheck.AlphaModule"
		longModB = "Demo.LongNamespaceSegmentForAllocationCheck.BetaModule"
	)
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/LongNamespaceSegmentForAllocationCheck/AlphaModule.lean": "def a : Nat := 1\n",
		"Demo/LongNamespaceSegmentForAllocationCheck/BetaModule.lean":  "import " + longModA + "\ndef b : Nat := a\n",
	})
	clientEnv := buildClientEnv(baseEnv, nil)
	ctx := context.Background()

	coldPlan, err := workspace.PlanCheck(ctx, cacheDir, workspace.CheckPlanInput{
		WorktreeDir: projDir,
		All:         true,
		ClientEnv:   clientEnv,
	})
	if err != nil {
		t.Fatalf("cold PlanCheck: %v", err)
	}
	resolved := map[string]workspace.ResolvedModuleArtifact{}
	for _, lvl := range coldPlan.Levels {
		for _, pm := range lvl {
			seedModuleCASBundle(t, cacheDir, coldPlan.Layout, coldPlan.Layout.PackageName, pm, resolved, "exp-"+pm.Module, true, false)
			art, _, ok := workspace.MatchCASArtifact(cacheDir, coldPlan.Layout.Toolchain.Digest, coldPlan.Layout.PackageName, pm, resolved, "")
			if !ok {
				t.Fatalf("MatchCASArtifact failed after seeding %s", pm.Module)
			}
			resolved[pm.Module] = art
		}
	}

	warmPlan, err := workspace.PlanCheck(ctx, cacheDir, workspace.CheckPlanInput{
		WorktreeDir: projDir,
		All:         true,
		ClientEnv:   clientEnv,
	})
	if err != nil {
		t.Fatalf("warm PlanCheck: %v", err)
	}
	var basePM workspace.PlannedModule
	for _, lvl := range warmPlan.Levels {
		for _, pm := range lvl {
			if pm.Module == longModB {
				basePM = pm
			}
		}
	}
	if basePM.Module != longModB {
		t.Fatalf("missing %s in warm plan", longModB)
	}
	tcDig := warmPlan.Layout.Toolchain.Digest
	pkg := warmPlan.Layout.PackageName
	if !basePM.PreResolvedCASKeyTrusted(cacheDir, pkg, tcDig) {
		t.Fatalf("expected unmodified warm PlannedModule to be trusted")
	}

	cases := []struct {
		name  string
		check func() bool
	}{
		{"wrong_cache_dir", func() bool {
			pm := basePM
			return pm.PreResolvedCASKeyTrusted(t.TempDir(), pkg, tcDig)
		}},
		{"wrong_pkg", func() bool {
			pm := basePM
			return pm.PreResolvedCASKeyTrusted(cacheDir, "other-pkg", tcDig)
		}},
		{"wrong_toolchain", func() bool {
			pm := basePM
			bad := tcDig
			bad[0] ^= 0xff
			return pm.PreResolvedCASKeyTrusted(cacheDir, pkg, bad)
		}},
		{"mutated_cas_key", func() bool {
			pm := basePM
			pm.PreResolvedCASKey = strings.Repeat("a", 64)
			return pm.PreResolvedCASKeyTrusted(cacheDir, pkg, tcDig)
		}},
		{"mutated_source_hash", func() bool {
			pm := basePM
			pm.SourceHash[0] ^= 0xff
			return pm.PreResolvedCASKeyTrusted(cacheDir, pkg, tcDig)
		}},
		{"mutated_opts_hash", func() bool {
			pm := basePM
			pm.OptsHash[0] ^= 0xff
			return pm.PreResolvedCASKeyTrusted(cacheDir, pkg, tcDig)
		}},
		{"mutated_needs_ir", func() bool {
			pm := basePM
			pm.NeedsRuntimeIR = !pm.NeedsRuntimeIR
			return pm.PreResolvedCASKeyTrusted(cacheDir, pkg, tcDig)
		}},
		{"mutated_require_unstubbed", func() bool {
			pm := basePM
			pm.RequireUnstubbed = !pm.RequireUnstubbed
			return pm.PreResolvedCASKeyTrusted(cacheDir, pkg, tcDig)
		}},
		{"mutated_header_imports_append", func() bool {
			pm := basePM
			pm.Header.Imports = append(append([]leanlex.ImportSpec(nil), pm.Header.Imports...), leanlex.ImportSpec{Module: "Demo.Extra"})
			return pm.PreResolvedCASKeyTrusted(cacheDir, pkg, tcDig)
		}},
		{"mutated_header_import_flags", func() bool {
			pm := basePM
			imps := append([]leanlex.ImportSpec(nil), pm.Header.Imports...)
			imps[0].IsMeta = !imps[0].IsMeta
			pm.Header.Imports = imps
			return pm.PreResolvedCASKeyTrusted(cacheDir, pkg, tcDig)
		}},
		{"mutated_transitive_deps", func() bool {
			pm := basePM
			pm.TransitiveDeps = append(append([]string(nil), pm.TransitiveDeps...), "Demo.Extra")
			return pm.PreResolvedCASKeyTrusted(cacheDir, pkg, tcDig)
		}},
		{"mutated_private_export_dep_toggle", func() bool {
			pm := basePM
			priv := make(map[string]bool, len(pm.PrivateExportDeps))
			for k, v := range pm.PrivateExportDeps {
				priv[k] = v
			}
			priv[longModA] = !priv[longModA]
			pm.PrivateExportDeps = priv
			return pm.PreResolvedCASKeyTrusted(cacheDir, pkg, tcDig)
		}},
		{"mutated_private_export_deps_outside_key", func() bool {
			pm := basePM
			priv := make(map[string]bool, len(pm.PrivateExportDeps)+1)
			for k, v := range pm.PrivateExportDeps {
				priv[k] = v
			}
			priv["Demo.Extra"] = true
			pm.PrivateExportDeps = priv
			return pm.PreResolvedCASKeyTrusted(cacheDir, pkg, tcDig)
		}},
		{"mutated_pre_resolved_export_in_place", func() bool {
			pm := basePM
			orig := pm.PreResolved.OleanExportHash
			pm.PreResolved.OleanExportHash = "tampered-export-hash"
			defer func() { pm.PreResolved.OleanExportHash = orig }()
			return pm.PreResolvedCASKeyTrusted(cacheDir, pkg, tcDig)
		}},
		{"mutated_pre_resolved_private_in_place", func() bool {
			pm := basePM
			orig := pm.PreResolved.PrivateExportHash
			pm.PreResolved.PrivateExportHash = "tampered-private-hash"
			defer func() { pm.PreResolved.PrivateExportHash = orig }()
			return pm.PreResolvedCASKeyTrusted(cacheDir, pkg, tcDig)
		}},
		{"mutated_pre_resolved_axiom_in_place", func() bool {
			pm := basePM
			orig := pm.PreResolved.AxiomDigest
			pm.PreResolved.AxiomDigest = "tampered-axiom-hash"
			defer func() { pm.PreResolved.AxiomDigest = orig }()
			return pm.PreResolvedCASKeyTrusted(cacheDir, pkg, tcDig)
		}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if tc.check() {
				t.Fatalf("%s: expected PreResolvedCASKeyTrusted == false", tc.name)
			}
		})
	}

	t.Run("trusted_check_zero_allocs_long_names", func(t *testing.T) {
		allocs := testing.AllocsPerRun(50, func() {
			if !basePM.PreResolvedCASKeyTrusted(cacheDir, pkg, tcDig) {
				t.Fatal("expected trusted")
			}
		})
		if allocs != 0 {
			t.Fatalf("PreResolvedCASKeyTrusted allocated %.1f times for >32-byte module names, want 0", allocs)
		}
	})

	t.Run("tracker_rejects_post_plan_preresolved_mutation_before_execute", func(t *testing.T) {
		var pmA, pmB *workspace.PlannedModule
		for li := range warmPlan.Levels {
			for mi := range warmPlan.Levels[li] {
				switch warmPlan.Levels[li][mi].Module {
				case longModA:
					pmA = &warmPlan.Levels[li][mi]
				case longModB:
					pmB = &warmPlan.Levels[li][mi]
				}
			}
		}
		if pmA == nil || pmB == nil || pmA.PreResolved == nil {
			t.Fatalf("expected warm plan modules %s and %s with PreResolved", longModA, longModB)
		}
		origExport := pmA.PreResolved.OleanExportHash
		pmA.PreResolved.OleanExportHash = "tampered-between-plan-and-execute"
		defer func() { pmA.PreResolved.OleanExportHash = origExport }()

		tr := newPreResolvedTracker(warmPlan, 2)
		tr.record(pmA, *pmA.PreResolved)
		if tr.depsUnchanged(pmB, map[string]workspace.ResolvedModuleArtifact{longModA: *pmA.PreResolved}) {
			t.Fatalf("expected tracker to compare against immutable plan-time hashes, not mutated PreResolved")
		}
	})

	t.Run("tracker_snapshots_preresolved_hashes_by_value", func(t *testing.T) {
		artA := &workspace.ResolvedModuleArtifact{
			OleanExportHash:   "exp-a-1",
			PrivateExportHash: "priv-a-1",
			AxiomDigest:       "ax-a-1",
		}
		pmA := workspace.PlannedModule{
			Module:      "Demo.A",
			InitialPlan: workspace.PlanSkipOverlay,
			PreResolved: artA,
		}
		pmB := workspace.PlannedModule{
			Module:         "Demo.B",
			InitialPlan:    workspace.PlanSkipOverlay,
			LocalDeps:      []string{"Demo.A"},
			TransitiveDeps: []string{"Demo.A"},
		}
		plan := &workspace.CheckPlan{Levels: [][]workspace.PlannedModule{{pmA}, {pmB}}}
		tr := newPreResolvedTracker(plan, 2)
		artA.OleanExportHash = "exp-a-mutated"
		tr.record(&pmA, *artA)
		if tr.depsUnchanged(&pmB, map[string]workspace.ResolvedModuleArtifact{"Demo.A": *artA}) {
			t.Fatalf("expected tracker to reject mutated PreResolved artifact hashes")
		}
	})
}

func BenchmarkCheckWarmAll1000ModulesStaleTouch(b *testing.B) {
	const layers, perLayer = 10, 100
	const total = layers * perLayer
	files := make(map[string]string, total)
	for lv := 0; lv < layers; lv++ {
		for i := 0; i < perLayer; i++ {
			var sb strings.Builder
			if lv > 0 {
				fmt.Fprintf(&sb, "import Demo.L%02d.M%03d\n", lv-1, i)
				fmt.Fprintf(&sb, "import Demo.L%02d.M%03d\n", lv-1, (i+1)%perLayer)
			}
			fmt.Fprintf(&sb, "def v_%d_%d : Nat := %d\n", lv, i, lv*perLayer+i)
			files[fmt.Sprintf("Demo/L%02d/M%03d.lean", lv, i)] = sb.String()
		}
	}
	projDir, cacheDir, baseEnv := makeFakeProject(b, files)
	clientEnv := buildClientEnv(baseEnv, nil)
	ctx := context.Background()
	coldPlan, err := workspace.PlanCheck(ctx, cacheDir, workspace.CheckPlanInput{
		WorktreeDir: projDir,
		All:         true,
		ClientEnv:   clientEnv,
	})
	if err != nil {
		b.Fatalf("cold PlanCheck: %v", err)
	}
	resolvedSeed := make(map[string]workspace.ResolvedModuleArtifact, total)
	for _, lvl := range coldPlan.Levels {
		for _, pm := range lvl {
			sum := sha256.Sum256([]byte(pm.Module + ":" + string(pm.Source)))
			exp := hex.EncodeToString(sum[:])
			_, _, oParts, iParts := seedModuleCASBundle(b, cacheDir, coldPlan.Layout, coldPlan.Layout.PackageName, pm, resolvedSeed, exp, true, pm.NeedsRuntimeIR)
			resolvedSeed[pm.Module] = workspace.ResolvedModuleArtifact{
				Module:               pm.Module,
				IsModule:             pm.Header.IsModule,
				BaseOleanPath:        oParts[0],
				OleanParts:           oParts,
				IRParts:              iParts,
				OleanExportHash:      exp,
				PrivateExportHash:    exp,
				ModuleAutomationHash: "auto-" + exp,
				AxiomDigest:          "ax-" + exp,
				Unstubbed:            true,
				BackendCompiled:      true,
			}
		}
	}

	now := time.Unix(1_760_000_000, 0).UTC()
	nowFn := func() time.Time { return now }
	bin := makeFakeWorker(b, fakeWorkerSpec{})
	cfg := abstract.Config{
		ProjectDir: abstract.DirPath(projDir),
		CacheDir:   abstract.DirPath(cacheDir),
	}
	req := abstract.CheckRequest{CheckAll: true}
	if warmRes := Check(ctx, cfg, req, WithBaseEnv(baseEnv), WithNow(nowFn), withWorkerBinary(bin)); !warmRes.Passed || warmRes.Failure != nil || len(warmRes.Modules) != total {
		b.Fatalf("warmup Check failed: passed=%v mods=%d failure=%+v", warmRes.Passed, len(warmRes.Modules), warmRes.Failure)
	}

	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		now = now.Add(2 * time.Hour)
		res := Check(ctx, cfg, req, WithBaseEnv(baseEnv), WithNow(nowFn), withWorkerBinary(bin))
		if !res.Passed || res.Failure != nil || len(res.Modules) != total {
			b.Fatalf("warm stale-touch Check failed: passed=%v mods=%d failure=%+v", res.Passed, len(res.Modules), res.Failure)
		}
	}
}
