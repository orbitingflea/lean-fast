package check

import (
	"bytes"
	"context"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/store"
	"github.com/orbitingflea/lean-fast/internal/tickets"
	"github.com/orbitingflea/lean-fast/internal/workspace"
)

func TestStrongerCASPreResolvedReusePreservesMatchedKeyAndStoreAccounting(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/Base.lean":  "module\npublic def baseVal : Nat := 1\n",
		"Demo/Mid.lean":   "module\npublic import Demo.Base\npublic def midVal : Nat := baseVal + 1\n",
		"Demo/Audit.lean": "import Demo.Mid\n#print axioms midVal\n",
	})
	clientEnv := buildClientEnv(baseEnv, nil)
	ctx := context.Background()

	allPlan, err := workspace.PlanCheck(ctx, cacheDir, workspace.CheckPlanInput{
		WorktreeDir: projDir,
		All:         true,
		ClientEnv:   clientEnv,
	})
	if err != nil {
		t.Fatalf("all PlanCheck: %v", err)
	}
	resolvedSeed := make(map[string]workspace.ResolvedModuleArtifact)
	strongKeys := make(map[string]string)
	metaPaths := make(map[string]string)
	for _, lvl := range allPlan.Levels {
		for _, pm := range lvl {
			exp := "exp-" + pm.Module
			key, mPath, oParts, iParts := seedModuleCASBundle(t, cacheDir, allPlan.Layout, allPlan.Layout.PackageName, pm, resolvedSeed, exp, true, true)
			strongKeys[pm.Module] = key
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

	singlePlan, err := workspace.PlanCheck(ctx, cacheDir, workspace.CheckPlanInput{
		WorktreeDir: projDir,
		Targets:     []string{"Demo/Mid.lean"},
		ClientEnv:   clientEnv,
	})
	if err != nil {
		t.Fatalf("single PlanCheck: %v", err)
	}
	weakKeys := make(map[string]string)
	singleRes := make(map[string]workspace.ResolvedModuleArtifact)
	for _, lvl := range singlePlan.Levels {
		for _, pm := range lvl {
			wk := workspace.ComputeModuleCASKeyForModule(singlePlan.Layout.Toolchain.Digest, singlePlan.Layout.PackageName, pm, singleRes)
			weakKeys[pm.Module] = wk
			if wk == strongKeys[pm.Module] {
				t.Fatalf("%s: expected distinct weak and strong keys", pm.Module)
			}
			if pm.InitialPlan != workspace.PlanSkipOverlay || pm.PreResolved == nil || pm.PreResolvedCASKey != strongKeys[pm.Module] {
				t.Fatalf("%s: expected PlanSkipOverlay with strong key %q, got plan=%s key=%q", pm.Module, strongKeys[pm.Module], pm.InitialPlan, pm.PreResolvedCASKey)
			}
			singleRes[pm.Module] = *pm.PreResolved
		}
	}

	for _, mod := range []string{"Demo.Base", "Demo.Mid"} {
		if err := os.Remove(metaPaths[mod]); err != nil {
			t.Fatalf("remove fastmeta for %s: %v", mod, err)
		}
	}

	st, err := store.Open(cacheDir)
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

	mods, _, _, allOK, wroteCache, fail := w.executePlan(ctx, singlePlan)
	if !allOK || fail != nil || len(mods) != 2 || !wroteCache {
		t.Fatalf("executePlan failed: allOK=%v fail=%v wroteCache=%v mods=%+v", allOK, fail, wroteCache, mods)
	}
	if countLines(t, callLog) != 0 {
		t.Fatalf("expected 0 worker spawns, got %d", countLines(t, callLog))
	}
	for _, m := range mods {
		if !m.Passed || !m.ModuleCacheHit {
			t.Fatalf("expected cache hit for %s, got %+v", m.Module, m)
		}
	}
	for _, mod := range []string{"Demo.Base", "Demo.Mid"} {
		if touched, err := st.TouchModule(ctx, strongKeys[mod]); err != nil || !touched {
			t.Fatalf("%s: expected strong key %q registered in store, touched=%v err=%v", mod, strongKeys[mod], touched, err)
		}
		if touched, err := st.TouchModule(ctx, weakKeys[mod]); err != nil || touched {
			t.Fatalf("%s: weak key %q must not be registered in store, touched=%v err=%v", mod, weakKeys[mod], touched, err)
		}
	}

	t.Run("non_preresolved_disk_probe_touches_strong_key", func(t *testing.T) {
		proj2, cache2, env2 := makeFakeProject(t, map[string]string{
			"Demo/Base.lean":  "module\npublic def baseVal : Nat := 1\n",
			"Demo/Audit.lean": "import Demo.Base\n#print axioms baseVal\n",
		})
		cEnv2 := buildClientEnv(env2, nil)
		allP, err := workspace.PlanCheck(ctx, cache2, workspace.CheckPlanInput{
			WorktreeDir: proj2,
			All:         true,
			ClientEnv:   cEnv2,
		})
		if err != nil {
			t.Fatalf("all PlanCheck: %v", err)
		}
		baseStrongPM := allP.Levels[0][0]
		strongKey, _, _, _ := seedModuleCASBundle(t, cache2, allP.Layout, allP.Layout.PackageName, baseStrongPM, nil, "exp-base", true, true)

		singleP, err := workspace.PlanCheck(ctx, cache2, workspace.CheckPlanInput{
			WorktreeDir: proj2,
			Targets:     []string{"Demo/Base.lean"},
			ClientEnv:   cEnv2,
		})
		if err != nil {
			t.Fatalf("single PlanCheck: %v", err)
		}
		pm := &singleP.Levels[0][0]
		weakKey := workspace.ComputeModuleCASKeyForModule(singleP.Layout.Toolchain.Digest, singleP.Layout.PackageName, *pm, nil)
		if weakKey == strongKey {
			t.Fatalf("expected distinct weak and strong keys")
		}
		pm.InitialPlan = workspace.PlanElaborate
		pm.PreResolved = nil
		pm.PreResolvedCASKey = ""

		st2, err := store.Open(cache2)
		if err != nil {
			t.Fatalf("store.Open: %v", err)
		}
		defer func() { _ = st2.Close() }()
		w2 := &waveExecContext{
			store:     st2,
			cacheDir:  cache2,
			canonProj: proj2,
			baseEnv:   env2,
			clientEnv: cEnv2,
			opts:      checkOptions{workerBin: bin},
		}
		mods2, _, _, allOK2, wrote2, fail2 := w2.executePlan(ctx, singleP)
		if !allOK2 || fail2 != nil || len(mods2) != 1 || !mods2[0].ModuleCacheHit || !wrote2 {
			t.Fatalf("expected disk stronger-key hit and store registration: allOK=%v fail=%v wrote=%v mods=%+v", allOK2, fail2, wrote2, mods2)
		}
		if touched, err := st2.TouchModule(ctx, strongKey); err != nil || !touched {
			t.Fatalf("expected strong key %q registered in store, touched=%v err=%v", strongKey, touched, err)
		}
		if touched, err := st2.TouchModule(ctx, weakKey); err != nil || touched {
			t.Fatalf("weak key %q must not be registered in store, touched=%v err=%v", weakKey, touched, err)
		}
	})
}

func TestStrongerCASAllFollowedBySingleFileAndReverseDirection(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/Base.lean":  "def baseVal : Nat := 1\n",
		"Demo/Mid.lean":   "import Demo.Base\ndef midVal : Nat := baseVal + 1\n",
		"Demo/Audit.lean": "import Demo.Mid\n#print axioms midVal\n",
	})
	cfg := abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)}
	callLog := filepath.Join(t.TempDir(), "calls")
	bin := makeFakeWorker(t, fakeWorkerSpec{CallCountPath: callLog})

	allRes := Check(context.Background(), cfg, abstract.CheckRequest{
		CheckAll: true,
	}, WithBaseEnv(baseEnv), withWorkerBinary(bin))
	if !allRes.Passed || allRes.Failure != nil || len(allRes.Modules) != 3 {
		t.Fatalf("CheckAll failed: %+v", allRes)
	}
	if calls := countLines(t, callLog); calls != 3 {
		t.Fatalf("expected 3 cold worker spawns for --all, got %d", calls)
	}

	singleRes := Check(context.Background(), cfg, abstract.CheckRequest{
		Targets:         []abstract.FilePath{"Demo/Mid.lean"},
		SkipReverseDeps: true,
	}, WithBaseEnv(baseEnv), withWorkerBinary(bin))
	if !singleRes.Passed || singleRes.Failure != nil || len(singleRes.Modules) != 2 {
		t.Fatalf("single-file Check after --all failed: %+v", singleRes)
	}
	for _, m := range singleRes.Modules {
		if !m.ModuleCacheHit {
			t.Fatalf("expected cache hit for %s after --all, got %+v", m.Module, m)
		}
	}
	if calls := countLines(t, callLog); calls != 3 {
		t.Fatalf("expected 0 extra worker spawns for unchanged single file after --all, total=%d", calls)
	}

	t.Run("weaker_single_file_does_not_satisfy_stronger_all_and_stays_immutable", func(t *testing.T) {
		proj2, cache2, env2 := makeFakeProject(t, map[string]string{
			"Demo/Base.lean":  "def baseVal : Nat := 1\n",
			"Demo/Audit.lean": "import Demo.Base\n#print axioms baseVal\n",
		})
		cfg2 := abstract.Config{ProjectDir: abstract.DirPath(proj2), CacheDir: abstract.DirPath(cache2)}
		log2 := filepath.Join(t.TempDir(), "calls2")
		bin2 := makeFakeWorker(t, fakeWorkerSpec{CallCountPath: log2, TheoremsTotal: 2, TheoremHits: 1})

		weakRes := Check(context.Background(), cfg2, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Demo/Base.lean"},
			SkipReverseDeps: true,
		}, WithBaseEnv(env2), withWorkerBinary(bin2))
		if !weakRes.Passed || weakRes.Failure != nil || len(weakRes.Modules) != 1 || weakRes.Modules[0].ModuleCacheHit {
			t.Fatalf("initial weak check failed: %+v", weakRes)
		}

		weakMetaByMod := findModuleFastMetaFiles(t, cache2)
		weakMetaPath := weakMetaByMod["Demo.Base"]
		if weakMetaPath == "" {
			t.Fatalf("missing weak .fastmeta for Demo.Base")
		}
		weakOleanPath := strings.TrimSuffix(weakMetaPath, ".fastmeta") + ".olean"
		weakMetaBefore, err := os.ReadFile(weakMetaPath)
		if err != nil {
			t.Fatal(err)
		}
		weakOleanBefore, err := os.ReadFile(weakOleanPath)
		if err != nil {
			t.Fatal(err)
		}

		strongBin := makeFakeWorker(t, fakeWorkerSpec{CallCountPath: log2, ExportHash: "exp-strong-base"})
		strongRes := Check(context.Background(), cfg2, abstract.CheckRequest{
			CheckAll: true,
		}, WithBaseEnv(env2), withWorkerBinary(strongBin))
		if !strongRes.Passed || strongRes.Failure != nil || len(strongRes.Modules) != 2 {
			t.Fatalf("strong --all check failed: %+v", strongRes)
		}
		for _, m := range strongRes.Modules {
			if m.ModuleCacheHit {
				t.Fatalf("weaker entry must not satisfy stronger --all lookup for %s", m.Module)
			}
		}

		weakMetaAfter, err := os.ReadFile(weakMetaPath)
		if err != nil {
			t.Fatal(err)
		}
		weakOleanAfter, err := os.ReadFile(weakOleanPath)
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Equal(weakMetaBefore, weakMetaAfter) || !bytes.Equal(weakOleanBefore, weakOleanAfter) {
			t.Fatalf("weaker physical CAS bundle was mutated in place by stronger build")
		}
	})
}

func TestStrongerCASConcurrentExportAndUpgradePreserveImmutability(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/Base.lean": "module\npublic def baseVal : Nat := 1\n",
	})
	clientEnv := buildClientEnv(baseEnv, nil)
	ctx := context.Background()

	weakPlan, err := workspace.PlanCheck(ctx, cacheDir, workspace.CheckPlanInput{
		WorktreeDir: projDir,
		Targets:     []string{"Demo/Base.lean"},
		ClientEnv:   clientEnv,
	})
	if err != nil {
		t.Fatalf("weak PlanCheck: %v", err)
	}
	weakPM := weakPlan.Levels[0][0]
	weakKey, weakMetaPath, weakOleanParts, _ := seedModuleCASBundle(t, cacheDir, weakPlan.Layout, weakPlan.Layout.PackageName, weakPM, nil, "exp-stubbed", false, true)
	weakContents := make(map[string][]byte, len(weakOleanParts)+1)
	for _, p := range append(append([]string(nil), weakOleanParts...), weakMetaPath) {
		b, rErr := os.ReadFile(p)
		if rErr != nil {
			t.Fatal(rErr)
		}
		weakContents[p] = b
	}

	strongPM := weakPM
	strongPM.RequireUnstubbed = true
	strongKey := workspace.ComputeModuleCASKeyForModule(weakPlan.Layout.Toolchain.Digest, weakPlan.Layout.PackageName, strongPM, nil)
	if weakKey == strongKey {
		t.Fatalf("expected separate weak and strong physical keys")
	}

	t.Run("direct_executePlan_export_publishes_to_strong_key_without_mutating_weak", func(t *testing.T) {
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

		callLog := filepath.Join(t.TempDir(), "calls")
		bin := makeFakeWorker(t, fakeWorkerSpec{CallCountPath: callLog, ExportHash: "exp-unstubbed"})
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
		mods, _, gotRes, allOK, _, fail := w.executePlan(ctx, weakPlan)
		if !allOK || fail != nil || len(mods) != 1 || mods[0].ModuleCacheHit {
			t.Fatalf("expected unstubbed rebuild, allOK=%v fail=%v mods=%+v", allOK, fail, mods)
		}
		if !gotRes["Demo.Base"].Unstubbed || gotRes["Demo.Base"].HasStubbedTheorems {
			t.Fatalf("expected unstubbed artifact, got %+v", gotRes["Demo.Base"])
		}
		if !strings.Contains(gotRes["Demo.Base"].BaseOleanPath, strongKey) {
			t.Fatalf("expected published path under strong key %q, got %q", strongKey, gotRes["Demo.Base"].BaseOleanPath)
		}
		for p, want := range weakContents {
			got, rErr := os.ReadFile(p)
			if rErr != nil || !bytes.Equal(got, want) {
				t.Fatalf("weak physical file %s was modified during stronger publish (err=%v)", p, rErr)
			}
		}
	})

	t.Run("concurrent_normal_and_export_checks_never_corrupt_or_overwrite", func(t *testing.T) {
		proj2, cache2, env2 := makeFakeProject(t, map[string]string{
			"Demo/A.lean": "def a : Nat := 1\n",
			"Demo/B.lean": "import Demo.A\ndef b : Nat := a + 1\n",
		})
		cfg2 := abstract.Config{ProjectDir: abstract.DirPath(proj2), CacheDir: abstract.DirPath(cache2)}
		stubBin := makeFakeWorker(t, fakeWorkerSpec{TheoremsTotal: 2, TheoremHits: 1, SleepMS: 15})
		cleanBin := makeFakeWorker(t, fakeWorkerSpec{TheoremsTotal: 2, TheoremHits: 0, SleepMS: 15})

		var wg sync.WaitGroup
		errs := make(chan string, 12)
		for i := 0; i < 4; i++ {
			wg.Add(2)
			go func() {
				defer wg.Done()
				res := Check(ctx, cfg2, abstract.CheckRequest{
					Targets:         []abstract.FilePath{"Demo/A.lean"},
					SkipReverseDeps: true,
				}, WithBaseEnv(env2), withWorkerBinary(stubBin))
				if !res.Passed || res.Failure != nil {
					errs <- "normal check failed"
				}
			}()
			go func(idx int) {
				defer wg.Done()
				expDir := filepath.Join(t.TempDir(), "exp")
				res := Check(ctx, cfg2, abstract.CheckRequest{
					CheckAll:       true,
					ExportOleanDir: abstract.DirPath(expDir),
				}, WithBaseEnv(env2), withWorkerBinary(cleanBin))
				if !res.Passed || res.Failure != nil {
					errs <- "export check failed"
					return
				}
				if _, err := os.Stat(filepath.Join(expDir, "Demo", "A.olean")); err != nil {
					errs <- "missing exported Demo/A.olean"
				}
			}(i)
		}
		wg.Wait()
		close(errs)
		for msg := range errs {
			t.Fatal(msg)
		}
	})
}

func TestRealLeanMultipartModuleStrongerCASProbing(t *testing.T) {
	tc, workerBin := ensureSharedRealLeanWorker(t)
	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Minute)
	defer cancel()

	files := map[string]string{
		"Sample/Base.lean": strings.Join([]string{
			"module",
			"@[expose] public def baseVal : Nat := 7",
			"public theorem baseThm : baseVal = 7 := rfl",
			"",
		}, "\n"),
		"Sample/Plain.lean": strings.Join([]string{
			"module",
			"public import Sample.Base",
			"public theorem plainThm : baseVal = 7 := baseThm",
			"",
		}, "\n"),
		"Sample/MetaAudit.lean": strings.Join([]string{
			"module",
			"meta import Sample.Base",
			"import all Sample.Plain",
			"#print axioms plainThm",
			"",
		}, "\n"),
	}

	t.Run("all_then_single_unchanged_module_and_export_rebuild_nothing", func(t *testing.T) {
		proj := makeRealLeanProject(t, "multipart-stronger", files)
		cacheDir := filepath.Join(t.TempDir(), "cache")
		cfg := abstract.Config{ProjectDir: abstract.DirPath(proj), CacheDir: abstract.DirPath(cacheDir)}

		rAll := Check(ctx, cfg, abstract.CheckRequest{CheckAll: true}, withWorkerBinary(workerBin))
		if !rAll.Passed || rAll.Failure != nil || len(rAll.Modules) != 3 {
			t.Fatalf("CheckAll failed: %+v", rAll)
		}
		for _, m := range rAll.Modules {
			if m.ModuleCacheHit {
				t.Fatalf("expected cold miss on initial --all for %s", m.Module)
			}
		}

		rBase := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/Base.lean"},
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !rBase.Passed || rBase.Failure != nil || len(rBase.Modules) != 1 || !rBase.Modules[0].ModuleCacheHit {
			t.Fatalf("expected Sample.Base cache hit after --all, got %+v", rBase)
		}

		rPlain := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/Plain.lean"},
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !rPlain.Passed || rPlain.Failure != nil || len(rPlain.Modules) != 2 {
			t.Fatalf("single-file Sample/Plain.lean failed: %+v", rPlain)
		}
		for _, m := range rPlain.Modules {
			if !m.ModuleCacheHit {
				t.Fatalf("expected cache hit for %s on unchanged Sample/Plain.lean after --all", m.Module)
			}
		}

		expDir := filepath.Join(t.TempDir(), "exported")
		rExp := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/Plain.lean"},
			SkipReverseDeps: true,
			ExportOleanDir:  abstract.DirPath(expDir),
		}, withWorkerBinary(workerBin))
		if !rExp.Passed || rExp.Failure != nil || len(rExp.Modules) != 2 {
			t.Fatalf("export check failed: %+v", rExp)
		}
		for _, m := range rExp.Modules {
			if !m.ModuleCacheHit {
				t.Fatalf("expected unstubbed stronger CAS hit for export of %s", m.Module)
			}
		}
		for _, rel := range []string{
			"Sample/Base.olean", "Sample/Base.olean.server", "Sample/Base.olean.private", "Sample/Base.ir", "Sample/Base.ir.sig",
			"Sample/Plain.olean", "Sample/Plain.olean.server", "Sample/Plain.olean.private",
		} {
			if _, err := os.Stat(filepath.Join(expDir, filepath.FromSlash(rel))); err != nil {
				t.Fatalf("missing exported multipart artifact %s: %v", rel, err)
			}
		}
		axOut := runLeanPrintAxioms(t, tc, expDir, "import Sample.Plain\n#print axioms plainThm\n")
		if strings.Contains(axOut, "sorryAx") {
			t.Fatalf("exported multipart .oleans leaked sorryAx:\n%s", axOut)
		}
	})

	t.Run("weaker_single_module_does_not_satisfy_stronger_meta_audit", func(t *testing.T) {
		proj := makeRealLeanProject(t, "multipart-weaker-first", files)
		cacheDir := filepath.Join(t.TempDir(), "cache")
		cfg := abstract.Config{ProjectDir: abstract.DirPath(proj), CacheDir: abstract.DirPath(cacheDir)}

		rWeak := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/Base.lean"},
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !rWeak.Passed || rWeak.Failure != nil || len(rWeak.Modules) != 1 || rWeak.Modules[0].ModuleCacheHit {
			t.Fatalf("initial weak Base check failed: %+v", rWeak)
		}

		weakMetaPath := findModuleFastMetaFiles(t, cacheDir)["Sample.Base"]
		if weakMetaPath == "" {
			t.Fatalf("missing weak .fastmeta for Sample.Base")
		}
		weakStem := strings.TrimSuffix(weakMetaPath, ".fastmeta")
		weakBefore := make(map[string][]byte)
		for _, suf := range []string{".fastmeta", ".olean", ".olean.server", ".olean.private"} {
			p := weakStem + suf
			b, err := os.ReadFile(p)
			if err != nil {
				t.Fatalf("read weak part %s: %v", p, err)
			}
			weakBefore[p] = b
		}

		rStrong := Check(ctx, cfg, abstract.CheckRequest{CheckAll: true}, withWorkerBinary(workerBin))
		if !rStrong.Passed || rStrong.Failure != nil || len(rStrong.Modules) != 3 {
			t.Fatalf("strong CheckAll failed: %+v", rStrong)
		}
		if findModuleResult(t, rStrong, "Sample.Base").ModuleCacheHit {
			t.Fatalf("weaker Sample.Base entry must not satisfy stronger MetaAudit --all lookup")
		}
		for p, want := range weakBefore {
			got, err := os.ReadFile(p)
			if err != nil || !bytes.Equal(got, want) {
				t.Fatalf("weak multipart bundle file %s changed during stronger rebuild (err=%v)", p, err)
			}
		}
	})
}
