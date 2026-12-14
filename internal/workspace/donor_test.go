package workspace

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func setupUnit2DonorAndWorktree(t *testing.T, tcID, lakefileToml, baseSrc, clientSrc string) (string, string, string) {
	t.Helper()
	cacheRoot := t.TempDir()
	root := t.TempDir()
	donor := filepath.Join(root, "donor")
	wt := filepath.Join(root, "wt")

	cfgTime := time.Now().Add(-30 * time.Second)
	artTime := time.Now().Add(-10 * time.Second)

	for _, dir := range []string{donor, wt} {
		mustWriteFile(t, filepath.Join(dir, "lean-toolchain"), tcID+"\n")
		mustWriteFile(t, filepath.Join(dir, "lakefile.toml"), lakefileToml)
		mustWriteFile(t, filepath.Join(dir, "lake-manifest.json"), `{
  "version": "1.1.0",
  "name": "demo",
  "lakeDir": ".lake",
  "packagesDir": ".lake/packages",
  "fixedToolchain": false,
  "packages": []
}`)
		mustWriteFile(t, filepath.Join(dir, "Demo", "Base.lean"), baseSrc)
		_ = os.Chtimes(filepath.Join(dir, "lean-toolchain"), cfgTime, cfgTime)
		_ = os.Chtimes(filepath.Join(dir, "lakefile.toml"), cfgTime, cfgTime)
		_ = os.Chtimes(filepath.Join(dir, "lake-manifest.json"), cfgTime, cfgTime)
		_ = os.Chtimes(filepath.Join(dir, "Demo", "Base.lean"), cfgTime, cfgTime)
	}
	mustWriteFile(t, filepath.Join(donor, "Demo", "Client.lean"), "module\npublic import Demo.Base\npublic def clientVal : Nat := baseVal\n")
	mustWriteFile(t, filepath.Join(wt, "Demo", "Client.lean"), clientSrc)

	baseLib := filepath.Join(donor, ".lake", "build", "lib", "lean", "Demo")
	for _, p := range []struct {
		path string
		body string
	}{
		{filepath.Join(baseLib, "Base.olean"), "fake-base-olean"},
		{filepath.Join(baseLib, "Base.olean.server"), "fake-base-server"},
		{filepath.Join(baseLib, "Base.olean.private"), "fake-base-private"},
		{filepath.Join(baseLib, "Base.ilean"), "{}"},
		{filepath.Join(baseLib, "Base.trace"), `{"schemaVersion":"2025-09-10","synthetic":false,"outputs":{"m":true},"log":[]}`},
		{filepath.Join(baseLib, "Base.ir"), "fake-base-ir"},
		{filepath.Join(baseLib, "Base.ir.sig"), "fake-base-irsig"},
	} {
		mustWriteFile(t, p.path, p.body)
		_ = os.Chtimes(p.path, artTime, artTime)
	}

	writeTestDonorRecord(t, cacheRoot, wt, donor)
	return cacheRoot, donor, wt
}

func planModuleByName(t *testing.T, plan *CheckPlan, mod string) PlannedModule {
	t.Helper()
	for _, lvl := range plan.Levels {
		for _, pm := range lvl {
			if pm.Module == mod {
				return pm
			}
		}
	}
	t.Fatalf("module %s not found in plan", mod)
	return PlannedModule{}
}

func TestUnit2DonorInvalidatedOnWorktreeConfigChange(t *testing.T) {
	tcID := installedTestToolchainID(t)
	ctx := context.Background()

	origToml := strings.Join([]string{
		`name = "demo"`,
		`[leanOptions]`,
		`autoImplicit = true`,
		`[[lean_lib]]`,
		`name = "Demo"`,
	}, "\n") + "\n"
	baseSrc := "module\npublic def baseVal : Nat := 1\n"
	clientSrc := "module\npublic import Demo.Base\npublic def clientVal : Nat := baseVal + 1\n"

	cacheRoot, donor, wt := setupUnit2DonorAndWorktree(t, tcID, origToml, baseSrc, clientSrc)
	clientPath := filepath.Join(wt, "Demo", "Client.lean")

	baseline, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
		WorktreeDir: wt,
		Targets:     []string{clientPath},
	})
	if err != nil {
		t.Fatalf("baseline PlanCheck: %v", err)
	}
	if pm := planModuleByName(t, baseline, "Demo.Base"); pm.InitialPlan != PlanLinkDonor {
		t.Fatalf("expected baseline Demo.Base PlanLinkDonor, got %v", pm.InitialPlan)
	}

	t.Run("worktree_lakefile_option_change", func(t *testing.T) {
		modifiedToml := strings.ReplaceAll(origToml, "autoImplicit = true", "autoImplicit = false")
		mustWriteFile(t, filepath.Join(wt, "lakefile.toml"), modifiedToml)
		defer mustWriteFile(t, filepath.Join(wt, "lakefile.toml"), origToml)

		plan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
			WorktreeDir: wt,
			Targets:     []string{clientPath},
		})
		if err != nil {
			t.Fatalf("PlanCheck after worktree lakefile edit: %v", err)
		}
		if pm := planModuleByName(t, plan, "Demo.Base"); pm.InitialPlan != PlanElaborate {
			t.Fatalf("expected Demo.Base PlanElaborate after worktree option change, got %v", pm.InitialPlan)
		}
	})

	t.Run("worktree_manifest_change", func(t *testing.T) {
		origManifest, rErr := os.ReadFile(filepath.Join(donor, "lake-manifest.json"))
		if rErr != nil {
			t.Fatal(rErr)
		}
		changedManifest := strings.ReplaceAll(string(origManifest), `"fixedToolchain": false`, `"fixedToolchain": true`)
		mustWriteFile(t, filepath.Join(wt, "lake-manifest.json"), changedManifest)
		defer mustWriteFile(t, filepath.Join(wt, "lake-manifest.json"), string(origManifest))

		plan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
			WorktreeDir: wt,
			Targets:     []string{clientPath},
		})
		if err != nil {
			t.Fatalf("PlanCheck after manifest edit: %v", err)
		}
		if pm := planModuleByName(t, plan, "Demo.Base"); pm.InitialPlan != PlanElaborate {
			t.Fatalf("expected Demo.Base PlanElaborate after worktree manifest change, got %v", pm.InitialPlan)
		}
	})
}

func TestUnit2DonorRejectedWhenDonorConfigNewerThanOlean(t *testing.T) {
	tcID := installedTestToolchainID(t)
	ctx := context.Background()

	origToml := "name = \"demo\"\n[[lean_lib]]\nname = \"Demo\"\n"
	cacheRoot, donor, wt := setupUnit2DonorAndWorktree(
		t, tcID, origToml,
		"module\npublic def baseVal : Nat := 1\n",
		"module\npublic import Demo.Base\npublic def clientVal : Nat := baseVal + 2\n",
	)
	clientPath := filepath.Join(wt, "Demo", "Client.lean")

	for _, cfgName := range []string{"lakefile.toml", "lean-toolchain", "lake-manifest.json"} {
		t.Run(cfgName, func(t *testing.T) {
			cfgPath := filepath.Join(donor, cfgName)
			origSt, err := os.Stat(cfgPath)
			if err != nil {
				t.Fatal(err)
			}
			newer := time.Now().Add(5 * time.Second)
			if err := os.Chtimes(cfgPath, newer, newer); err != nil {
				t.Fatal(err)
			}
			defer func() { _ = os.Chtimes(cfgPath, origSt.ModTime(), origSt.ModTime()) }()

			plan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
				WorktreeDir: wt,
				Targets:     []string{clientPath},
			})
			if err != nil {
				t.Fatalf("PlanCheck: %v", err)
			}
			if pm := planModuleByName(t, plan, "Demo.Base"); pm.InitialPlan != PlanElaborate {
				t.Fatalf("expected PlanElaborate when donor %s is newer than donor .olean, got %v", cfgName, pm.InitialPlan)
			}
		})
	}
}

func TestUnit2ParseDonorLakeTraceRejectsSyntheticErrorAndOutputsMismatch(t *testing.T) {
	tcID := installedTestToolchainID(t)
	ctx := context.Background()

	origToml := "name = \"demo\"\n[[lean_lib]]\nname = \"Demo\"\n"
	cacheRoot, donor, wt := setupUnit2DonorAndWorktree(
		t, tcID, origToml,
		"module\npublic def baseVal : Nat := 1\n",
		"module\npublic import Demo.Base\npublic def clientVal : Nat := baseVal + 3\n",
	)
	donorBase := filepath.Join(donor, ".lake", "build", "lib", "lean", "Demo", "Base.olean")
	tracePath := filepath.Join(donor, ".lake", "build", "lib", "lean", "Demo", "Base.trace")
	clientPath := filepath.Join(wt, "Demo", "Client.lean")

	t.Run("synthetic_trace_rejected", func(t *testing.T) {
		mustWriteFile(t, tracePath, `{"schemaVersion":"2025-09-10","synthetic":true,"inputs":[],"log":[]}`)
		info := parseDonorLakeTraceInfo(donorTraceSpec{donorBase: donorBase, projectRoot: wt, donorRoot: donor, modAbsFile: filepath.Join(wt, "Demo", "Base.lean"), wantIsModule: true, srcDirs: []string{wt}})
		if info.TraceOK {
			t.Fatal("expected parseDonorLakeTraceInfo to reject synthetic=true trace")
		}
	})

	t.Run("error_log_entry_rejected", func(t *testing.T) {
		mustWriteFile(t, tracePath, `{"schemaVersion":"2025-09-10","synthetic":false,"log":[{"level":"error","message":"Demo/Base.lean:1:0: error msg"}]}`)
		info := parseDonorLakeTraceInfo(donorTraceSpec{donorBase: donorBase, projectRoot: wt, donorRoot: donor, modAbsFile: filepath.Join(wt, "Demo", "Base.lean"), wantIsModule: true, srcDirs: []string{wt}})
		if info.TraceOK {
			t.Fatal("expected parseDonorLakeTraceInfo to reject trace with error log entry")
		}
	})

	t.Run("outputs_is_module_mismatch_rejects_donor_link", func(t *testing.T) {
		mustWriteFile(t, tracePath, `{"schemaVersion":"2025-09-10","synthetic":false,"outputs":{"m":false},"log":[]}`)
		_ = os.Chtimes(tracePath, time.Now().Add(-5*time.Second), time.Now().Add(-5*time.Second))

		plan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
			WorktreeDir: wt,
			Targets:     []string{clientPath},
		})
		if err != nil {
			t.Fatalf("PlanCheck: %v", err)
		}
		if pm := planModuleByName(t, plan, "Demo.Base"); pm.InitialPlan != PlanElaborate {
			t.Fatalf("expected PlanElaborate when trace outputs.m=false mismatches module header, got %v", pm.InitialPlan)
		}
	})

	t.Run("remote_cache_trace_without_log_or_inputs_accepted", func(t *testing.T) {
		mustWriteFile(t, tracePath, `{"schemaVersion":"2025-09-10","depHash":"0123456789abcdef","outputs":{"m":true,"o":["h1","h2","h3"],"i":"h4","rs":"h5","r":"h6","c":"h7"}}`)
		info := parseDonorLakeTraceInfo(donorTraceSpec{donorBase: donorBase, projectRoot: wt, donorRoot: donor, modAbsFile: filepath.Join(wt, "Demo", "Base.lean"), wantIsModule: true, srcDirs: []string{wt}})
		if info.RejectPlan || info.TraceOK || !info.RemoteCacheOK {
			t.Fatalf("expected RemoteCacheOK=true, TraceOK=false, RejectPlan=false; got %+v", info)
		}
		plan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
			WorktreeDir: wt,
			Targets:     []string{clientPath},
		})
		if err != nil {
			t.Fatalf("PlanCheck: %v", err)
		}
		pm := planModuleByName(t, plan, "Demo.Base")
		if pm.InitialPlan != PlanLinkDonor || pm.PreResolved == nil {
			t.Fatalf("expected PlanLinkDonor for remote-cache trace, got %+v", pm)
		}
		if pm.PreResolved.DonorTraceLoaded || !pm.PreResolved.DonorRemoteCacheLoaded {
			t.Fatalf("expected DonorTraceLoaded=false and DonorRemoteCacheLoaded=true, got %+v", pm.PreResolved)
		}
	})

	t.Run("remote_cache_outputs_is_module_mismatch_rejected", func(t *testing.T) {
		mustWriteFile(t, tracePath, `{"schemaVersion":"2025-09-10","depHash":"0123456789abcdef","outputs":{"m":false,"o":["h1"]}}`)
		info := parseDonorLakeTraceInfo(donorTraceSpec{donorBase: donorBase, projectRoot: wt, donorRoot: donor, modAbsFile: filepath.Join(wt, "Demo", "Base.lean"), wantIsModule: true, srcDirs: []string{wt}})
		if !info.RejectPlan || info.RemoteCacheOK || info.TraceOK {
			t.Fatalf("expected RejectPlan=true on remote-cache outputs.m mismatch, got %+v", info)
		}
		plan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
			WorktreeDir: wt,
			Targets:     []string{clientPath},
		})
		if err != nil {
			t.Fatalf("PlanCheck: %v", err)
		}
		if pm := planModuleByName(t, plan, "Demo.Base"); pm.InitialPlan != PlanElaborate {
			t.Fatalf("expected PlanElaborate when remote-cache outputs.m=false mismatches module header, got %v", pm.InitialPlan)
		}
	})

	t.Run("missing_log_and_missing_outputs_or_dephash_rejected", func(t *testing.T) {
		for _, payload := range []string{
			`{}`,
			`{"schemaVersion":"2025-09-10","depHash":"abc"}`,
			`{"schemaVersion":"2025-09-10","outputs":{"m":true,"o":["h1"]}}`,
			`{"schemaVersion":"2025-09-10","depHash":"abc","outputs":{"m":true,"o":[]}}`,
		} {
			mustWriteFile(t, tracePath, payload)
			info := parseDonorLakeTraceInfo(donorTraceSpec{donorBase: donorBase, projectRoot: wt, donorRoot: donor, modAbsFile: filepath.Join(wt, "Demo", "Base.lean"), wantIsModule: true, srcDirs: []string{wt}})
			if !info.RejectPlan || info.RemoteCacheOK || info.TraceOK {
				t.Fatalf("payload %s: expected RejectPlan=true, got %+v", payload, info)
			}
		}
	})

	t.Run("synthetic_true_without_log_not_remote_cache_trusted", func(t *testing.T) {
		mustWriteFile(t, tracePath, `{"schemaVersion":"2025-09-10","synthetic":true,"depHash":"abc","outputs":{"m":true,"o":["h1"]}}`)
		info := parseDonorLakeTraceInfo(donorTraceSpec{donorBase: donorBase, projectRoot: wt, donorRoot: donor, modAbsFile: filepath.Join(wt, "Demo", "Base.lean"), wantIsModule: true, srcDirs: []string{wt}})
		if info.RemoteCacheOK || info.TraceOK {
			t.Fatalf("expected RemoteCacheOK=false and TraceOK=false for synthetic=true without log, got %+v", info)
		}
	})

	t.Run("hardlinked_remote_cache_parts_with_fresh_hash_sidecars_accepted", func(t *testing.T) {
		mustWriteFile(t, tracePath, `{"schemaVersion":"2025-09-10","depHash":"0123456789abcdef","outputs":{"m":true,"o":["h1","h2","h3"],"i":"h4","rs":"h5","r":"h6","c":"h7"}}`)
		baseLibDir := filepath.Dir(donorBase)
		oldTime := time.Now().Add(-2 * time.Hour)
		freshTime := time.Now().Add(2 * time.Second)
		parts := []string{
			filepath.Join(baseLibDir, "Base.olean"),
			filepath.Join(baseLibDir, "Base.olean.server"),
			filepath.Join(baseLibDir, "Base.olean.private"),
			filepath.Join(baseLibDir, "Base.ir"),
		}
		for _, p := range parts {
			mustWriteFile(t, p+".hash", "0123456789abcdef\n")
			if err := os.Chtimes(p, oldTime, oldTime); err != nil {
				t.Fatal(err)
			}
			if err := os.Chtimes(p+".hash", freshTime, freshTime); err != nil {
				t.Fatal(err)
			}
		}
		if err := os.Chtimes(tracePath, freshTime, freshTime); err != nil {
			t.Fatal(err)
		}
		plan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
			WorktreeDir: wt,
			Targets:     []string{clientPath},
		})
		if err != nil {
			t.Fatalf("PlanCheck: %v", err)
		}
		pm := planModuleByName(t, plan, "Demo.Base")
		if pm.InitialPlan != PlanLinkDonor || pm.PreResolved == nil || !pm.PreResolved.DonorRemoteCacheLoaded {
			t.Fatalf("expected PlanLinkDonor with DonorRemoteCacheLoaded=true for hardlinked parts with fresh .hash sidecars, got %+v", pm)
		}

		newerCfg := freshTime.Add(10 * time.Second)
		cfgPath := filepath.Join(donor, "lakefile.toml")
		origCfgSt, err := os.Stat(cfgPath)
		if err != nil {
			t.Fatal(err)
		}
		if err := os.Chtimes(cfgPath, newerCfg, newerCfg); err != nil {
			t.Fatal(err)
		}
		defer func() { _ = os.Chtimes(cfgPath, origCfgSt.ModTime(), origCfgSt.ModTime()) }()

		planStale, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
			WorktreeDir: wt,
			Targets:     []string{clientPath},
		})
		if err != nil {
			t.Fatalf("PlanCheck stale: %v", err)
		}
		if pmStale := planModuleByName(t, planStale, "Demo.Base"); pmStale.InitialPlan != PlanElaborate {
			t.Fatalf("expected PlanElaborate when config is newer than .hash/.trace, got %v", pmStale.InitialPlan)
		}
	})
}

func TestUnit2HashDonorExportedOleanIncludesPartsAndOptsAndHeader(t *testing.T) {
	tcID := installedTestToolchainID(t)
	ctx := context.Background()

	tomlA := "name = \"demo\"\n[leanOptions]\nautoImplicit = false\n[[lean_lib]]\nname = \"Demo\"\n"
	clientSrc := "module\nmeta import Demo.Base\npublic def clientVal : Nat := baseVal\n"
	cacheRootA, donorA, wtA := setupUnit2DonorAndWorktree(t, tcID, tomlA, "module\npublic def baseVal : Nat := 1\n", clientSrc)
	clientPathA := filepath.Join(wtA, "Demo", "Client.lean")

	plan1, err := PlanCheck(ctx, cacheRootA, CheckPlanInput{
		WorktreeDir: wtA,
		Targets:     []string{clientPathA},
	})
	if err != nil {
		t.Fatalf("plan1: %v", err)
	}
	pm1 := planModuleByName(t, plan1, "Demo.Base")
	if pm1.InitialPlan != PlanLinkDonor || pm1.PreResolved == nil {
		t.Fatalf("expected PlanLinkDonor, got %+v", pm1)
	}

	privPath := filepath.Join(donorA, ".lake", "build", "lib", "lean", "Demo", "Base.olean.private")
	privSt, _ := os.Stat(privPath)
	mustWriteFile(t, privPath, "fake-base-private-mutated-bytes")
	_ = os.Chtimes(privPath, privSt.ModTime(), privSt.ModTime())

	plan2, err := PlanCheck(ctx, cacheRootA, CheckPlanInput{
		WorktreeDir: wtA,
		Targets:     []string{clientPathA},
	})
	if err != nil {
		t.Fatalf("plan2: %v", err)
	}
	pm2 := planModuleByName(t, plan2, "Demo.Base")
	if pm2.PreResolved.OleanExportHash == pm1.PreResolved.OleanExportHash {
		t.Fatal("expected OleanExportHash to change when .olean.private changed")
	}

	irPath := filepath.Join(donorA, ".lake", "build", "lib", "lean", "Demo", "Base.ir")
	irSt, _ := os.Stat(irPath)
	mustWriteFile(t, irPath, "fake-base-ir-mutated-size")
	_ = os.Chtimes(irPath, irSt.ModTime(), irSt.ModTime())

	plan3, err := PlanCheck(ctx, cacheRootA, CheckPlanInput{
		WorktreeDir: wtA,
		Targets:     []string{clientPathA},
	})
	if err != nil {
		t.Fatalf("plan3: %v", err)
	}
	pm3 := planModuleByName(t, plan3, "Demo.Base")
	if pm3.PreResolved.OleanExportHash == pm2.PreResolved.OleanExportHash {
		t.Fatal("expected OleanExportHash to change when .ir changed")
	}

	tomlB := "name = \"demo\"\n[leanOptions]\nautoImplicit = true\n[[lean_lib]]\nname = \"Demo\"\n"
	cacheRootB, _, wtB := setupUnit2DonorAndWorktree(t, tcID, tomlB, "module\npublic def baseVal : Nat := 1\n", clientSrc)
	planB, err := PlanCheck(ctx, cacheRootB, CheckPlanInput{
		WorktreeDir: wtB,
		Targets:     []string{filepath.Join(wtB, "Demo", "Client.lean")},
	})
	if err != nil {
		t.Fatalf("planB: %v", err)
	}
	pmB := planModuleByName(t, planB, "Demo.Base")
	if pmB.PreResolved.OleanExportHash == pm1.PreResolved.OleanExportHash {
		t.Fatal("expected OleanExportHash to include module OptsHash")
	}

	unsetEnvPM := &PlannedModule{
		Module: "Demo.UnsetEnv",
		Source: []byte("def v := IO.getEnv \"UNSET_DONOR_ENV\"\n"),
	}
	if donorTrackedInputsFresh(wtA, donorA, unsetEnvPM, clientPathA, privPath) {
		t.Fatal("expected DonorTrackedInputsFresh to reject module referencing literal IO.getEnv even when key is unset")
	}
}

func TestSharedDepsDonorRootPackage(t *testing.T) {
	const revA = "1111111111111111111111111111111111111111"
	const revB = "2222222222222222222222222222222222222222"
	const revTrans = "3333333333333333333333333333333333333333"

	hasDir := func(dirs []ReadOnlySearchDir, want string) bool {
		cleanWant := filepath.Clean(want)
		for _, d := range dirs {
			if filepath.Clean(string(d)) == cleanWant {
				return true
			}
		}
		return false
	}

	makeWTManifest := func(dep manifestPackage) *manifestInfo {
		return &manifestInfo{
			Name:        "downstream",
			PackagesDir: ".lake/packages",
			Packages: []manifestPackage{
				dep,
				{Name: "trans", Type: "git", URL: "https://example.invalid/trans", Rev: revTrans},
			},
		}
	}

	t.Run("git_loose_ref_and_guillemet_name", func(t *testing.T) {
		root := t.TempDir()
		proj := filepath.Join(root, "proj")
		donor := filepath.Join(root, "donor")
		donorRootLib := filepath.Join(donor, ".lake", "build", "lib", "lean")
		donorTransLib := filepath.Join(donor, ".lake", "packages", "trans", ".lake", "build", "lib", "lean")
		if err := os.MkdirAll(proj, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.MkdirAll(donorRootLib, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.MkdirAll(donorTransLib, 0o755); err != nil {
			t.Fatal(err)
		}
		mustWriteFile(t, filepath.Join(donor, ".git", "HEAD"), "ref: refs/heads/main\n")
		mustWriteFile(t, filepath.Join(donor, ".git", "refs", "heads", "main"), revA+"\n")

		res := resolvePackageSearchDirs(donorPackageSources{
			projRoot: proj,
			wtManifest: makeWTManifest(manifestPackage{
				Name: "my-dep", Type: "git", URL: "https://example.invalid/my-dep", Rev: revA,
			}),
			donorRoot: donor,
			donorManifest: &manifestInfo{
				Name:        "\u00abmy-dep\u00bb",
				PackagesDir: ".lake/packages",
				Packages: []manifestPackage{
					{Name: "trans", Type: "git", URL: "https://example.invalid/trans", Rev: revTrans},
				},
			},
		})
		if len(res.missing) != 0 {
			t.Fatalf("expected no missing packages, got %v", res.missing)
		}
		if !hasDir(res.searchDirs, donorRootLib) {
			t.Fatalf("expected donor root lib %s in searchDirs %v", donorRootLib, res.searchDirs)
		}
		if !hasDir(res.searchDirs, donorTransLib) {
			t.Fatalf("expected donor transitive lib %s in searchDirs %v", donorTransLib, res.searchDirs)
		}
		if res.allManifestRevsMatch {
			t.Fatal("expected allManifestRevsMatch=false when donor is a dependency root package")
		}
	})

	t.Run("git_detached_head", func(t *testing.T) {
		root := t.TempDir()
		proj := filepath.Join(root, "proj")
		donor := filepath.Join(root, "donor")
		donorRootLib := filepath.Join(donor, ".lake", "build", "lib", "lean")
		_ = os.MkdirAll(proj, 0o755)
		_ = os.MkdirAll(donorRootLib, 0o755)
		mustWriteFile(t, filepath.Join(donor, ".git", "HEAD"), strings.ToUpper(revA)+"\n")

		res := resolvePackageSearchDirs(donorPackageSources{
			projRoot: proj,
			wtManifest: &manifestInfo{
				Name:        "downstream",
				PackagesDir: ".lake/packages",
				Packages:    []manifestPackage{{Name: "my-dep", Type: "git", Rev: revA}},
			},
			donorRoot:     donor,
			donorManifest: &manifestInfo{Name: "my-dep", PackagesDir: ".lake/packages"},
		})
		if len(res.missing) != 0 || !hasDir(res.searchDirs, donorRootLib) {
			t.Fatalf("expected detached HEAD match, got searchDirs=%v missing=%v", res.searchDirs, res.missing)
		}
	})

	t.Run("git_linked_worktree_packed_refs", func(t *testing.T) {
		root := t.TempDir()
		proj := filepath.Join(root, "proj")
		commonGit := filepath.Join(root, "primary", ".git")
		wtGit := filepath.Join(commonGit, "worktrees", "donor-wt")
		donor := filepath.Join(root, "donor-wt")
		donorRootLib := filepath.Join(donor, ".lake", "build", "lib", "lean")
		_ = os.MkdirAll(proj, 0o755)
		_ = os.MkdirAll(donorRootLib, 0o755)
		mustWriteFile(t, filepath.Join(donor, ".git"), "gitdir: "+wtGit+"\n")
		mustWriteFile(t, filepath.Join(wtGit, "commondir"), "../..\n")
		mustWriteFile(t, filepath.Join(wtGit, "HEAD"), "ref: refs/heads/release\n")
		mustWriteFile(t, filepath.Join(commonGit, "packed-refs"), "# pack-refs\n"+revA+" refs/heads/release\n")

		res := resolvePackageSearchDirs(donorPackageSources{
			projRoot: proj,
			wtManifest: &manifestInfo{
				Name:        "downstream",
				PackagesDir: ".lake/packages",
				Packages:    []manifestPackage{{Name: "my-dep", Type: "git", Rev: revA}},
			},
			donorRoot:     donor,
			donorManifest: &manifestInfo{Name: "\u00abmy-dep\u00bb", PackagesDir: ".lake/packages"},
		})
		if len(res.missing) != 0 || !hasDir(res.searchDirs, donorRootLib) {
			t.Fatalf("expected linked worktree packed-refs match, got searchDirs=%v missing=%v", res.searchDirs, res.missing)
		}
	})

	t.Run("git_rev_and_name_mismatch_fail_closed", func(t *testing.T) {
		root := t.TempDir()
		proj := filepath.Join(root, "proj")
		donor := filepath.Join(root, "donor")
		donorRootLib := filepath.Join(donor, ".lake", "build", "lib", "lean")
		_ = os.MkdirAll(proj, 0o755)
		_ = os.MkdirAll(donorRootLib, 0o755)
		mustWriteFile(t, filepath.Join(donor, ".git", "HEAD"), revB+"\n")

		resRev := resolvePackageSearchDirs(donorPackageSources{
			projRoot: proj,
			wtManifest: &manifestInfo{
				Name:        "downstream",
				PackagesDir: ".lake/packages",
				Packages:    []manifestPackage{{Name: "my-dep", Type: "git", Rev: revA}},
			},
			donorRoot:     donor,
			donorManifest: &manifestInfo{Name: "my-dep", PackagesDir: ".lake/packages"},
		})
		if hasDir(resRev.searchDirs, donorRootLib) || len(resRev.missing) != 1 || resRev.missing[0] != "my-dep" {
			t.Fatalf("expected rev mismatch to fail closed, got searchDirs=%v missing=%v", resRev.searchDirs, resRev.missing)
		}

		mustWriteFile(t, filepath.Join(donor, ".git", "HEAD"), revA+"\n")
		resName := resolvePackageSearchDirs(donorPackageSources{
			projRoot: proj,
			wtManifest: &manifestInfo{
				Name:        "downstream",
				PackagesDir: ".lake/packages",
				Packages:    []manifestPackage{{Name: "my-dep", Type: "git", Rev: revA}},
			},
			donorRoot:     donor,
			donorManifest: &manifestInfo{Name: "other-dep", PackagesDir: ".lake/packages"},
		})
		if hasDir(resName.searchDirs, donorRootLib) || len(resName.missing) != 1 || resName.missing[0] != "my-dep" {
			t.Fatalf("expected name mismatch to fail closed, got searchDirs=%v missing=%v", resName.searchDirs, resName.missing)
		}
	})

	t.Run("git_subdir_and_declarative_fallback", func(t *testing.T) {
		root := t.TempDir()
		proj := filepath.Join(root, "proj")
		donor := filepath.Join(root, "donor")
		subLib := filepath.Join(donor, "subpkg", ".lake", "build", "lib", "lean")
		_ = os.MkdirAll(proj, 0o755)
		_ = os.MkdirAll(subLib, 0o755)
		mustWriteFile(t, filepath.Join(donor, ".git", "HEAD"), revA+"\n")
		mustWriteFile(t, filepath.Join(donor, "subpkg", "lakefile.toml"), "name = \"sub-dep\"\n[[lean_lib]]\nname = \"SubDep\"\n")

		resOK := resolvePackageSearchDirs(donorPackageSources{
			projRoot: proj,
			wtManifest: &manifestInfo{
				Name:        "downstream",
				PackagesDir: ".lake/packages",
				Packages:    []manifestPackage{{Name: "sub-dep", Type: "git", Rev: revA, SubDir: "subpkg"}},
			},
			donorRoot: donor,
		})
		if len(resOK.missing) != 0 || !hasDir(resOK.searchDirs, subLib) {
			t.Fatalf("expected subDir declarative match, got searchDirs=%v missing=%v", resOK.searchDirs, resOK.missing)
		}

		resEscape := resolvePackageSearchDirs(donorPackageSources{
			projRoot: proj,
			wtManifest: &manifestInfo{
				Name:        "downstream",
				PackagesDir: ".lake/packages",
				Packages:    []manifestPackage{{Name: "sub-dep", Type: "git", Rev: revA, SubDir: "../escape"}},
			},
			donorRoot: donor,
		})
		if len(resEscape.searchDirs) != 0 || len(resEscape.missing) != 1 {
			t.Fatalf("expected subDir traversal to fail closed, got searchDirs=%v missing=%v", resEscape.searchDirs, resEscape.missing)
		}
	})

	t.Run("path_copy_dep_match_and_mismatch", func(t *testing.T) {
		root := t.TempDir()
		proj := filepath.Join(root, "proj")
		donor := filepath.Join(root, "my-dep")
		donorRootLib := filepath.Join(donor, ".lake", "build", "lib", "lean")
		_ = os.MkdirAll(proj, 0o755)
		_ = os.MkdirAll(donorRootLib, 0o755)

		resOK := resolvePackageSearchDirs(donorPackageSources{
			projRoot: proj,
			wtManifest: &manifestInfo{
				Name:        "downstream",
				PackagesDir: ".lake/packages",
				Packages:    []manifestPackage{{Name: "my-dep", Type: "path", Dir: "../my-dep", Copy: true}},
			},
			donorRoot:     donor,
			donorManifest: &manifestInfo{Name: "\u00abmy-dep\u00bb", PackagesDir: ".lake/packages"},
		})
		if len(resOK.missing) != 0 || !hasDir(resOK.searchDirs, donorRootLib) {
			t.Fatalf("expected path copy dep match, got searchDirs=%v missing=%v", resOK.searchDirs, resOK.missing)
		}

		resBad := resolvePackageSearchDirs(donorPackageSources{
			projRoot: proj,
			wtManifest: &manifestInfo{
				Name:        "downstream",
				PackagesDir: ".lake/packages",
				Packages:    []manifestPackage{{Name: "my-dep", Type: "path", Dir: "../other-dir", Copy: true}},
			},
			donorRoot:     donor,
			donorManifest: &manifestInfo{Name: "\u00abmy-dep\u00bb", PackagesDir: ".lake/packages"},
		})
		if hasDir(resBad.searchDirs, donorRootLib) || len(resBad.missing) != 1 {
			t.Fatalf("expected mismatched path dep to fail closed, got searchDirs=%v missing=%v", resBad.searchDirs, resBad.missing)
		}
	})

	t.Run("discover_project_shared_deps_donor_root_package", func(t *testing.T) {
		tcID := installedTestToolchainID(t)
		cacheRoot := t.TempDir()
		root := t.TempDir()
		donor := filepath.Join(root, "dep-donor")
		wt := filepath.Join(root, "downstream")

		mustWriteFile(t, filepath.Join(donor, "lean-toolchain"), tcID+"\n")
		mustWriteFile(t, filepath.Join(donor, "lakefile.toml"), "name = \"dep-donor\"\n[[lean_lib]]\nname = \"DepDonor\"\n")
		mustWriteFile(t, filepath.Join(donor, "lake-manifest.json"), `{
  "version": "1.2.0",
  "name": "\u00abdep-donor\u00bb",
  "lakeDir": ".lake",
  "packagesDir": ".lake/packages",
  "packages": []
}`)
		mustWriteFile(t, filepath.Join(donor, ".git", "HEAD"), revA+"\n")
		donorRootLib := filepath.Join(donor, ".lake", "build", "lib", "lean")
		if err := os.MkdirAll(donorRootLib, 0o755); err != nil {
			t.Fatal(err)
		}

		mustWriteFile(t, filepath.Join(wt, "lean-toolchain"), tcID+"\n")
		mustWriteFile(t, filepath.Join(wt, "lakefile.toml"), "name = \"downstream\"\n[[lean_lib]]\nname = \"Downstream\"\n")
		mustWriteFile(t, filepath.Join(wt, "lake-manifest.json"), `{
  "version": "1.2.0",
  "name": "downstream",
  "lakeDir": ".lake",
  "packagesDir": ".lake/packages",
  "packages": [
    {"name": "dep-donor", "type": "git", "url": "https://example.invalid/dep-donor", "rev": "`+revA+`"}
  ]
}`)

		layout, err := discoverProject(context.Background(), cacheRoot, wt, donor)
		if err != nil {
			t.Fatalf("DiscoverProject: %v", err)
		}
		realDonorLib, err := filepath.EvalSymlinks(donorRootLib)
		if err != nil {
			realDonorLib = donorRootLib
		}
		if len(layout.MissingPackages) != 0 {
			t.Fatalf("expected no missing packages, got %v", layout.MissingPackages)
		}
		if !hasDir(layout.PackageSearchDirs, realDonorLib) {
			t.Fatalf("expected %s in PackageSearchDirs %v", realDonorLib, layout.PackageSearchDirs)
		}
		if layout.DonorLocalBuildDir != "" {
			t.Fatalf("expected empty DonorLocalBuildDir for dependency root donor, got %q", layout.DonorLocalBuildDir)
		}
	})

	t.Run("git_reftable_storage_fallback", func(t *testing.T) {
		if _, err := exec.LookPath("git"); err != nil {
			t.Skip("git binary not in PATH")
		}
		root := t.TempDir()
		proj := filepath.Join(root, "proj")
		donor := filepath.Join(root, "reftable-donor")
		donorRootLib := filepath.Join(donor, ".lake", "build", "lib", "lean")
		_ = os.MkdirAll(proj, 0o755)
		_ = os.MkdirAll(donorRootLib, 0o755)

		initCmd := exec.Command("git", "init", "--ref-format=reftable", donor)
		if out, err := initCmd.CombinedOutput(); err != nil {
			t.Skipf("git does not support --ref-format=reftable: %v (%s)", err, strings.TrimSpace(string(out)))
		}
		mustWriteFile(t, filepath.Join(donor, "README.md"), "reftable donor\n")
		for _, args := range [][]string{
			{"-C", donor, "add", "README.md"},
			{"-C", donor, "-c", "user.name=Test", "-c", "user.email=test@example.invalid", "commit", "-m", "init"},
		} {
			if out, err := exec.Command("git", args...).CombinedOutput(); err != nil {
				t.Fatalf("git %v failed: %v (%s)", args, err, string(out))
			}
		}
		revOut, err := exec.Command("git", "-C", donor, "rev-parse", "HEAD").Output()
		if err != nil {
			t.Fatalf("git rev-parse HEAD: %v", err)
		}
		actualRev := strings.TrimSpace(string(revOut))

		resOK := resolvePackageSearchDirs(donorPackageSources{
			projRoot: proj,
			wtManifest: &manifestInfo{
				Name:        "downstream",
				PackagesDir: ".lake/packages",
				Packages:    []manifestPackage{{Name: "reftable-dep", Type: "git", Rev: actualRev}},
			},
			donorRoot:     donor,
			donorManifest: &manifestInfo{Name: "\u00abreftable-dep\u00bb", PackagesDir: ".lake/packages"},
		})
		if len(resOK.missing) != 0 || !hasDir(resOK.searchDirs, donorRootLib) {
			t.Fatalf("expected reftable git donor match for rev %s, got searchDirs=%v missing=%v", actualRev, resOK.searchDirs, resOK.missing)
		}

		resMismatch := resolvePackageSearchDirs(donorPackageSources{
			projRoot: proj,
			wtManifest: &manifestInfo{
				Name:        "downstream",
				PackagesDir: ".lake/packages",
				Packages:    []manifestPackage{{Name: "reftable-dep", Type: "git", Rev: revB}},
			},
			donorRoot:     donor,
			donorManifest: &manifestInfo{Name: "\u00abreftable-dep\u00bb", PackagesDir: ".lake/packages"},
		})
		if hasDir(resMismatch.searchDirs, donorRootLib) || len(resMismatch.missing) != 1 {
			t.Fatalf("expected reftable rev mismatch to fail closed, got searchDirs=%v missing=%v", resMismatch.searchDirs, resMismatch.missing)
		}
	})
}
