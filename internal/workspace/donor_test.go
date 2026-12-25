package workspace

import (
	"bytes"
	"context"
	"crypto/sha256"
	"fmt"
	"os"
	"path/filepath"
	"slices"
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
	tcID := mockTestToolchain(t)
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
	tcID := mockTestToolchain(t)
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
	tcID := mockTestToolchain(t)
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
	tcID := mockTestToolchain(t)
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

func TestOleanPartsMentionSorryAxStreamingBoundariesAndErrors(t *testing.T) {
	dir := t.TempDir()
	needle := []byte("sorryAx")

	if !oleanPartsMentionSorryAx(nil) {
		t.Fatal("empty parts slice must fail closed (true)")
	}

	emptyPath := filepath.Join(dir, "empty.olean")
	mustWriteFile(t, emptyPath, "")
	if oleanPartsMentionSorryAx([]string{emptyPath}) {
		t.Fatal("empty file should not mention sorryAx")
	}

	shortPath := filepath.Join(dir, "short.olean")
	mustWriteFile(t, shortPath, "sorr")
	if oleanPartsMentionSorryAx([]string{shortPath}) {
		t.Fatal("short file without needle should not mention sorryAx")
	}

	if !oleanPartsMentionSorryAx([]string{filepath.Join(dir, "missing.olean")}) {
		t.Fatal("missing file must fail closed (true)")
	}
	if !oleanPartsMentionSorryAx([]string{dir}) {
		t.Fatal("directory path must fail closed (true)")
	}
	if os.Geteuid() != 0 {
		unreadable := filepath.Join(dir, "unreadable.olean")
		mustWriteFile(t, unreadable, "clean")
		if err := os.Chmod(unreadable, 0o000); err != nil {
			t.Fatal(err)
		}
		defer func() { _ = os.Chmod(unreadable, 0o600) }()
		if !oleanPartsMentionSorryAx([]string{unreadable}) {
			t.Fatal("unreadable file must fail closed (true)")
		}
	}

	// Test every split offset (1..6) across the 64 KiB + overlap chunk boundary.
	const chunkLen = 64*1024 + len("sorryAx") - 1
	for _, boundary := range []int{64 * 1024, chunkLen} {
		for split := 1; split < len(needle); split++ {
			buf := bytes.Repeat([]byte{'X'}, boundary+256)
			copy(buf[boundary-split:], needle)
			p := filepath.Join(dir, fmt.Sprintf("split_%d_%d.olean", boundary, split))
			if err := os.WriteFile(p, buf, 0o644); err != nil {
				t.Fatal(err)
			}
			if !oleanPartsMentionSorryAx([]string{p}) {
				t.Fatalf("failed to detect sorryAx split %d/%d across boundary %d", split, len(needle)-split, boundary)
			}
		}
	}

	// Clean multi-chunk file + second part with sorryAx at end.
	cleanBig := filepath.Join(dir, "clean_big.olean")
	if err := os.WriteFile(cleanBig, bytes.Repeat([]byte{'Z'}, 192*1024), 0o644); err != nil {
		t.Fatal(err)
	}
	if oleanPartsMentionSorryAx([]string{cleanBig}) {
		t.Fatal("clean multi-chunk file should not mention sorryAx")
	}
	hitEnd := filepath.Join(dir, "hit_end.olean")
	endData := append(bytes.Repeat([]byte{'Y'}, 128*1024), needle...)
	if err := os.WriteFile(hitEnd, endData, 0o644); err != nil {
		t.Fatal(err)
	}
	if !oleanPartsMentionSorryAx([]string{cleanBig, hitEnd}) {
		t.Fatal("expected sorryAx in second part to be detected")
	}

	// Tiny scratch buffer (8 bytes -> 2-byte reads after overlap) exercises repeated carry transitions.
	tinyBuf := make([]byte, len(needle)+1)
	if !fileMentionsSorryAx(hitEnd, tinyBuf) {
		t.Fatal("fileMentionsSorryAx failed with tiny 8-byte buffer")
	}
}

func TestCASKeyAndDonorHashUnsortedAxiomsAndPrivateDeps(t *testing.T) {
	var tcDigest Hash256
	tcDigest[0] = 7
	resolved := map[string]ResolvedModuleArtifact{
		"Demo.A": {OleanExportHash: "pubA", PrivateExportHash: "privA", AxiomDigest: "axA", ModuleAutomationHash: "autoA"},
		"Demo.B": {OleanExportHash: "pubB", PrivateExportHash: "privB", AxiomDigest: "axB", ModuleAutomationHash: "autoB"},
		"Demo.C": {OleanExportHash: "pubC", PrivateExportHash: "", AxiomDigest: "axC", ModuleAutomationHash: "autoC"},
	}

	pmSorted := PlannedModule{
		Module: "Demo.Target",
		Header: ParsedHeader{
			IsModule: true,
			Imports: []ImportSpec{
				{Module: "Demo.A", IsExported: true},
				{Module: "Demo.B", ImportAll: true},
				{Module: "Demo.C", IsMeta: true},
			},
		},
		HeaderRootStatus:    HeaderRootListed,
		SourceHash:          Hash256(sha256.Sum256([]byte("src"))),
		OptsHash:            Hash256(sha256.Sum256([]byte("opts"))),
		TransitiveDeps:      []string{"Demo.A", "Demo.B", "Demo.C"},
		PrivateExportDeps:   map[string]bool{"Demo.B": true},
		InspectsAxioms:      true,
		TrackedInputsDigest: strings.Repeat("t", 5000),
	}
	unsortedDeps := []string{"Demo.C", "Demo.A", "Demo.B"}
	unsortedImps := []ImportSpec{
		{Module: "Demo.C", IsMeta: true},
		{Module: "Demo.A", IsExported: true},
		{Module: "Demo.B", ImportAll: true},
	}
	pmUnsorted := pmSorted
	pmUnsorted.TransitiveDeps = slices.Clone(unsortedDeps)
	pmUnsorted.Header.Imports = slices.Clone(unsortedImps)

	kSorted := ComputeModuleCASKeyForModule(tcDigest, "demo", pmSorted, resolved)
	kUnsorted := ComputeModuleCASKeyForModule(tcDigest, "demo", pmUnsorted, resolved)
	if kSorted != kUnsorted {
		t.Fatalf("unsorted TransitiveDeps/Imports changed CAS key: %s vs %s", kSorted, kUnsorted)
	}
	if !slices.Equal(pmUnsorted.TransitiveDeps, unsortedDeps) {
		t.Fatalf("ComputeModuleCASKeyForModule mutated caller TransitiveDeps: %v", pmUnsorted.TransitiveDeps)
	}
	if !slices.Equal(pmUnsorted.Header.Imports, unsortedImps) {
		t.Fatalf("ComputeModuleCASKeyForModule mutated caller Header.Imports: %v", pmUnsorted.Header.Imports)
	}

	// Changing AxiomDigest must change key when InspectsAxioms is true.
	resolvedAx := map[string]ResolvedModuleArtifact{
		"Demo.A": resolved["Demo.A"],
		"Demo.B": resolved["Demo.B"],
		"Demo.C": {OleanExportHash: "pubC", PrivateExportHash: "", AxiomDigest: "axC-changed", ModuleAutomationHash: "autoC"},
	}
	if ComputeModuleCASKeyForModule(tcDigest, "demo", pmSorted, resolvedAx) == kSorted {
		t.Fatal("expected AxiomDigest change to invalidate CAS key when InspectsAxioms=true")
	}

	// Changing PrivateExportHash of a PrivateExportDeps member must change both CAS key and donor hash.
	dir := t.TempDir()
	oPart := filepath.Join(dir, "Target.olean")
	mustWriteFile(t, oPart, "olean")
	exp1, auto1, err := hashDonorExportedOlean(&pmSorted, []string{oPart}, nil, resolved)
	if err != nil {
		t.Fatalf("hashDonorExportedOlean: %v", err)
	}
	resolvedPriv := map[string]ResolvedModuleArtifact{
		"Demo.A": resolved["Demo.A"],
		"Demo.B": {OleanExportHash: "pubB", PrivateExportHash: "privB-changed", AxiomDigest: "axB", ModuleAutomationHash: "autoB"},
		"Demo.C": resolved["Demo.C"],
	}
	if ComputeModuleCASKeyForModule(tcDigest, "demo", pmSorted, resolvedPriv) == kSorted {
		t.Fatal("expected PrivateExportHash change to invalidate CAS key for PrivateExportDeps member")
	}
	exp2, auto2, err := hashDonorExportedOlean(&pmSorted, []string{oPart}, nil, resolvedPriv)
	if err != nil {
		t.Fatalf("hashDonorExportedOlean priv changed: %v", err)
	}
	if exp1 == exp2 || auto1 == auto2 {
		t.Fatal("expected PrivateExportHash change to invalidate donor export/auto hashes")
	}
}
