package workspace

import (
	"bytes"
	"context"
	"crypto/sha256"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/lakefile"
	"github.com/orbitingflea/lean-fast/internal/leanlex"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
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

type countingDigestCache struct {
	mu           sync.Mutex
	prefetchDirs []string
}

func (c *countingDigestCache) PrefetchDir(dir string) {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.prefetchDirs = append(c.prefetchDirs, filepath.Clean(dir))
}

func (c *countingDigestCache) PrefetchPaths([]string) {}

func (c *countingDigestCache) LookupDigest(string, fsutil.StrictFileStamp) (fsutil.Hash256, bool) {
	return fsutil.Hash256{}, false
}

func (c *countingDigestCache) StoreDigest(string, fsutil.StrictFileStamp, fsutil.Hash256) {}

func (c *countingDigestCache) prefetchCount(dir string) int {
	c.mu.Lock()
	defer c.mu.Unlock()
	want := filepath.Clean(dir)
	n := 0
	for _, d := range c.prefetchDirs {
		if d == want {
			n++
		}
	}
	return n
}

func writeMockToolchainAt(t *testing.T, sysDir, initContent string) {
	t.Helper()
	for _, b := range []string{"lean", "leanc", "lake"} {
		p := filepath.Join(sysDir, "bin", b)
		mustWriteFile(t, p, "#!/bin/sh\nexit 0\n")
		if err := os.Chmod(p, 0o755); err != nil {
			t.Fatalf("chmod %s: %v", p, err)
		}
	}
	mustWriteFile(t, filepath.Join(sysDir, "lib", "lean", "Init.olean"), initContent)
}

func saveTestCASArtifact(t *testing.T, cacheRoot string, layout *ProjectLayout, pm PlannedModule, resolved map[string]ResolvedModuleArtifact) {
	t.Helper()
	casKey := ComputeModuleCASKeyForModule(layout.Toolchain.Digest, layout.PackageName, pm, resolved)
	casLib := ModuleCASOverlayLib(cacheRoot, casKey)
	base := ModuleArtifactBase(string(casLib), pm.Module)
	for _, ext := range []string{"", ".server", ".private"} {
		mustWriteFile(t, base+ext, "cas-olean"+ext)
	}
	upExpDigest, _ := ComputeUpstreamExportsDigest(pm, resolved)
	err := SaveFastModuleMeta(casLib, FastModuleMeta{
		Module:                pm.Module,
		IsModule:              pm.Header.IsModule,
		HeaderPrelude:         pm.Header.Prelude,
		DirectImports:         pm.Header.Imports,
		HeaderRootStatus:      pm.HeaderRootStatus,
		HeaderRootHash:        pm.HeaderRootHash,
		WroteIR:               pm.NeedsRuntimeIR,
		BackendCompiled:       true,
		SourceHash:            pm.SourceHash.Hex(),
		SemanticOptsHash:      pm.OptsHash.Hex(),
		UpstreamExportsDigest: upExpDigest,
		OleanExportHash:       "exp-" + pm.Module,
		PrivateExportHash:     "exp-" + pm.Module,
		ModuleAutomationHash:  "auto-" + pm.Module,
		AxiomDigest:           "ax-" + pm.Module,
		OleanParts:            []string{base, base + ".server", base + ".private"},
	})
	if err != nil {
		t.Fatalf("SaveFastModuleMeta(%s): %v", pm.Module, err)
	}
}

func TestLazyDonorInitTriggersAndEvalFailureCaching(t *testing.T) {
	tcID := mockTestToolchain(t)
	ctx := context.Background()

	origToml := "name = \"demo\"\n[[lean_lib]]\nname = \"Demo\"\n"
	dynamicDonorLakefile := "import Lake\nopen Lake DSL\ndef dynamicName := \"demo\"\npackage dynamicName\nlean_lib Demo\n"
	baseSrc := "module\npublic def baseVal : Nat := 1\n"
	clientSrc := "module\npublic import Demo.Base\npublic def clientVal : Nat := baseVal\n"

	cacheRoot, donor, wt := setupUnit2DonorAndWorktree(t, tcID, origToml, baseSrc, clientSrc)
	mustWriteFile(t, filepath.Join(donor, "lakefile.lean"), dynamicDonorLakefile)
	mustWriteFile(t, filepath.Join(donor, "Demo", "Leaf.lean"), "module\npublic def leafVal : Nat := 1\n")
	mustWriteFile(t, filepath.Join(wt, "Demo", "Leaf.lean"), "module\npublic def leafVal : Nat := 2\n")
	mustWriteFile(t, filepath.Join(donor, "Demo", "ModB.lean"), "module\npublic def modBVal : Nat := 10\n")
	mustWriteFile(t, filepath.Join(wt, "Demo", "ModB.lean"), "module\npublic def modBVal : Nat := 10\n")
	artTime := time.Now().Add(-5 * time.Second)
	for _, p := range []struct {
		path string
		body string
	}{
		{filepath.Join(donor, ".lake", "build", "lib", "lean", "Demo", "ModB.olean"), "fake-modb-olean"},
		{filepath.Join(donor, ".lake", "build", "lib", "lean", "Demo", "ModB.olean.server"), "fake-modb-server"},
		{filepath.Join(donor, ".lake", "build", "lib", "lean", "Demo", "ModB.olean.private"), "fake-modb-private"},
		{filepath.Join(donor, ".lake", "build", "lib", "lean", "Demo", "ModB.trace"), `{"schemaVersion":"2025-09-10","synthetic":false,"outputs":{"m":true},"log":[]}`},
	} {
		mustWriteFile(t, p.path, p.body)
		_ = os.Chtimes(p.path, artTime, artTime)
	}

	evalErr := errors.New("simulated donor lakefile eval failure")
	newCountingHooks := func(calls *int) *lakefile.EvalHooks {
		return &lakefile.EvalHooks{
			AcquireSlot: func(context.Context) (func(), error) {
				*calls++
				return nil, evalErr
			},
		}
	}

	t.Run("edited_file_skips_donor_init", func(t *testing.T) {
		var evalCalls int
		plan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
			WorktreeDir: wt,
			Targets:     []string{filepath.Join(wt, "Demo", "Leaf.lean")},
			EvalHooks:   newCountingHooks(&evalCalls),
		})
		if err != nil {
			t.Fatalf("PlanCheck edited file: %v", err)
		}
		if pm := planModuleByName(t, plan, "Demo.Leaf"); pm.InitialPlan != PlanElaborate {
			t.Fatalf("expected PlanElaborate for edited Demo.Leaf, got %v", pm.InitialPlan)
		}
		if evalCalls != 0 {
			t.Fatalf("expected 0 donor eval calls for edited file, got %d", evalCalls)
		}
	})

	t.Run("eval_failure_runs_once_and_caches_disabled", func(t *testing.T) {
		var evalCalls int
		plan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
			WorktreeDir: wt,
			Targets: []string{
				filepath.Join(wt, "Demo", "Base.lean"),
				filepath.Join(wt, "Demo", "ModB.lean"),
			},
			EvalHooks: newCountingHooks(&evalCalls),
		})
		if err != nil {
			t.Fatalf("PlanCheck eval failure: %v", err)
		}
		for _, mod := range []string{"Demo.Base", "Demo.ModB"} {
			if pm := planModuleByName(t, plan, mod); pm.InitialPlan != PlanElaborate {
				t.Fatalf("expected PlanElaborate for %s after donor eval failure, got %v", mod, pm.InitialPlan)
			}
		}
		if evalCalls != 1 {
			t.Fatalf("expected donor eval to run exactly once and retain Disabled result, got %d calls", evalCalls)
		}
	})

	t.Run("cas_hit_and_non_donor_dep_skip_donor_init", func(t *testing.T) {
		seedPlan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
			WorktreeDir: wt,
			Targets:     []string{filepath.Join(wt, "Demo", "Client.lean")},
			NoCache:     true,
		})
		if err != nil {
			t.Fatalf("seed PlanCheck: %v", err)
		}
		basePM := planModuleByName(t, seedPlan, "Demo.Base")
		saveTestCASArtifact(t, cacheRoot, seedPlan.Layout, basePM, nil)

		var evalCalls int
		planNonDonorDep, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
			WorktreeDir: wt,
			Targets:     []string{filepath.Join(wt, "Demo", "Client.lean")},
			EvalHooks:   newCountingHooks(&evalCalls),
		})
		if err != nil {
			t.Fatalf("PlanCheck non-donor dep: %v", err)
		}
		if pm := planModuleByName(t, planNonDonorDep, "Demo.Base"); pm.InitialPlan != PlanSkipOverlay {
			t.Fatalf("expected Demo.Base PlanSkipOverlay, got %v", pm.InitialPlan)
		}
		if pm := planModuleByName(t, planNonDonorDep, "Demo.Client"); pm.InitialPlan != PlanElaborate {
			t.Fatalf("expected Demo.Client PlanElaborate, got %v", pm.InitialPlan)
		}
		if evalCalls != 0 {
			t.Fatalf("expected 0 donor eval calls when dep is CAS hit (allDepsDonor=false), got %d", evalCalls)
		}

		clientPM := planModuleByName(t, planNonDonorDep, "Demo.Client")
		baseHit := planModuleByName(t, planNonDonorDep, "Demo.Base")
		saveTestCASArtifact(t, cacheRoot, planNonDonorDep.Layout, clientPM, map[string]ResolvedModuleArtifact{
			"Demo.Base": *baseHit.PreResolved,
		})

		evalCalls = 0
		planAllCAS, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
			WorktreeDir: wt,
			Targets:     []string{filepath.Join(wt, "Demo", "Client.lean")},
			EvalHooks:   newCountingHooks(&evalCalls),
		})
		if err != nil {
			t.Fatalf("PlanCheck all CAS hits: %v", err)
		}
		if pm := planModuleByName(t, planAllCAS, "Demo.Client"); pm.InitialPlan != PlanSkipOverlay {
			t.Fatalf("expected Demo.Client PlanSkipOverlay on CAS hit, got %v", pm.InitialPlan)
		}
		if evalCalls != 0 {
			t.Fatalf("expected 0 donor eval calls on full CAS hit, got %d", evalCalls)
		}
	})
}

func TestDonorToolchainDigestReuseAndMismatch(t *testing.T) {
	ctx := context.Background()
	origToml := "name = \"demo\"\n[[lean_lib]]\nname = \"Demo\"\n"
	baseSrc := "module\npublic def baseVal : Nat := 1\n"
	clientSrc := "module\npublic import Demo.Base\npublic def clientVal : Nat := baseVal + 1\n"

	t.Run("same_raw_id_and_resolved_root_reuses_digest", func(t *testing.T) {
		tcID := mockTestToolchain(t)
		cacheRoot, _, wt := setupUnit2DonorAndWorktree(t, tcID, origToml, baseSrc, clientSrc)
		spy := &countingDigestCache{}

		plan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
			WorktreeDir: wt,
			Targets:     []string{filepath.Join(wt, "Demo", "Client.lean")},
			DigestCache: spy,
		})
		if err != nil {
			t.Fatalf("PlanCheck: %v", err)
		}
		if pm := planModuleByName(t, plan, "Demo.Base"); pm.InitialPlan != PlanLinkDonor {
			t.Fatalf("expected Demo.Base PlanLinkDonor, got %v", pm.InitialPlan)
		}
		if got := spy.prefetchCount(string(plan.Layout.Toolchain.Sysroot)); got != 1 {
			t.Fatalf("expected toolchain sysroot to be hashed once and reused for donor, got %d PrefetchDir calls", got)
		}
	})

	t.Run("different_donor_raw_toolchain_id_recomputes_and_disables", func(t *testing.T) {
		fakeElan := t.TempDir()
		const tcIDA = "leanprover/lean4:v4.99.0-mock-a"
		const tcIDB = "leanprover/lean4:v4.99.0-mock-b"
		sysA := filepath.Join(fakeElan, "toolchains", toolchain.SanitizeToolchainID(tcIDA))
		sysB := filepath.Join(fakeElan, "toolchains", toolchain.SanitizeToolchainID(tcIDB))
		writeMockToolchainAt(t, sysA, "mock-init-a")
		writeMockToolchainAt(t, sysB, "mock-init-b")
		t.Setenv("ELAN_HOME", fakeElan)

		cacheRoot, donor, wt := setupUnit2DonorAndWorktree(t, tcIDA, origToml, baseSrc, clientSrc)
		layout, err := discoverProject(ctx, cacheRoot, wt, "")
		if err != nil {
			t.Fatalf("discoverProject: %v", err)
		}
		mustWriteFile(t, filepath.Join(donor, "lean-toolchain"), tcIDB+"\n")
		spy := &countingDigestCache{}

		donorCtx := buildDonorContext(ctx, layout, CheckPlanInput{
			WorktreeDir: wt,
			DigestCache: spy,
		})
		if donorCtx == nil || !donorCtx.Disabled {
			t.Fatalf("expected donor with different raw toolchain ID to be Disabled, got %+v", donorCtx)
		}
		realSysB := mustEvalSymlinks(t, sysB)
		if spy.prefetchCount(realSysB) != 1 {
			t.Fatalf("expected toolchain.Resolve to run for donor's different toolchain %s, got %d PrefetchDir calls", realSysB, spy.prefetchCount(realSysB))
		}
	})

	t.Run("plancheck_donor_project_root_different_toolchain_disables", func(t *testing.T) {
		fakeElan := t.TempDir()
		const tcIDA = "leanprover/lean4:v4.99.0-mock-a"
		const tcIDB = "leanprover/lean4:v4.99.0-mock-b"
		writeMockToolchainAt(t, filepath.Join(fakeElan, "toolchains", toolchain.SanitizeToolchainID(tcIDA)), "mock-init-a")
		writeMockToolchainAt(t, filepath.Join(fakeElan, "toolchains", toolchain.SanitizeToolchainID(tcIDB)), "mock-init-b")
		t.Setenv("ELAN_HOME", fakeElan)

		cacheRoot := t.TempDir()
		root := t.TempDir()
		donorParent := filepath.Join(root, "donor-parent")
		donorSub := filepath.Join(donorParent, "sub")
		wt := filepath.Join(root, "wt")
		cfgTime := time.Now().Add(-30 * time.Second)
		artTime := time.Now().Add(-10 * time.Second)

		mustWriteFile(t, filepath.Join(donorParent, "lean-toolchain"), tcIDB+"\n")
		mustWriteFile(t, filepath.Join(donorParent, "lakefile.toml"), origToml)
		mustWriteFile(t, filepath.Join(donorSub, "lean-toolchain"), tcIDA+"\n")
		mustWriteFile(t, filepath.Join(donorSub, "Demo", "Base.lean"), baseSrc)
		_ = os.Chtimes(filepath.Join(donorSub, "Demo", "Base.lean"), cfgTime, cfgTime)
		baseLib := filepath.Join(donorSub, ".lake", "build", "lib", "lean", "Demo")
		for _, p := range []struct {
			path string
			body string
		}{
			{filepath.Join(baseLib, "Base.olean"), "fake-base-olean"},
			{filepath.Join(baseLib, "Base.olean.server"), "fake-base-server"},
			{filepath.Join(baseLib, "Base.olean.private"), "fake-base-private"},
			{filepath.Join(baseLib, "Base.trace"), `{"schemaVersion":"2025-09-10","synthetic":false,"outputs":{"m":true},"log":[]}`},
		} {
			mustWriteFile(t, p.path, p.body)
			_ = os.Chtimes(p.path, artTime, artTime)
		}

		mustWriteFile(t, filepath.Join(wt, "lean-toolchain"), tcIDA+"\n")
		mustWriteFile(t, filepath.Join(wt, "lakefile.toml"), origToml)
		mustWriteFile(t, filepath.Join(wt, "Demo", "Base.lean"), baseSrc)
		writeTestDonorRecord(t, cacheRoot, wt, donorSub)

		plan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
			WorktreeDir: wt,
			Targets:     []string{filepath.Join(wt, "Demo", "Base.lean")},
		})
		if err != nil {
			t.Fatalf("PlanCheck: %v", err)
		}
		if pm := planModuleByName(t, plan, "Demo.Base"); pm.InitialPlan != PlanElaborate {
			t.Fatalf("expected PlanElaborate when donor project root resolves different toolchain, got %v", pm.InitialPlan)
		}
	})

	t.Run("same_raw_id_repointed_symlink_root_does_not_reuse_digest", func(t *testing.T) {
		fakeElan := t.TempDir()
		const tcID = "leanprover/lean4:v4.99.0-mock-symlink"
		realRootA := filepath.Join(t.TempDir(), "tc-real-a")
		realRootB := filepath.Join(t.TempDir(), "tc-real-b")
		writeMockToolchainAt(t, realRootA, "mock-init-real-a")
		writeMockToolchainAt(t, realRootB, "mock-init-real-b")

		tcLink := filepath.Join(fakeElan, "toolchains", toolchain.SanitizeToolchainID(tcID))
		if err := os.MkdirAll(filepath.Dir(tcLink), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.Symlink(realRootA, tcLink); err != nil {
			t.Fatal(err)
		}
		t.Setenv("ELAN_HOME", fakeElan)

		cacheRoot, _, wt := setupUnit2DonorAndWorktree(t, tcID, origToml, baseSrc, clientSrc)
		layout, err := discoverProject(ctx, cacheRoot, wt, "")
		if err != nil {
			t.Fatalf("discoverProject: %v", err)
		}
		spySame := &countingDigestCache{}
		if gotCtx := buildDonorContext(ctx, layout, CheckPlanInput{WorktreeDir: wt, DigestCache: spySame}); gotCtx == nil || gotCtx.Disabled {
			t.Fatalf("expected symlink pointing to same real sysroot to succeed, got %+v", gotCtx)
		}
		canonRealA := mustEvalSymlinks(t, realRootA)
		if spySame.prefetchCount(canonRealA) != 0 {
			t.Fatalf("expected symlink pointing to same real sysroot to reuse digest without hashing, got %d PrefetchDir calls", spySame.prefetchCount(canonRealA))
		}

		if err := os.Remove(tcLink); err != nil {
			t.Fatal(err)
		}
		if err := os.Symlink(realRootB, tcLink); err != nil {
			t.Fatal(err)
		}

		spy := &countingDigestCache{}
		donorCtx := buildDonorContext(ctx, layout, CheckPlanInput{
			WorktreeDir: wt,
			DigestCache: spy,
		})
		if donorCtx == nil || !donorCtx.Disabled {
			t.Fatalf("expected repointed toolchain symlink to disable donor, got %+v", donorCtx)
		}
		canonRealB := mustEvalSymlinks(t, realRootB)
		if spy.prefetchCount(canonRealB) != 1 {
			t.Fatalf("expected toolchain.Resolve to hash repointed sysroot %s, got %d PrefetchDir calls", canonRealB, spy.prefetchCount(canonRealB))
		}
	})
}

func TestDonorTransitiveFreshness(t *testing.T) {
	tcID := mockTestToolchain(t)
	ctx := context.Background()

	origToml := "name = \"demo\"\n[[lean_lib]]\nname = \"Demo\"\n"
	baseSrc := "module\nimport ExtA\npublic def baseVal : Nat := 1\n"
	midSrc := "module\npublic import Demo.Base\npublic def midVal : Nat := baseVal + 1\n"
	clientSrc := "module\npublic import Demo.Mid\npublic def clientVal : Nat := midVal + 1\n"

	cacheRoot, donor, wt := setupUnit2DonorAndWorktree(t, tcID, origToml, baseSrc, clientSrc)
	manifestJSON := `{"version":"1.1.0","name":"demo","lakeDir":".lake","packagesDir":".lake/packages","fixedToolchain":false,"packages":[{"name":"ext","type":"git","rev":"abc123"}]}`
	tCfg := time.Now().Add(-60 * time.Second)
	tExt := time.Now().Add(-50 * time.Second)
	tBase := time.Now().Add(-40 * time.Second)
	tMid := time.Now().Add(-30 * time.Second)

	for _, dir := range []string{donor, wt} {
		mustWriteFile(t, filepath.Join(dir, "lake-manifest.json"), manifestJSON)
		mustWriteFile(t, filepath.Join(dir, "Demo", "Mid.lean"), midSrc)
		for _, rel := range []string{"lean-toolchain", "lakefile.toml", "lake-manifest.json", filepath.Join("Demo", "Base.lean"), filepath.Join("Demo", "Mid.lean")} {
			_ = os.Chtimes(filepath.Join(dir, rel), tCfg, tCfg)
		}
	}

	extLib := filepath.Join(donor, ".lake", "packages", "ext", ".lake", "build", "lib", "lean")
	extA := filepath.Join(extLib, "ExtA.olean")
	extUnrelated := filepath.Join(extLib, "ExtOther.olean")
	mustWriteFile(t, extA, "fake-ext-a")
	mustWriteFile(t, extUnrelated, "fake-ext-other")
	_ = os.Chtimes(extA, tExt, tExt)
	_ = os.Chtimes(extUnrelated, tExt, tExt)

	demoLib := filepath.Join(donor, ".lake", "build", "lib", "lean", "Demo")
	baseParts := []string{"Base.olean", "Base.olean.server", "Base.olean.private", "Base.ir", "Base.ir.sig", "Base.trace"}
	midParts := []string{"Mid.olean", "Mid.olean.server", "Mid.olean.private", "Mid.ir", "Mid.ir.sig", "Mid.trace"}
	for _, name := range midParts {
		body := "fake-" + name
		if strings.HasSuffix(name, ".trace") {
			body = `{"schemaVersion":"2025-09-10","synthetic":false,"outputs":{"m":true},"log":[]}`
		}
		mustWriteFile(t, filepath.Join(demoLib, name), body)
	}
	setTimes := func(names []string, ts time.Time) {
		for _, name := range names {
			_ = os.Chtimes(filepath.Join(demoLib, name), ts, ts)
		}
	}
	setTimes(baseParts, tBase)
	setTimes(midParts, tMid)

	clientPath := filepath.Join(wt, "Demo", "Client.lean")
	planOK, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{WorktreeDir: wt, Targets: []string{clientPath}})
	if err != nil {
		t.Fatalf("baseline PlanCheck: %v", err)
	}
	if pm := planModuleByName(t, planOK, "Demo.Base"); pm.InitialPlan != PlanLinkDonor || pm.PreResolved == nil || !pm.PreResolved.DonorTraceLoaded {
		t.Fatalf("expected fresh Demo.Base PlanLinkDonor with trace, got %+v", pm)
	}
	if pm := planModuleByName(t, planOK, "Demo.Mid"); pm.InitialPlan != PlanLinkDonor || pm.PreResolved == nil || !pm.PreResolved.DonorTraceLoaded {
		t.Fatalf("expected fresh Demo.Mid PlanLinkDonor with trace, got %+v", pm)
	}

	t.Run("stale_downstream_olean_rejected_when_upstream_newer", func(t *testing.T) {
		newerBase := tMid.Add(5 * time.Second)
		setTimes(baseParts, newerBase)
		defer setTimes(baseParts, tBase)

		plan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{WorktreeDir: wt, Targets: []string{clientPath}})
		if err != nil {
			t.Fatalf("PlanCheck: %v", err)
		}
		if pm := planModuleByName(t, plan, "Demo.Base"); pm.InitialPlan != PlanLinkDonor {
			t.Fatalf("expected Demo.Base PlanLinkDonor, got %v", pm.InitialPlan)
		}
		if pm := planModuleByName(t, plan, "Demo.Mid"); pm.InitialPlan != PlanElaborate {
			t.Fatalf("expected stale Demo.Mid PlanElaborate, got %v", pm.InitialPlan)
		}
	})

	t.Run("stale_downstream_trace_rejected_when_upstream_newer", func(t *testing.T) {
		newerBase := tMid.Add(5 * time.Second)
		newerMidOlean := newerBase.Add(5 * time.Second)
		setTimes(baseParts, newerBase)
		setTimes(midParts[:len(midParts)-1], newerMidOlean)
		defer func() {
			setTimes(baseParts, tBase)
			setTimes(midParts, tMid)
		}()

		plan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{WorktreeDir: wt, Targets: []string{clientPath}})
		if err != nil {
			t.Fatalf("PlanCheck: %v", err)
		}
		pm := planModuleByName(t, plan, "Demo.Mid")
		if pm.InitialPlan != PlanLinkDonor || pm.PreResolved == nil {
			t.Fatalf("expected fresh Demo.Mid .olean to link donor, got %+v", pm)
		}
		if pm.PreResolved.DonorTraceLoaded || pm.PreResolved.DonorRemoteCacheLoaded {
			t.Fatalf("expected stale Demo.Mid .trace to be rejected, got %+v", pm.PreResolved)
		}
	})

	t.Run("touched_external_olean_rejects_stale_donor_while_unrelated_ignored", func(t *testing.T) {
		newerExt := tMid.Add(5 * time.Second)
		_ = os.Chtimes(extUnrelated, newerExt, newerExt)
		defer func() { _ = os.Chtimes(extUnrelated, tExt, tExt) }()

		planUnrelated, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{WorktreeDir: wt, Targets: []string{clientPath}})
		if err != nil {
			t.Fatalf("PlanCheck unrelated external: %v", err)
		}
		if pm := planModuleByName(t, planUnrelated, "Demo.Base"); pm.InitialPlan != PlanLinkDonor {
			t.Fatalf("unrelated external .olean should not invalidate Demo.Base, got %v", pm.InitialPlan)
		}

		_ = os.Chtimes(extA, newerExt, newerExt)
		defer func() { _ = os.Chtimes(extA, tExt, tExt) }()

		planStale, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{WorktreeDir: wt, Targets: []string{clientPath}})
		if err != nil {
			t.Fatalf("PlanCheck touched external: %v", err)
		}
		if pm := planModuleByName(t, planStale, "Demo.Base"); pm.InitialPlan != PlanElaborate {
			t.Fatalf("expected Demo.Base PlanElaborate when touched ExtA.olean is newer, got %v", pm.InitialPlan)
		}
		if pm := planModuleByName(t, planStale, "Demo.Mid"); pm.InitialPlan != PlanElaborate {
			t.Fatalf("expected Demo.Mid PlanElaborate when Demo.Base is stale, got %v", pm.InitialPlan)
		}

		newerBaseOlean := newerExt.Add(5 * time.Second)
		setTimes(baseParts[:len(baseParts)-1], newerBaseOlean)
		defer setTimes(baseParts, tBase)

		planStaleTrace, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{WorktreeDir: wt, Targets: []string{clientPath}})
		if err != nil {
			t.Fatalf("PlanCheck stale trace vs external: %v", err)
		}
		pmBase := planModuleByName(t, planStaleTrace, "Demo.Base")
		if pmBase.InitialPlan != PlanLinkDonor || pmBase.PreResolved == nil {
			t.Fatalf("expected fresh Demo.Base .olean to link donor, got %+v", pmBase)
		}
		if pmBase.PreResolved.DonorTraceLoaded || pmBase.PreResolved.DonorRemoteCacheLoaded {
			t.Fatalf("expected stale Demo.Base .trace older than ExtA.olean to be rejected, got %+v", pmBase.PreResolved)
		}

		extHash := extA + ".hash"
		mustWriteFile(t, extHash, "0123456789abcdef\n")
		defer func() { _ = os.Remove(extHash) }()
		_ = os.Chtimes(extA, tExt, tExt)
		_ = os.Chtimes(extHash, newerExt, newerExt)
		setTimes(baseParts, tBase)

		planHardlink, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{WorktreeDir: wt, Targets: []string{clientPath}})
		if err != nil {
			t.Fatalf("PlanCheck hardlinked external .hash: %v", err)
		}
		if pm := planModuleByName(t, planHardlink, "Demo.Base"); pm.InitialPlan != PlanElaborate {
			t.Fatalf("expected Demo.Base PlanElaborate when ExtA.olean.hash is newer, got %v", pm.InitialPlan)
		}
	})

	t.Run("restored_native_static_lib_hash_rejects_stale_donor_and_fallback", func(t *testing.T) {
		newerNat := tMid.Add(5 * time.Second)
		parentLib := filepath.Dir(extLib)
		natLib := filepath.Join(parentLib, "libdep.a")
		natHash := natLib + ".hash"
		mustWriteFile(t, natLib, "fake-static-lib")
		mustWriteFile(t, natHash, "0123456789abcdef\n")
		defer func() {
			_ = os.Remove(natLib)
			_ = os.Remove(natHash)
		}()
		_ = os.Chtimes(natLib, tExt, tExt)
		_ = os.Chtimes(natHash, newerNat, newerNat)

		plan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{WorktreeDir: wt, Targets: []string{clientPath}})
		if err != nil {
			t.Fatalf("PlanCheck native lib .hash: %v", err)
		}
		if pm := planModuleByName(t, plan, "Demo.Base"); pm.InitialPlan != PlanElaborate {
			t.Fatalf("expected Demo.Base PlanElaborate when libdep.a.hash is newer, got %v", pm.InitialPlan)
		}

		_, fallbackMTime, err := computePkgSearchTreeHashAndMTime(extLib, fsutil.HashOptions{NoCache: true})
		if err != nil {
			t.Fatalf("computePkgSearchTreeHashAndMTime: %v", err)
		}
		natHashSt, err := os.Stat(natHash)
		if err != nil {
			t.Fatal(err)
		}
		if fallbackMTime.Before(natHashSt.ModTime()) {
			t.Fatalf("fallback maxMTime = %v, want >= libdep.a.hash mtime %v", fallbackMTime, natHashSt.ModTime())
		}
	})
}

func TestDonorBaselineInheritedWithoutLibLean(t *testing.T) {
	cacheDir := t.TempDir()
	donor := t.TempDir()
	mustWriteFile(t, filepath.Join(donor, "lean-toolchain"), "tc\n")
	mustWriteFile(t, filepath.Join(donor, "Base.lean"), "module\npublic def baseVal : Nat := 1\n")
	mustWriteFile(t, filepath.Join(donor, "User.lean"), "module\npublic import Base\npublic def userVal : Nat := baseVal\n")
	runGit(t, donor, "init")
	runGit(t, donor, "add", ".")
	runGit(t, donor, "commit", "-m", "c1")

	wtParent := t.TempDir()
	wt := filepath.Join(wtParent, "wt")
	runGit(t, donor, "worktree", "add", "-b", "feat/child", wt)
	defer func() {
		_ = exec.Command("git", "-C", donor, "worktree", "remove", "--force", wt).Run()
	}()

	donorOv, donorOvLib, _, err := overlayPaths(cacheDir, donor)
	if err != nil {
		t.Fatal(err)
	}
	childOv, _, _, err := overlayPaths(cacheDir, wt)
	if err != nil {
		t.Fatal(err)
	}

	donorLayout := &ProjectLayout{ProjectRoot: donor, OverlayRoot: donorOv}
	plan := &CheckPlan{
		Levels: [][]PlannedModule{{{Module: "Base", IsTarget: true, HasAnalysis: true}}},
		Layout: donorLayout,
	}
	waveV1 := map[string]ResolvedModuleArtifact{"Base": {OleanExportHash: "v1"}}
	store := NewBaselineStore()
	store.Update(donorLayout, plan, map[string]bool{"Base": true}, waveV1)

	if isDir(string(donorOvLib)) {
		t.Fatalf("unexpected lib/lean directory at %s", donorOvLib)
	}

	chosen, _, _, ol, _, err := resolveDonorAndPackages(t.Context(), cacheDir, wt, wt, Toolchain{RawID: "tc"}, nil, "", "", "", donor)
	if err != nil {
		t.Fatalf("resolveDonorAndPackages: %v", err)
	}
	if chosen != mustEvalSymlinks(t, donor) {
		t.Fatalf("expected donor %q chosen from baseline alone, got %q", donor, chosen)
	}
	if ol == "" {
		t.Fatal("expected non-empty DonorOverlayLib when donor last_hashes.json exists without lib/lean")
	}

	childLayout := &ProjectLayout{ProjectRoot: wt, OverlayRoot: childOv, DonorOverlayLib: ol}
	inherited := store.Load(childLayout)
	if baseMB, ok := inherited.Get("Base"); !ok || baseMB.OleanExportHash != "v1" {
		t.Fatalf("expected inherited Base baseline hash v1, got %+v (ok=%v)", baseMB, ok)
	}

	rev := buildTestRevDepsFromHeaders(map[string]ParsedHeader{
		"Base": {IsModule: true},
		"User": {IsModule: true, Imports: []leanlex.ImportSpec{{Module: "Base", IsExported: true}}},
	}, nil)
	_, promoted, err := NextRippleTargets(plan, inherited, waveV1, &rev, nil, nil)
	if err != nil {
		t.Fatalf("NextRippleTargets same head: %v", err)
	}
	if len(promoted) != 0 {
		t.Fatalf("expected no ripple with matching clean donor baseline, got %v", promoted)
	}

	mustWriteFile(t, filepath.Join(donor, "Base.lean"), "module\npublic def baseVal : String := \"v2\"\n")
	waveV2 := map[string]ResolvedModuleArtifact{"Base": {OleanExportHash: "v2"}}
	store.Update(donorLayout, plan, map[string]bool{"Base": true}, waveV2)
	if got := store.Load(childLayout); got.Len() != 0 {
		t.Fatalf("expected dirty donor baseline not to be inherited, got len=%d", got.Len())
	}

	runGit(t, donor, "add", ".")
	runGit(t, donor, "commit", "-m", "c2")
	store.Update(donorLayout, plan, map[string]bool{"Base": true}, waveV2)
	diverged := store.Load(childLayout)
	if diverged.Len() != 0 {
		t.Fatalf("expected diverged donor commit baseline not to be inherited, got len=%d", diverged.Len())
	}
	_, promotedDiverged, err := NextRippleTargets(plan, diverged, waveV2, &rev, nil, nil)
	if err != nil {
		t.Fatalf("NextRippleTargets diverged head: %v", err)
	}
	if !slices.Equal(promotedDiverged, []string{"User"}) {
		t.Fatalf("expected User rippled when donor commit diverged, got %v", promotedDiverged)
	}

	wtC2 := filepath.Join(wtParent, "wt-c2")
	runGit(t, donor, "worktree", "add", "--detach", wtC2, "HEAD")
	defer func() {
		_ = exec.Command("git", "-C", donor, "worktree", "remove", "--force", wtC2).Run()
	}()
	wtC2Ov, _, _, err := overlayPaths(cacheDir, wtC2)
	if err != nil {
		t.Fatal(err)
	}
	userPlan := &CheckPlan{
		Levels: [][]PlannedModule{{{Module: "User", IsTarget: true, HasAnalysis: true}}},
		Layout: donorLayout,
	}
	runGit(t, donor, "checkout", "HEAD~1")
	store.Update(donorLayout, userPlan, map[string]bool{"User": true}, map[string]ResolvedModuleArtifact{"User": {OleanExportHash: "u1"}})
	runGit(t, donor, "checkout", "-")
	store.Update(donorLayout, plan, map[string]bool{"Base": true}, waveV2)
	mixedLayout := &ProjectLayout{ProjectRoot: wtC2, OverlayRoot: wtC2Ov, DonorOverlayLib: ol}
	if got := store.Load(mixedLayout); got.Len() != 0 {
		t.Fatalf("expected mixed-HEAD donor baseline not to be partially inherited, got len=%d", got.Len())
	}
	_, promotedMixed, err := NextRippleTargets(plan, store.Load(mixedLayout), waveV2, &rev, nil, nil)
	if err != nil {
		t.Fatalf("NextRippleTargets mixed donor baseline: %v", err)
	}
	if !slices.Equal(promotedMixed, []string{"User"}) {
		t.Fatalf("expected User rippled when donor baseline has mixed commits, got %v", promotedMixed)
	}

	recorded := t.TempDir()
	mustWriteFile(t, filepath.Join(recorded, "lean-toolchain"), "tc\n")
	recOv, _, _, err := overlayPaths(cacheDir, recorded)
	if err != nil {
		t.Fatal(err)
	}
	store.Update(&ProjectLayout{OverlayRoot: recOv}, plan, map[string]bool{"Base": true}, waveV1)
	mustWriteFile(t, filepath.Join(donor, ".lake", "packages", "ext", ".lake", "build", "lib", "lean", "Ext.olean"), "ext")
	chosenWithPkgs, _, _, _, _, err := resolveDonorAndPackages(t.Context(), cacheDir, wt, wt, Toolchain{RawID: "tc"}, nil, "", "", recorded, donor)
	if err != nil {
		t.Fatalf("resolveDonorAndPackages recorded baseline vs primary packages: %v", err)
	}
	if chosenWithPkgs != mustEvalSymlinks(t, donor) {
		t.Fatalf("expected primary checkout with packages %q over baseline-only recorded donor, got %q", donor, chosenWithPkgs)
	}
}

func TestChooseDonorSkipsUnusableRecordedBaseline(t *testing.T) {
	cache, primary, recorded := t.TempDir(), t.TempDir(), t.TempDir()
	for _, dir := range []string{primary, recorded} {
		mustWriteFile(t, filepath.Join(dir, "lean-toolchain"), "tc\n")
	}
	runGit(t, primary, "init")
	runGit(t, primary, "add", ".")
	runGit(t, primary, "commit", "-m", "seed")
	wt := filepath.Join(t.TempDir(), "child")
	runGit(t, primary, "worktree", "add", "--detach", wt)
	head := runGit(t, wt, "rev-parse", "HEAD")
	valid := fmt.Sprintf(`{"A":{"olean_export_hash":"a","clean_git_head":%q}}`, head)
	baseline := func(root string) string {
		ov, _, _, err := overlayPaths(cache, root)
		if err != nil {
			t.Fatal(err)
		}
		return filepath.Join(string(ov), "last_hashes.json")
	}
	mustWriteFile(t, baseline(primary), valid)
	for _, tc := range []struct{ name, data, want string }{
		{"malformed", "{", primary},
		{"empty", "{}", primary},
		{"dirty", `{"A":{"olean_export_hash":"a"}}`, primary},
		{"mixed", fmt.Sprintf(`{"A":{"clean_git_head":%q},"B":{"clean_git_head":"old"}}`, head), primary},
		{"matching", valid, recorded},
	} {
		t.Run(tc.name, func(t *testing.T) {
			mustWriteFile(t, baseline(recorded), tc.data)
			got, _, _, _, _, err := resolveDonorAndPackages(t.Context(), cache, wt, wt, Toolchain{RawID: "tc"}, nil, "", "", recorded, primary)
			if err != nil || got != mustEvalSymlinks(t, tc.want) {
				t.Fatalf("donor = %q, %v, want %q", got, err, tc.want)
			}
		})
	}
}

func TestStandaloneFileSelectsRecordedBaselineDonor(t *testing.T) {
	tcID := mockTestToolchain(t)
	cache := t.TempDir()
	root := t.TempDir()
	donor := filepath.Join(root, "donor")
	pathDep := filepath.Join(root, "pathdep")
	standalone := filepath.Join(root, "standalone")

	mustWriteFile(t, filepath.Join(donor, "lean-toolchain"), tcID+"\n")
	mustWriteFile(t, filepath.Join(donor, ProjectConfigFileName), `{"max_private_mb": 2048}`+"\n")
	mustWriteFile(t, filepath.Join(donor, "lake-manifest.json"), `{
		"version": "1.3.0",
		"packagesDir": ".lake/packages",
		"packages": [{
			"name": "pathdep",
			"type": "path",
			"dir": "../pathdep",
			"copy": false,
			"inherited": false,
			"configFile": "lakefile.toml"
		}]
	}`)
	pathDepLib := filepath.Join(pathDep, ".lake", "build", "lib", "lean")
	mustWriteFile(t, filepath.Join(pathDepLib, "PathDep.olean"), "pathdep")

	donorOv, _, _, err := overlayPaths(cache, donor)
	if err != nil {
		t.Fatal(err)
	}
	mustWriteFile(t, filepath.Join(string(donorOv), "last_hashes.json"), `{"Donor.A":{"olean_export_hash":"a"}}`)

	scratchFile := filepath.Join(standalone, "Scratch.lean")
	mustWriteFile(t, scratchFile, "def x : Nat := 1\n")
	writeTestDonorRecord(t, cache, standalone, donor)

	layout, err := discoverProject(t.Context(), cache, scratchFile, "")
	if err != nil {
		t.Fatalf("discoverProject standalone: %v", err)
	}
	if layout.ProjectRoot != "" {
		t.Fatalf("ProjectRoot = %q, want empty for standalone file", layout.ProjectRoot)
	}
	wantDonor := mustEvalSymlinks(t, donor)
	if layout.DonorRoot != wantDonor {
		t.Fatalf("DonorRoot = %q, want %q", layout.DonorRoot, wantDonor)
	}
	if layout.MaxInstanceMB != 2048 {
		t.Fatalf("MaxInstanceMB = %d, want 2048 from recorded donor", layout.MaxInstanceMB)
	}
	if layout.DonorOverlayLib != "" {
		t.Fatalf("DonorOverlayLib = %q, want empty for standalone file", layout.DonorOverlayLib)
	}
	wantLib := mustEvalSymlinks(t, pathDepLib)
	if len(layout.PackageSearchDirs) != 1 || string(layout.PackageSearchDirs[0]) != wantLib {
		t.Fatalf("PackageSearchDirs = %v, want [%s]", layout.PackageSearchDirs, wantLib)
	}
}

func TestChooseDonorSkipsIncompatibleManifestBaseline(t *testing.T) {
	cache, primary, recorded := t.TempDir(), t.TempDir(), t.TempDir()
	const manifestRev1 = `{"version":"1.1.0","name":"demo","packagesDir":".lake/packages","packages":[{"name":"dep","type":"git","url":"https://example.invalid/dep","rev":"1111111111111111111111111111111111111111"}]}`
	const manifestRev2 = `{"version":"1.1.0","name":"demo","packagesDir":".lake/packages","packages":[{"name":"dep","type":"git","url":"https://example.invalid/dep","rev":"2222222222222222222222222222222222222222"}]}`

	for _, dir := range []string{primary, recorded} {
		mustWriteFile(t, filepath.Join(dir, "lean-toolchain"), "tc\n")
	}
	mustWriteFile(t, filepath.Join(primary, "lake-manifest.json"), manifestRev1)
	runGit(t, primary, "init")
	runGit(t, primary, "add", ".")
	runGit(t, primary, "commit", "-m", "seed")

	wt := filepath.Join(t.TempDir(), "child")
	runGit(t, primary, "worktree", "add", "--detach", wt)
	head := runGit(t, wt, "rev-parse", "HEAD")
	valid := fmt.Sprintf(`{"A":{"olean_export_hash":"a","clean_git_head":%q}}`, head)

	overlayOf := func(root string) (OverlayDir, OverlayLibDir) {
		ov, lib, _, err := overlayPaths(cache, root)
		if err != nil {
			t.Fatal(err)
		}
		return ov, lib
	}
	primaryOv, primaryLib := overlayOf(primary)
	recordedOv, recordedLib := overlayOf(recorded)
	mustWriteFile(t, filepath.Join(string(primaryOv), "last_hashes.json"), valid)
	mustWriteFile(t, filepath.Join(string(recordedOv), "last_hashes.json"), valid)

	wtManifest, err := lakefile.ReadManifest(wt)
	if err != nil {
		t.Fatalf("ReadManifest(wt): %v", err)
	}

	for _, tc := range []struct {
		name        string
		wtMan       *manifestInfo
		recManifest string
		wantDonor   string
		wantOvLib   OverlayLibDir
	}{
		{"mismatched_rev", wtManifest, manifestRev2, primary, primaryLib},
		{"missing_manifest", wtManifest, "", primary, primaryLib},
		{"extra_donor_package", nil, manifestRev1, primary, primaryLib},
		{"matching_manifest", wtManifest, manifestRev1, recorded, recordedLib},
	} {
		t.Run(tc.name, func(t *testing.T) {
			recManPath := filepath.Join(recorded, "lake-manifest.json")
			if tc.recManifest == "" {
				_ = os.Remove(recManPath)
			} else {
				mustWriteFile(t, recManPath, tc.recManifest)
			}
			primManPath := filepath.Join(primary, "lake-manifest.json")
			if tc.wtMan == nil {
				_ = os.Remove(primManPath)
				defer mustWriteFile(t, primManPath, manifestRev1)
			}
			got, _, _, ol, _, err := resolveDonorAndPackages(t.Context(), cache, wt, wt, Toolchain{RawID: "tc"}, tc.wtMan, "", "", recorded, primary)
			if err != nil || got != mustEvalSymlinks(t, tc.wantDonor) || ol != tc.wantOvLib {
				t.Fatalf("donor=%q ol=%q err=%v, want donor=%q ol=%q", got, ol, err, tc.wantDonor, tc.wantOvLib)
			}
		})
	}

	t.Run("installed_packages_mismatched_rev_falls_back_to_compatible_primary", func(t *testing.T) {
		mustWriteFile(t, filepath.Join(recorded, "lake-manifest.json"), manifestRev2)
		mustWriteFile(t, filepath.Join(recorded, ".lake", "packages", "dep", ".lake", "build", "lib", "lean", "Dep.olean"), "old-dep")
		primaryDepLib := filepath.Join(primary, ".lake", "packages", "dep", ".lake", "build", "lib", "lean")
		mustWriteFile(t, filepath.Join(primaryDepLib, "Dep.olean"), "new-dep")

		got, dirs, _, ol, missing, err := resolveDonorAndPackages(t.Context(), cache, wt, wt, Toolchain{RawID: "tc"}, wtManifest, "", "", recorded, primary)
		if err != nil || got != mustEvalSymlinks(t, primary) || ol != primaryLib || len(missing) != 0 {
			t.Fatalf("donor=%q ol=%q missing=%v err=%v, want donor=%q ol=%q missing=[]", got, ol, missing, err, primary, primaryLib)
		}
		wantDepLib := mustEvalSymlinks(t, primaryDepLib)
		if len(dirs) != 1 || string(dirs[0]) != wantDepLib {
			t.Fatalf("PackageSearchDirs = %v, want [%s]", dirs, wantDepLib)
		}
	})
}

func TestSharedDepsDonorRootPackage(t *testing.T) {
	const revOther = "2222222222222222222222222222222222222222"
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

	initGitRepo := func(t *testing.T, dir string) string {
		t.Helper()
		mustWriteFile(t, filepath.Join(dir, "README.md"), "seed\n")
		runGit(t, dir, "init")
		runGit(t, dir, "add", ".")
		runGit(t, dir, "commit", "-m", "seed")
		return runGit(t, dir, "rev-parse", "HEAD")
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

	t.Run("git_branch_and_guillemet_name", func(t *testing.T) {
		root := t.TempDir()
		proj := filepath.Join(root, "proj")
		donor := filepath.Join(root, "donor")
		donorRootLib := filepath.Join(donor, ".lake", "build", "lib", "lean")
		donorTransLib := filepath.Join(donor, ".lake", "packages", "trans", ".lake", "build", "lib", "lean")
		for _, d := range []string{proj, donorRootLib, donorTransLib} {
			if err := os.MkdirAll(d, 0o755); err != nil {
				t.Fatal(err)
			}
		}
		revA := initGitRepo(t, donor)

		res := resolvePackageSearchDirs(t.Context(), donorPackageSources{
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

	t.Run("git_detached_head_and_linked_worktree", func(t *testing.T) {
		root := t.TempDir()
		proj := filepath.Join(root, "proj")
		primary := filepath.Join(root, "primary")
		wt := filepath.Join(root, "donor-wt")
		if err := os.MkdirAll(proj, 0o755); err != nil {
			t.Fatal(err)
		}
		revA := initGitRepo(t, primary)
		runGit(t, primary, "pack-refs", "--all")
		runGit(t, primary, "worktree", "add", "--detach", wt, revA)
		wtLib := filepath.Join(wt, ".lake", "build", "lib", "lean")
		if err := os.MkdirAll(wtLib, 0o755); err != nil {
			t.Fatal(err)
		}

		res := resolvePackageSearchDirs(t.Context(), donorPackageSources{
			projRoot: proj,
			wtManifest: &manifestInfo{
				Name:        "downstream",
				PackagesDir: ".lake/packages",
				Packages:    []manifestPackage{{Name: "my-dep", Type: "git", Rev: strings.ToUpper(revA)}},
			},
			donorRoot:     wt,
			donorManifest: &manifestInfo{Name: "\u00abmy-dep\u00bb", PackagesDir: ".lake/packages"},
		})
		if len(res.missing) != 0 || !hasDir(res.searchDirs, wtLib) {
			t.Fatalf("expected linked worktree detached HEAD match, got searchDirs=%v missing=%v", res.searchDirs, res.missing)
		}
	})

	t.Run("git_rev_name_and_parent_repo_mismatch_fail_closed", func(t *testing.T) {
		root := t.TempDir()
		proj := filepath.Join(root, "proj")
		donor := filepath.Join(root, "donor")
		donorRootLib := filepath.Join(donor, ".lake", "build", "lib", "lean")
		nestedDir := filepath.Join(donor, "nested")
		nestedLib := filepath.Join(nestedDir, ".lake", "build", "lib", "lean")
		for _, d := range []string{proj, donorRootLib, nestedLib} {
			if err := os.MkdirAll(d, 0o755); err != nil {
				t.Fatal(err)
			}
		}
		revA := initGitRepo(t, donor)

		resRev := resolvePackageSearchDirs(t.Context(), donorPackageSources{
			projRoot: proj,
			wtManifest: &manifestInfo{
				Name:        "downstream",
				PackagesDir: ".lake/packages",
				Packages:    []manifestPackage{{Name: "my-dep", Type: "git", Rev: revOther}},
			},
			donorRoot:     donor,
			donorManifest: &manifestInfo{Name: "my-dep", PackagesDir: ".lake/packages"},
		})
		if hasDir(resRev.searchDirs, donorRootLib) || len(resRev.missing) != 1 || resRev.missing[0] != "my-dep" {
			t.Fatalf("expected rev mismatch to fail closed, got searchDirs=%v missing=%v", resRev.searchDirs, resRev.missing)
		}

		resName := resolvePackageSearchDirs(t.Context(), donorPackageSources{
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

		// A subdirectory without its own .git marker (or with an invalid .git dir) must not inherit its parent repo's HEAD.
		for _, subCase := range []struct {
			name string
			dir  string
		}{
			{"no_dot_git", nestedDir},
			{"invalid_dot_git", filepath.Join(donor, "bogus-git")},
		} {
			if subCase.name == "invalid_dot_git" {
				if err := os.MkdirAll(filepath.Join(subCase.dir, ".git"), 0o755); err != nil {
					t.Fatal(err)
				}
				if err := os.MkdirAll(filepath.Join(subCase.dir, ".lake", "build", "lib", "lean"), 0o755); err != nil {
					t.Fatal(err)
				}
			}
			resNested := resolvePackageSearchDirs(t.Context(), donorPackageSources{
				projRoot: proj,
				wtManifest: &manifestInfo{
					Name:        "downstream",
					PackagesDir: ".lake/packages",
					Packages:    []manifestPackage{{Name: "my-dep", Type: "git", Rev: revA}},
				},
				donorRoot:     subCase.dir,
				donorManifest: &manifestInfo{Name: "my-dep", PackagesDir: ".lake/packages"},
			})
			if len(resNested.searchDirs) != 0 || len(resNested.missing) != 1 || resNested.missing[0] != "my-dep" {
				t.Fatalf("expected %s to fail closed, got searchDirs=%v missing=%v", subCase.name, resNested.searchDirs, resNested.missing)
			}
		}
	})

	t.Run("git_subdir_and_declarative_fallback", func(t *testing.T) {
		root := t.TempDir()
		proj := filepath.Join(root, "proj")
		donor := filepath.Join(root, "donor")
		subLib := filepath.Join(donor, "subpkg", ".lake", "build", "lib", "lean")
		for _, d := range []string{proj, subLib} {
			if err := os.MkdirAll(d, 0o755); err != nil {
				t.Fatal(err)
			}
		}
		mustWriteFile(t, filepath.Join(donor, "subpkg", "lakefile.toml"), "name = \"sub-dep\"\n[[lean_lib]]\nname = \"SubDep\"\n")
		revA := initGitRepo(t, donor)

		resOK := resolvePackageSearchDirs(t.Context(), donorPackageSources{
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

		outside := filepath.Join(root, "outside")
		if err := os.MkdirAll(filepath.Join(outside, ".lake", "build", "lib", "lean"), 0o755); err != nil {
			t.Fatal(err)
		}
		mustWriteFile(t, filepath.Join(outside, "lakefile.toml"), "name = \"sub-dep\"\n[[lean_lib]]\nname = \"SubDep\"\n")
		if err := os.Symlink(outside, filepath.Join(donor, "sym-outside")); err != nil {
			t.Fatal(err)
		}
		for _, badSub := range []string{"../outside", "subpkg/../../outside", "sym-outside"} {
			resEscape := resolvePackageSearchDirs(t.Context(), donorPackageSources{
				projRoot: proj,
				wtManifest: &manifestInfo{
					Name:        "downstream",
					PackagesDir: ".lake/packages",
					Packages:    []manifestPackage{{Name: "sub-dep", Type: "git", Rev: revA, SubDir: badSub}},
				},
				donorRoot: donor,
			})
			if len(resEscape.searchDirs) != 0 || len(resEscape.missing) != 1 {
				t.Fatalf("expected subDir %q traversal to fail closed, got searchDirs=%v missing=%v", badSub, resEscape.searchDirs, resEscape.missing)
			}
		}
	})

	t.Run("path_copy_dep_match_and_mismatch", func(t *testing.T) {
		root := t.TempDir()
		proj := filepath.Join(root, "proj")
		donor := filepath.Join(root, "my-dep")
		donorRootLib := filepath.Join(donor, ".lake", "build", "lib", "lean")
		for _, d := range []string{proj, donorRootLib} {
			if err := os.MkdirAll(d, 0o755); err != nil {
				t.Fatal(err)
			}
		}

		resOK := resolvePackageSearchDirs(t.Context(), donorPackageSources{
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

		resBad := resolvePackageSearchDirs(t.Context(), donorPackageSources{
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
		tcID := mockTestToolchain(t)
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
		revA := initGitRepo(t, donor)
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

		layout, err := discoverProject(t.Context(), cacheRoot, wt, donor)
		if err != nil {
			t.Fatalf("DiscoverProject: %v", err)
		}
		realDonorLib := mustEvalSymlinks(t, donorRootLib)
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
}
