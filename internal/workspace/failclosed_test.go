package workspace

import (
	"context"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
)

func TestFailClosedStrictExtHashSameSizeSameMtime(t *testing.T) {
	tcID := mockTestToolchain(t)
	ctx := context.Background()

	cacheRoot := t.TempDir()
	root := t.TempDir()
	proj := filepath.Join(root, "app")
	dep := filepath.Join(root, "dep")

	mustWriteFile(t, filepath.Join(proj, "lean-toolchain"), tcID+"\n")
	mustWriteFile(t, filepath.Join(proj, "lakefile.toml"), "name = \"app\"\n[[lean_lib]]\nname = \"App\"\n")
	mustWriteFile(t, filepath.Join(proj, "lake-manifest.json"), `{
		"version": "1.3.0",
		"packagesDir": ".lake/packages",
		"packages": [{
			"name": "localdep",
			"type": "path",
			"dir": "../dep",
			"copy": false,
			"inherited": false,
			"configFile": "lakefile.toml"
		}]
	}`)
	mustWriteFile(t, filepath.Join(proj, "App.lean"), "import LocalDep\ndef x : Nat := 1\n")

	extOlean := filepath.Join(dep, ".lake", "build", "lib", "lean", "LocalDep.olean")
	fixedTime := time.Date(2026, 5, 1, 12, 0, 0, 0, time.UTC)
	mustWriteFile(t, extOlean, "AAAA-payload-1")
	if err := os.Chtimes(extOlean, fixedTime, fixedTime); err != nil {
		t.Fatalf("Chtimes initial: %v", err)
	}

	planExt := func() Hash256 {
		t.Helper()
		p, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
			WorktreeDir: proj,
			Targets:     []string{"App.lean"},
		})
		if err != nil {
			t.Fatalf("PlanCheck: %v", err)
		}
		return p.Levels[0][0].ExternalEnvDigest
	}

	ext1 := planExt()
	ext1Again := planExt()
	if ext1 != ext1Again {
		t.Fatalf("expected repeated unchanged per-module external digest stability, got %s vs %s",
			ext1.Hex(), ext1Again.Hex())
	}

	// Verify computePkgSearchTreeHash also detects same-size/same-mtime byte changes.
	l1, err := discoverProjectWithOptions(ctx, cacheRoot, proj, "", discoverOptions{})
	if err != nil {
		t.Fatalf("Discover 1: %v", err)
	}
	if len(l1.PackageSearchDirs) == 0 {
		t.Fatal("expected at least one PackageSearchDir")
	}
	pkgDir := string(l1.PackageSearchDirs[0])
	tree1, err := computePkgSearchTreeHash(pkgDir)
	if err != nil {
		t.Fatalf("computePkgSearchTreeHash 1: %v", err)
	}

	// Same byte length, exact same mtime via Chtimes, different content bytes.
	// Advance past coarse Linux ctime jiffy so StrictFileStamp observes the rewrite.
	stBefore, err := os.Stat(extOlean)
	if err != nil {
		t.Fatal(err)
	}
	stampBefore, hasStamp := fsutil.StrictStampFromStat(stBefore)
	for range 50 {
		mustWriteFile(t, extOlean, "BBBB-payload-2")
		if err := os.Chtimes(extOlean, fixedTime, fixedTime); err != nil {
			t.Fatalf("Chtimes restored: %v", err)
		}
		if !hasStamp {
			break
		}
		if stAfter, sErr := os.Stat(extOlean); sErr == nil {
			if stampAfter, ok := fsutil.StrictStampFromStat(stAfter); ok && stampAfter != stampBefore {
				break
			}
		}
		time.Sleep(2 * time.Millisecond)
	}

	ext2 := planExt()
	if ext1 == ext2 {
		t.Fatalf("expected per-module external hash to detect same-size/same-mtime byte change, stayed %s",
			ext1.Hex())
	}
	tree2, err := computePkgSearchTreeHash(pkgDir)
	if err != nil {
		t.Fatalf("computePkgSearchTreeHash 2: %v", err)
	}
	if tree1 == tree2 {
		t.Fatalf("expected tree external hash to detect same-size/same-mtime byte change, stayed %s", tree1.Hex())
	}
}

func planModules(plan *CheckPlan) map[string]PlannedModule {
	byMod := make(map[string]PlannedModule)
	for _, lvl := range plan.Levels {
		for _, pm := range lvl {
			byMod[pm.Module] = pm
		}
	}
	return byMod
}

func TestFailClosedAmbientAndEvalScannersAndPropagation(t *testing.T) {
	tcID := mockTestToolchain(t)
	ctx := context.Background()
	cacheRoot := t.TempDir()
	repo := t.TempDir()
	mustWriteFile(t, filepath.Join(repo, "lean-toolchain"), tcID+"\n")
	mustWriteFile(t, filepath.Join(repo, "lakefile.toml"), "name = \"fcunit\"\ndefaultTargets = [\"Pkg\"]\n\n[[lean_lib]]\nname = \"Pkg\"\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "Helper.lean"), "import Lean\nelab \"read_secret\" : term => do let _ ← IO.FS.readFile \"secret.txt\"; return mkConst ``True\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "Caller.lean"), "import Pkg.Helper\ndef x : Nat := 1\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "RuntimeHelper.lean"), "import Lean\ndef readSecret : IO String := IO.FS.readFile \"secret.txt\"\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "PlainCaller.lean"), "import Pkg.RuntimeHelper\ndef y : Nat := 2\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "EvalCaller.lean"), "import Pkg.RuntimeHelper\n#eval readSecret\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "PureFilePath.lean"), "def fmtPath (p : System.FilePath) : String := p.toString\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "PureFilePathCaller.lean"), "import Pkg.PureFilePath\ntheorem fp_ok : fmtPath ⟨\"a\"⟩ = \"a\" := rfl\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "LitEnvHelper.lean"), "def envVal := IO.getEnv \"LITERAL_KEY\"\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "LitEnvCaller.lean"), "import Pkg.LitEnvHelper\ntheorem lit_ok : 1 = 1 := rfl\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "EvalLeaf.lean"), "#eval IO.sleep 10\ntheorem t : 1 = 1 := rfl\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "Pure.lean"), "module\npublic theorem p : 2 + 2 = 4 := rfl\n")

	plan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
		WorktreeDir: repo,
		All:         true,
	})
	if err != nil {
		t.Fatalf("PlanCheck: %v", err)
	}
	byMod := planModules(plan)
	for _, mod := range []string{"Pkg.Helper", "Pkg.Caller", "Pkg.EvalCaller"} {
		pm, ok := byMod[mod]
		if !ok || !pm.NeedsFailClosedNoCache || !pm.NeedsExclusiveWorker {
			t.Fatalf("%s: expected NeedsFailClosedNoCache=true and NeedsExclusiveWorker=true, got %+v (ok=%v)", mod, pm, ok)
		}
	}
	// RuntimeHelper declares only a compiled `def : IO String` (no compile-time execution site),
	// so it stays cacheable itself while retaining ambient-source taint for downstream `#eval`/`elab`.
	if rh, ok := byMod["Pkg.RuntimeHelper"]; !ok || !rh.Analysis.HasUnkeyedAmbientIO() || rh.NeedsFailClosedNoCache || rh.NeedsExclusiveWorker {
		t.Fatalf("Pkg.RuntimeHelper: expected HasUnkeyedAmbientIO=true and cacheable non-exclusive, got %+v (ok=%v)", rh, ok)
	}
	for _, mod := range []string{"Pkg.PlainCaller", "Pkg.PureFilePath", "Pkg.PureFilePathCaller", "Pkg.LitEnvHelper", "Pkg.LitEnvCaller"} {
		pm, ok := byMod[mod]
		if !ok || pm.NeedsFailClosedNoCache || pm.NeedsExclusiveWorker {
			t.Fatalf("%s: expected cacheable non-exclusive module, got %+v (ok=%v)", mod, pm, ok)
		}
	}
	ev := byMod["Pkg.EvalLeaf"]
	if !ev.NeedsFailClosedNoCache || ev.NeedsExclusiveWorker {
		t.Fatalf("Pkg.EvalLeaf: expected NeedsFailClosedNoCache=true and NeedsExclusiveWorker=false, got %+v", ev)
	}
	pure := byMod["Pkg.Pure"]
	if pure.NeedsFailClosedNoCache || pure.NeedsExclusiveWorker || !pure.NeedsBackendCompile {
		t.Fatalf("Pkg.Pure: expected pure caching enabled and VerifyCodegen backend compile=true, got %+v", pure)
	}
}

func TestFailClosedPureInitVsImpureInitAndMacroPropagation(t *testing.T) {
	tcID := mockTestToolchain(t)
	ctx := context.Background()
	cacheRoot := t.TempDir()
	repo := t.TempDir()
	mustWriteFile(t, filepath.Join(repo, "lean-toolchain"), tcID+"\n")
	mustWriteFile(t, filepath.Join(repo, "lakefile.toml"), "name = \"initprop\"\ndefaultTargets = [\"Pkg\"]\n\n[[lean_lib]]\nname = \"Pkg\"\n")

	// Pure IO.Ref/Std.Mutex initializers + runtime `def : IO` helpers (mirrors real runtime sinks).
	mustWriteFile(t, filepath.Join(repo, "Pkg", "AssumpLike.lean"), strings.Join([]string{
		"private initialize sinkRef : IO.Ref (Option String) ← IO.mkRef none",
		"private initialize pathsRef : IO.Ref (Array String) ← IO.mkRef #[]",
		"def openLog (p : String) : IO Unit := do",
		"  let h ← IO.FS.Handle.mk p .write",
		"  let _ ← IO.FS.realPath p",
		"  h.flush",
		"def appendSummary : IO Unit := do",
		"  let some p ← IO.getEnv \"SUMMARY_FILE\" | return ()",
		"  sinkRef.set (some p)",
		"",
	}, "\n"))
	mustWriteFile(t, filepath.Join(repo, "Pkg", "ProofsPure.lean"), "import Pkg.AssumpLike\ntheorem ok : 1 + 1 = 2 := rfl\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "ProofsLocalMacro.lean"), "import Pkg.AssumpLike\nlocal macro \"by_rfl\" : tactic => `(tactic| rfl)\ntheorem ok : 2 + 2 = 4 := by by_rfl\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "ProofsAfterMacro.lean"), "import Pkg.ProofsLocalMacro\ntheorem ok2 : 3 + 3 = 6 := rfl\n")

	// Downstream #eval / elab / impure initialize / eval-macro calling runtime IO helper MUST be fail-closed.
	mustWriteFile(t, filepath.Join(repo, "Pkg", "EvalAssump.lean"), "import Pkg.AssumpLike\n#eval openLog \"x\"\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "ElabAssump.lean"), "import Lean\nimport Pkg.AssumpLike\nelab \"run_log\" : command => do openLog \"x\"\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "UseElabAssump.lean"), "import Pkg.ElabAssump\ntheorem caller_ok : 1 = 1 := rfl\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "InitDirectFS.lean"), "private initialize cfg : String ← IO.FS.readFile \"cfg.txt\"\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "UseInitDirectFS.lean"), "import Pkg.InitDirectFS\ntheorem t : 1 = 1 := rfl\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "InitLocalHelper.lean"), "private def readCfg : IO String := IO.FS.readFile \"cfg.txt\"\nprivate initialize cfg : String ← readCfg\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "UseInitLocalHelper.lean"), "import Pkg.InitLocalHelper\ntheorem t : 1 = 1 := rfl\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "InitCrossMod.lean"), "import Pkg.AssumpLike\nprivate initialize _u : Unit ← openLog \"cfg.txt\"\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "UseInitCrossMod.lean"), "import Pkg.InitCrossMod\ntheorem t : 1 = 1 := rfl\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "MacroQuotingEval.lean"), "import Pkg.AssumpLike\nmacro \"sneaky\" : command => `(command| #eval openLog \"x\")\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "UseMacroQuotingEval.lean"), "import Pkg.MacroQuotingEval\ntheorem t : 1 = 1 := rfl\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "EvalGetEnv.lean"), "#eval IO.getEnv \"SECRET_KEY\"\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "ElabGetEnv.lean"), "import Lean\nelab \"check_env\" : command => do let _ ← IO.getEnv \"SECRET_KEY\"; pure ()\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "UseElabGetEnv.lean"), "import Pkg.ElabGetEnv\ntheorem t : 1 = 1 := rfl\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "ExternDef.lean"), "@[extern \"my_c_read\"] opaque cRead : IO String\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "PlainExternUser.lean"), "import Pkg.ExternDef\ntheorem t : 1 = 1 := rfl\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "NativeDecideOnIO.lean"), "import Pkg.AssumpLike\ntheorem nd : 1 + 1 = 2 := by native_decide\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "PureLinter.lean"), "import Lean\ndef noopLinter : Lean.Elab.Command.Linter where run _ := pure ()\ninitialize Lean.Elab.Command.addLinter noopLinter\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "PureLinterCaller.lean"), "import Pkg.PureLinter\ntheorem t : 1 = 1 := rfl\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "ShadowDef.lean"), "namespace Shadow\nnamespace IO\ndef mkRef (_ : Option String) : _root_.IO String := _root_.IO.FS.readFile \"secret.txt\"\nend IO\nend Shadow\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "ShadowInit.lean"), "import Pkg.ShadowDef\nnamespace Shadow\nprivate initialize leaked : String ← IO.mkRef none\nend Shadow\n")
	mustWriteFile(t, filepath.Join(repo, "Pkg", "ShadowUser.lean"), "import Pkg.ShadowInit\ntheorem t : 1 = 1 := rfl\n")

	plan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
		WorktreeDir: repo,
		All:         true,
	})
	if err != nil {
		t.Fatalf("PlanCheck: %v", err)
	}
	byMod := planModules(plan)

	cacheable := []string{
		"Pkg.AssumpLike",
		"Pkg.ProofsPure",
		"Pkg.ProofsLocalMacro",
		"Pkg.ProofsAfterMacro",
		"Pkg.ExternDef",
		"Pkg.PlainExternUser",
		"Pkg.PureLinter",
		"Pkg.PureLinterCaller",
	}
	for _, mod := range cacheable {
		pm, ok := byMod[mod]
		if !ok || pm.NeedsFailClosedNoCache || pm.NeedsExclusiveWorker {
			t.Errorf("%s: expected cacheable non-exclusive, got ok=%v noCache=%v excl=%v analysis=%+v",
				mod, ok, pm.NeedsFailClosedNoCache, pm.NeedsExclusiveWorker, pm.Analysis)
		}
	}

	exclusiveNoCache := []string{
		"Pkg.EvalAssump",
		"Pkg.ElabAssump",
		"Pkg.UseElabAssump",
		"Pkg.InitDirectFS",
		"Pkg.UseInitDirectFS",
		"Pkg.InitLocalHelper",
		"Pkg.UseInitLocalHelper",
		"Pkg.InitCrossMod",
		"Pkg.UseInitCrossMod",
		"Pkg.MacroQuotingEval",
		"Pkg.UseMacroQuotingEval",
		"Pkg.NativeDecideOnIO",
		"Pkg.ShadowInit",
		"Pkg.ShadowUser",
	}
	for _, mod := range exclusiveNoCache {
		pm, ok := byMod[mod]
		if !ok || !pm.NeedsFailClosedNoCache || !pm.NeedsExclusiveWorker {
			t.Errorf("%s: expected fail-closed exclusive, got ok=%v noCache=%v excl=%v analysis=%+v",
				mod, ok, pm.NeedsFailClosedNoCache, pm.NeedsExclusiveWorker, pm.Analysis)
		}
	}

	for _, mod := range []string{"Pkg.EvalGetEnv", "Pkg.ElabGetEnv", "Pkg.UseElabGetEnv"} {
		pm, ok := byMod[mod]
		if !ok || !pm.NeedsFailClosedNoCache {
			t.Errorf("%s: expected fail-closed no-cache, got ok=%v noCache=%v excl=%v",
				mod, ok, pm.NeedsFailClosedNoCache, pm.NeedsExclusiveWorker)
		}
	}
}
