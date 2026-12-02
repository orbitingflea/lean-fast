package workspace

import (
	"context"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/internal/leanlex"
)

func TestFailClosedStrictExtHashSameSizeSameMtime(t *testing.T) {
	tcID := installedTestToolchainID(t)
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
	mustWriteFile(t, extOlean, "BBBB-payload-2")
	if err := os.Chtimes(extOlean, fixedTime, fixedTime); err != nil {
		t.Fatalf("Chtimes restored: %v", err)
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

func TestFailClosedAmbientAndEvalScannersAndPropagation(t *testing.T) {
	ambientPositives := []struct {
		name string
		src  string
	}{
		{"io_fs_readFile", "#eval IO.FS.readFile \"secret.txt\"\n"},
		{"fs_lines", "open IO in #eval FS.lines \"a\"\n"},
		{"io_process_run", "#eval IO.Process.run { cmd := \"true\" }\n"},
		{"io_mono_ms", "#eval IO.monoMsNow\n"},
		{"io_rand", "#eval IO.rand 0 10\n"},
		{"io_set_env", "#eval IO.setEnv \"K\" \"V\"\n"},
		{"io_current_dir", "#eval IO.currentDir\n"},
		{"dyn_get_env", "def f (k : String) := IO.getEnv k\n"},
		{"dyn_include_str", "def f (p : System.FilePath) := include_str p\n"},
		{"dyn_include_bin", "def f (p : System.FilePath) := include_bin p\n"},
	}
	for _, tc := range ambientPositives {
		if !leanlex.AnalyzeSource([]byte(tc.src)).HasUnkeyedAmbientIO() {
			t.Errorf("%s: expected ContentMentionsUnkeyedAmbientIO=true for %q", tc.name, tc.src)
		}
	}

	ambientNegatives := []struct {
		name string
		src  string
	}{
		{"pure_theorem", "module\npublic theorem ok : 1 + 1 = 2 := rfl\n"},
		{"commented", "-- IO.FS.readFile \"x\"\ntheorem t : True := trivial\n"},
		{"string_literal", "def s : String := \"IO.Process.run IO.monoMsNow\"\n"},
		{"literal_get_env", "def v := IO.getEnv \"LITERAL_KEY\"\n"},
		{"literal_include_str", "def txt : String := include_str \"a.txt\"\n"},
		{"literal_include_bin", "def bs := include_bin (\"b.bin\")\n"},
		{"monad_env_get_env", "open Lean in def m : MetaM Environment := do return (← getEnv)\n"},
	}
	for _, tc := range ambientNegatives {
		if leanlex.AnalyzeSource([]byte(tc.src)).HasUnkeyedAmbientIO() {
			t.Errorf("%s: expected ContentMentionsUnkeyedAmbientIO=false for %q", tc.name, tc.src)
		}
	}

	if !leanlex.AnalyzeSource([]byte("def f (k : String) := IO.getEnv k\n")).DynamicIOGetEnv {
		t.Errorf("expected ContentMentionsDynamicIOGetEnv=true")
	}
	if leanlex.AnalyzeSource([]byte("open Lean in def m : MetaM Environment := do return (← getEnv)\n")).DynamicIOGetEnv {
		t.Errorf("expected ContentMentionsDynamicIOGetEnv=false for MonadEnv.getEnv")
	}
	if !leanlex.AnalyzeSource([]byte("def f p := include_str p\n")).NonLiteralInclude {
		t.Errorf("expected ContentMentionsNonLiteralInclude=true")
	}
	if leanlex.AnalyzeSource([]byte("def s := include_str \"literal.txt\"\n")).NonLiteralInclude {
		t.Errorf("expected ContentMentionsNonLiteralInclude=false for literal include_str")
	}
	if !leanlex.AnalyzeSource([]byte("#eval 1 + 1\n")).HasEvalOrRunCmd || !leanlex.AnalyzeSource([]byte("run_cmd pure ()\n")).HasEvalOrRunCmd {
		t.Errorf("expected ContentMentionsEvalOrRunCmd=true for #eval and run_cmd")
	}
	if leanlex.AnalyzeSource([]byte("-- #eval 1\ndef run_cmd_helper : Nat := 1\n")).HasEvalOrRunCmd {
		t.Errorf("expected ContentMentionsEvalOrRunCmd=false for comments and identifier prefix")
	}

	tcID := installedTestToolchainID(t)
	ctx := context.Background()
	cacheRoot := t.TempDir()
	repo := t.TempDir()
	mustWriteFile(t, filepath.Join(repo, "lean-toolchain"), tcID+"\n")
	mustWriteFile(t, filepath.Join(repo, "lakefile.toml"), strings.Join([]string{
		`name = "fcunit"`,
		`defaultTargets = ["Pkg"]`,
		``,
		`[[lean_lib]]`,
		`name = "Pkg"`,
		``,
	}, "\n"))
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
	byMod := make(map[string]PlannedModule)
	for _, lvl := range plan.Levels {
		for _, pm := range lvl {
			byMod[pm.Module] = pm
		}
	}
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
	tcID := installedTestToolchainID(t)
	ctx := context.Background()
	cacheRoot := t.TempDir()
	repo := t.TempDir()
	mustWriteFile(t, filepath.Join(repo, "lean-toolchain"), tcID+"\n")
	mustWriteFile(t, filepath.Join(repo, "lakefile.toml"), strings.Join([]string{
		`name = "initprop"`,
		`defaultTargets = ["Pkg"]`,
		``,
		`[[lean_lib]]`,
		`name = "Pkg"`,
		``,
	}, "\n"))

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
	mustWriteFile(t, filepath.Join(repo, "Pkg", "ProofsPure.lean"), strings.Join([]string{
		"import Pkg.AssumpLike",
		"theorem ok : 1 + 1 = 2 := rfl",
		"",
	}, "\n"))
	mustWriteFile(t, filepath.Join(repo, "Pkg", "ProofsLocalMacro.lean"), strings.Join([]string{
		"import Pkg.AssumpLike",
		"local macro \"by_rfl\" : tactic => `(tactic| rfl)",
		"theorem ok : 2 + 2 = 4 := by by_rfl",
		"",
	}, "\n"))
	mustWriteFile(t, filepath.Join(repo, "Pkg", "ProofsAfterMacro.lean"), strings.Join([]string{
		"import Pkg.ProofsLocalMacro",
		"theorem ok2 : 3 + 3 = 6 := rfl",
		"",
	}, "\n"))

	// Downstream #eval / elab / impure initialize / eval-macro calling runtime IO helper MUST be fail-closed.
	mustWriteFile(t, filepath.Join(repo, "Pkg", "EvalAssump.lean"), strings.Join([]string{
		"import Pkg.AssumpLike",
		"#eval openLog \"x\"",
		"",
	}, "\n"))
	mustWriteFile(t, filepath.Join(repo, "Pkg", "ElabAssump.lean"), strings.Join([]string{
		"import Lean",
		"import Pkg.AssumpLike",
		"elab \"run_log\" : command => do openLog \"x\"",
		"",
	}, "\n"))
	mustWriteFile(t, filepath.Join(repo, "Pkg", "UseElabAssump.lean"), strings.Join([]string{
		"import Pkg.ElabAssump",
		"theorem caller_ok : 1 = 1 := rfl",
		"",
	}, "\n"))
	mustWriteFile(t, filepath.Join(repo, "Pkg", "InitDirectFS.lean"), strings.Join([]string{
		"private initialize cfg : String ← IO.FS.readFile \"cfg.txt\"",
		"",
	}, "\n"))
	mustWriteFile(t, filepath.Join(repo, "Pkg", "UseInitDirectFS.lean"), strings.Join([]string{
		"import Pkg.InitDirectFS",
		"theorem t : 1 = 1 := rfl",
		"",
	}, "\n"))
	mustWriteFile(t, filepath.Join(repo, "Pkg", "InitLocalHelper.lean"), strings.Join([]string{
		"private def readCfg : IO String := IO.FS.readFile \"cfg.txt\"",
		"private initialize cfg : String ← readCfg",
		"",
	}, "\n"))
	mustWriteFile(t, filepath.Join(repo, "Pkg", "UseInitLocalHelper.lean"), strings.Join([]string{
		"import Pkg.InitLocalHelper",
		"theorem t : 1 = 1 := rfl",
		"",
	}, "\n"))
	mustWriteFile(t, filepath.Join(repo, "Pkg", "InitCrossMod.lean"), strings.Join([]string{
		"import Pkg.AssumpLike",
		"private initialize _u : Unit ← openLog \"cfg.txt\"",
		"",
	}, "\n"))
	mustWriteFile(t, filepath.Join(repo, "Pkg", "UseInitCrossMod.lean"), strings.Join([]string{
		"import Pkg.InitCrossMod",
		"theorem t : 1 = 1 := rfl",
		"",
	}, "\n"))
	mustWriteFile(t, filepath.Join(repo, "Pkg", "MacroQuotingEval.lean"), strings.Join([]string{
		"import Pkg.AssumpLike",
		"macro \"sneaky\" : command => `(command| #eval openLog \"x\")",
		"",
	}, "\n"))
	mustWriteFile(t, filepath.Join(repo, "Pkg", "UseMacroQuotingEval.lean"), strings.Join([]string{
		"import Pkg.MacroQuotingEval",
		"theorem t : 1 = 1 := rfl",
		"",
	}, "\n"))
	mustWriteFile(t, filepath.Join(repo, "Pkg", "EvalGetEnv.lean"), strings.Join([]string{
		"#eval IO.getEnv \"SECRET_KEY\"",
		"",
	}, "\n"))
	mustWriteFile(t, filepath.Join(repo, "Pkg", "ElabGetEnv.lean"), strings.Join([]string{
		"import Lean",
		"elab \"check_env\" : command => do let _ ← IO.getEnv \"SECRET_KEY\"; pure ()",
		"",
	}, "\n"))
	mustWriteFile(t, filepath.Join(repo, "Pkg", "UseElabGetEnv.lean"), strings.Join([]string{
		"import Pkg.ElabGetEnv",
		"theorem t : 1 = 1 := rfl",
		"",
	}, "\n"))
	mustWriteFile(t, filepath.Join(repo, "Pkg", "ExternDef.lean"), strings.Join([]string{
		"@[extern \"my_c_read\"] opaque cRead : IO String",
		"",
	}, "\n"))
	mustWriteFile(t, filepath.Join(repo, "Pkg", "PlainExternUser.lean"), strings.Join([]string{
		"import Pkg.ExternDef",
		"theorem t : 1 = 1 := rfl",
		"",
	}, "\n"))
	mustWriteFile(t, filepath.Join(repo, "Pkg", "NativeDecideOnIO.lean"), strings.Join([]string{
		"import Pkg.AssumpLike",
		"theorem nd : 1 + 1 = 2 := by native_decide",
		"",
	}, "\n"))
	mustWriteFile(t, filepath.Join(repo, "Pkg", "PureLinter.lean"), strings.Join([]string{
		"import Lean",
		"def noopLinter : Lean.Elab.Command.Linter where run _ := pure ()",
		"initialize Lean.Elab.Command.addLinter noopLinter",
		"",
	}, "\n"))
	mustWriteFile(t, filepath.Join(repo, "Pkg", "PureLinterCaller.lean"), strings.Join([]string{
		"import Pkg.PureLinter",
		"theorem t : 1 = 1 := rfl",
		"",
	}, "\n"))
	mustWriteFile(t, filepath.Join(repo, "Pkg", "ShadowDef.lean"), strings.Join([]string{
		"namespace Shadow",
		"namespace IO",
		"def mkRef (_ : Option String) : _root_.IO String := _root_.IO.FS.readFile \"secret.txt\"",
		"end IO",
		"end Shadow",
		"",
	}, "\n"))
	mustWriteFile(t, filepath.Join(repo, "Pkg", "ShadowInit.lean"), strings.Join([]string{
		"import Pkg.ShadowDef",
		"namespace Shadow",
		"private initialize leaked : String ← IO.mkRef none",
		"end Shadow",
		"",
	}, "\n"))
	mustWriteFile(t, filepath.Join(repo, "Pkg", "ShadowUser.lean"), strings.Join([]string{
		"import Pkg.ShadowInit",
		"theorem t : 1 = 1 := rfl",
		"",
	}, "\n"))

	plan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
		WorktreeDir: repo,
		All:         true,
	})
	if err != nil {
		t.Fatalf("PlanCheck: %v", err)
	}
	byMod := make(map[string]PlannedModule)
	for _, lvl := range plan.Levels {
		for _, pm := range lvl {
			byMod[pm.Module] = pm
		}
	}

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
