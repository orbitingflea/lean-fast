package leanlex

import (
	"reflect"
	"testing"
)

func TestScanHeaderAndAnalyzeSource(t *testing.T) {
	src := []byte(`/- block -- nested /- still comment -/ done -/
module
public meta import all Foo.«Bar.Baz»
import Qux
-- #eval inside comment must be ignored
/- IO.FS.readFile "secret" -/
def s := "#print axioms fake"
def env := IO.getEnv "MY_VAR"
def dynEnv := IO.getEnv s
def txt := include_str "assets/data.txt"
#print axioms myThm
`)
	hdr, err := ScanHeader(src)
	if err != nil {
		t.Fatalf("ScanHeader: %v", err)
	}
	if !hdr.IsModule || len(hdr.Imports) != 4 {
		t.Fatalf("unexpected header: %+v", hdr)
	}
	if hdr.Imports[2] != (ImportSpec{Module: "Foo.«Bar.Baz»", ImportAll: true, IsExported: true, IsMeta: true}) {
		t.Fatalf("unexpected import[2]: %+v", hdr.Imports[2])
	}

	a := AnalyzeSource(src)
	if !reflect.DeepEqual(a.LiteralGetEnvKeys, []string{"MY_VAR"}) {
		t.Fatalf("LiteralGetEnvKeys = %v", a.LiteralGetEnvKeys)
	}
	if !reflect.DeepEqual(a.LiteralIncludePaths, []string{"assets/data.txt"}) {
		t.Fatalf("LiteralIncludePaths = %v", a.LiteralIncludePaths)
	}
	if !a.DynamicIOGetEnv || !a.HasUnkeyedAmbientIO() {
		t.Fatalf("expected dynamic IO.getEnv taint: %+v", a)
	}
	if a.HasEvalOrRunCmd {
		t.Fatal("commented #eval must not trigger HasEvalOrRunCmd")
	}
	if !a.InspectsAxioms {
		t.Fatal("expected #print axioms to trigger InspectsAxioms")
	}

	clean := AnalyzeSource([]byte(`def s := "IO.FS.readFile #print axioms IO.getEnv include_str"`))
	if clean.HasUnkeyedAmbientIO() || clean.InspectsAxioms || len(clean.LiteralGetEnvKeys) > 0 {
		t.Fatalf("string literals must not trigger taint: %+v", clean)
	}

	pureFilePath := AnalyzeSource([]byte(`
import Std
open IO.FS
def fmtPath (p : System.FilePath) (currentDir : String) : String := p.toString ++ currentDir
def streamFn (_ : IO.FS.Stream) (_ : IO.Process.SpawnArgs) : Bool := true
`))
	if pureFilePath.HasUnkeyedAmbientIO() {
		t.Fatalf("pure System.FilePath / open IO.FS / currentDir var must not trigger HasUnkeyedAmbientIO: %+v", pureFilePath)
	}
	if pureFilePath.DefinesMetaprogram {
		t.Fatalf("pure helper must not trigger DefinesMetaprogram: %+v", pureFilePath)
	}

	for _, src := range []string{
		`def r := IO.FS.readFile "a"`,
		`def d := System.FilePath.readDir "."`,
		`def c := IO.currentDir`,
		`def p := IO.Process.getCurrentDir`,
	} {
		if !AnalyzeSource([]byte(src)).HasUnkeyedAmbientIO() {
			t.Fatalf("expected HasUnkeyedAmbientIO for %q", src)
		}
	}

	if !AnalyzeSource([]byte("elab \"my_cmd\" : command => pure ()\n")).DefinesMetaprogram {
		t.Fatal("expected elab to trigger DefinesMetaprogram")
	}
	if !AnalyzeSource([]byte("macro \"m\" : term => `(1)\n")).DefinesMetaprogram {
		t.Fatal("expected macro to trigger DefinesMetaprogram")
	}

	qualified := AnalyzeSource([]byte(`
def qEnv := _root_.IO.getEnv "QUAL_VAR"
def qTxt := Lean.include_str "qual/data.txt"
`))
	if !reflect.DeepEqual(qualified.LiteralGetEnvKeys, []string{"QUAL_VAR"}) {
		t.Fatalf("qualified LiteralGetEnvKeys = %v, want [QUAL_VAR]", qualified.LiteralGetEnvKeys)
	}
	if !reflect.DeepEqual(qualified.LiteralIncludePaths, []string{"qual/data.txt"}) {
		t.Fatalf("qualified LiteralIncludePaths = %v, want [qual/data.txt]", qualified.LiteralIncludePaths)
	}
	if qualified.HasUnkeyedAmbientIO() {
		t.Fatalf("qualified literal getEnv/include_str must not trigger unkeyed taint: %+v", qualified)
	}

	monadGetEnv := AnalyzeSource([]byte(`
elab "my_elab" : command => do
  let env ← getEnv
  pure ()
`))
	if monadGetEnv.DynamicIOGetEnv || monadGetEnv.HasUnkeyedAmbientIO() {
		t.Fatalf("MonadEnv.getEnv must not trigger dynamic env taint: %+v", monadGetEnv)
	}

	openedFS := AnalyzeSource([]byte(`
elab "read_cfg" : command => open IO.FS in do
  let _ ← readFile "data.txt"
  pure ()
`))
	if !openedFS.HasRelativeIO || !openedFS.HasUnkeyedAmbientIO() {
		t.Fatalf("open IO.FS + bare readFile must trigger HasRelativeIO/HasUnkeyedAmbientIO: %+v", openedFS)
	}

	openedPath := AnalyzeSource([]byte(`
open System.FilePath in
def listFiles := readDir "."
`))
	if !openedPath.HasRelativeIO || !openedPath.HasUnkeyedAmbientIO() {
		t.Fatalf("open System.FilePath + bare readDir must trigger HasRelativeIO/HasUnkeyedAmbientIO: %+v", openedPath)
	}

	for _, src := range []string{
		`def e (p : System.FilePath) := p.pathExists`,
		`def d (p : System.FilePath) := p.readDir`,
		`def w (p : System.FilePath) := p.walkDir`,
		`def i (p : System.FilePath) := p.isDir`,
		`def m (p : System.FilePath) := p.metadata`,
		`open System in def fi := FilePath.isDir`,
		`open System in def fm := FilePath.metadata`,
		`def sm := System.FilePath.metadata`,
		`open System.FilePath in def om := metadata "."`,
		"def c1 := '\"'\ndef r1 := IO.FS.readFile \"a\"\n",
		"def c2 := '\\\"'\ndef fake := \"/- \"\ndef r2 := IO.FS.readFile \"b\"\n",
	} {
		if !AnalyzeSource([]byte(src)).HasUnkeyedAmbientIO() {
			t.Fatalf("expected HasUnkeyedAmbientIO for %q", src)
		}
	}

	primed := AnalyzeSource([]byte("def f (x' y' : Nat) := x' + y' -- IO.FS.readFile \"ignored\"\n"))
	if primed.HasUnkeyedAmbientIO() {
		t.Fatalf("primed identifier before trailing comment must not trigger HasUnkeyedAmbientIO: %+v", primed)
	}
}

func TestAnalyzeSourcePureInitRuntimeDefAndMetaprograms(t *testing.T) {
	coreAssumptionsLike := AnalyzeSource([]byte(`
namespace Core
private initialize logSinkRef : IO.Ref (Option String) ← IO.mkRef none
private initialize pathsRef : IO.Ref (Array String) ← IO.mkRef #[]
private initialize mutexRef : Std.Mutex (List Nat) ←
  Std.Mutex.new []
private initialize tableRef : IO.Ref Nat ← IO.mkRef (0 : Nat)
private initialize untypedRef ← IO.mkRef none
private initialize asciiRef <- IO.mkRef {}

private def resolvePath (p : String) : IO String := do
  return (← IO.FS.realPath p).toString

def initLog (logPath : String) : IO Unit := do
  let h ← IO.FS.Handle.mk logPath .write
  h.putStrLn "ok"

def appendSummary : IO Unit := do
  let some p ← IO.getEnv "GITHUB_STEP_SUMMARY" | return ()
  let h ← IO.FS.Handle.mk p .append
  h.flush
end Core
`))
	if !coreAssumptionsLike.HasUnkeyedAmbientIO() || !coreAssumptionsLike.HasAmbientSource() {
		t.Fatalf("expected runtime IO defs to retain ambient-source marker: %+v", coreAssumptionsLike)
	}
	if coreAssumptionsLike.HasImpureInit || coreAssumptionsLike.HasOpaqueInit {
		t.Fatalf("pure IO.mkRef/Std.Mutex.new initializers must not be flagged impure: %+v", coreAssumptionsLike)
	}
	if coreAssumptionsLike.DefinesMetaprogram || coreAssumptionsLike.DefinesIOMetaprogram {
		t.Fatalf("pure IO.Ref/Mutex initializers must not be flagged as metaprograms: %+v", coreAssumptionsLike)
	}
	if coreAssumptionsLike.ExecutesAmbientIO() || coreAssumptionsLike.NeedsDirectNoCache() {
		t.Fatalf("pure initialize + runtime def : IO must be cacheable: %+v", coreAssumptionsLike)
	}
	if !reflect.DeepEqual(coreAssumptionsLike.LiteralGetEnvKeys, []string{"GITHUB_STEP_SUMMARY"}) {
		t.Fatalf("LiteralGetEnvKeys = %v", coreAssumptionsLike.LiteralGetEnvKeys)
	}

	impureInitCases := []struct {
		name string
		src  string
	}{
		{"direct_readFile", "initialize cfg : String ← IO.FS.readFile \"secret.txt\"\n"},
		{"builtin_readFile", "builtin_initialize cfg : String ← IO.FS.readFile \"secret.txt\"\n"},
		{"local_helper_fs", "private def readCfg : IO String := IO.FS.readFile \"cfg.txt\"\nprivate initialize cfg : String ← readCfg\n"},
		{"unseen_helper", "initialize ref ← helperCallingFS\n"},
		{"bare_mkRef", "open IO in initialize ref ← mkRef none\n"},
		{"nested_bind_in_mkRef", "private initialize ref : IO.Ref String ← IO.mkRef (← IO.FS.readFile \"secret.txt\")\n"},
		{"helper_arg_in_mkRef", "private initialize ref : IO.Ref String ← IO.mkRef (helper ())\n"},
		{"interpolated_string_in_mkRef", "private initialize ref : IO.Ref String ← IO.mkRef s!\"{x}\"\n"},
		{"trailing_bind_same_line", "private initialize ref : IO.Ref Nat ← IO.mkRef 0 >>= fun r => pure r\n"},
		{"trailing_bind_next_indented", "private initialize ref : IO.Ref Nat ← IO.mkRef 0\n  >>= fun r => pure r\n"},
		{"trailing_seq_same_line", "private initialize ref : IO.Ref Nat ← IO.mkRef 0; IO.FS.readFile \"x\"\n"},
		{"trailing_where_clause", "private initialize ref : IO.Ref Nat ← IO.mkRef 0\nwhere\n  x := 1\n"},
		{"initialize_do", "initialize do\n  pure ()\n"},
		{"mixed_pure_and_impure", "private initialize okRef : IO.Ref Bool ← IO.mkRef false\nprivate initialize badRef ← helperCallingFS\n"},
		{"shadow_namespace_io", "namespace IO\ndef mkRef (_ : α) := ()\nend IO\nprivate initialize r ← IO.mkRef none\n"},
		{"shadow_def_mkref", "private def mkRef (_ : Option Nat) : IO Unit := pure ()\nprivate initialize r ← IO.mkRef none\n"},
		{"shadow_renaming", "open Foo renaming a → b\nprivate initialize r ← IO.mkRef none\n"},
		{"type_tactic_in_init", "private initialize r : (by exact Nat) ← IO.mkRef 0\n"},
		{"attr_init", "@[init myInit] opaque x : Unit\n"},
		{"attr_multi_init", "@[inline, init myInit] opaque x : Unit\n"},
		{"attr_builtin_init", "@[builtin_init myInit] opaque x : Unit\n"},
		{"attribute_cmd_init", "attribute [init myInit] x\n"},
		{"getEnv_init", "private initialize v : Option String ← IO.getEnv \"SECRET\"\n"},
	}
	for _, tc := range impureInitCases {
		a := AnalyzeSource([]byte(tc.src))
		if !a.HasImpureInit || !a.HasOpaqueInit || !a.DefinesIOMetaprogram || !a.ExecutesAmbientIO() || !a.NeedsDirectNoCache() {
			t.Errorf("%s: expected impure+opaque init fail-closed, got %+v for %q", tc.name, a, tc.src)
		}
	}

	// Unnamed linter registration stays impure metaprogram, but NOT opaque/no-cache without ambient IO.
	unnamedLinter := AnalyzeSource([]byte("initialize Lean.Elab.Command.addLinter myLinter\n"))
	if !unnamedLinter.HasImpureInit || unnamedLinter.HasOpaqueInit || !unnamedLinter.DefinesIOMetaprogram {
		t.Fatalf("expected unnamed addLinter to set HasImpureInit/DefinesIOMetaprogram only: %+v", unnamedLinter)
	}
	if unnamedLinter.ExecutesAmbientIO() || unnamedLinter.NeedsDirectNoCache() {
		t.Fatalf("pure unnamed addLinter must remain cacheable/donor-linkable: %+v", unnamedLinter)
	}

	// Unnamed initialize alongside ambient IO stays fail-closed and exclusive.
	ambientLinter := AnalyzeSource([]byte("def probe := IO.FS.readFile \"x\"\ninitialize Lean.Elab.Command.addLinter probe\n"))
	if !ambientLinter.ExecutesAmbientIO() || !ambientLinter.NeedsDirectNoCache() {
		t.Fatalf("ambient unnamed addLinter must be fail-closed exclusive: %+v", ambientLinter)
	}

	// Pure quotation `macro` keeps DefinesMetaprogram=true but DefinesIOMetaprogram=false.
	pureMacro := AnalyzeSource([]byte(
		"local macro \"solve_it\" h:ident : tactic =>\n" +
			"  `(tactic| (unfold foo; cases $h:ident <;> simp))\n" +
			"macro \"prove_suite\" name:ident step:ident : tactic =>\n" +
			"  `(tactic| (\n" +
			"    unfold $name:ident\n" +
			"    repeat' (refine $step:ident ?_ ?_; · ((conv => lhs; arg 1; cbv); first | decide | cbv))\n" +
			"    rfl))\n",
	))
	if !pureMacro.DefinesMetaprogram || pureMacro.DefinesIOMetaprogram {
		t.Fatalf("pure quotation macros must keep DefinesMetaprogram=true, DefinesIOMetaprogram=false: %+v", pureMacro)
	}

	// Non-pure / dynamic / eval-quoting / antiquoting macros stay DefinesIOMetaprogram=true.
	for _, tc := range []struct {
		name string
		src  string
	}{
		{"macro_eval", "macro \"boom\" : command => `(command| #eval 1)\n"},
		{"macro_do", "macro \"dyn\" : command => do return ← Lean.Macro.throwUnsupported\n"},
		{"macro_fn_rhs", "macro \"dyn\" : command => myHelper\n"},
		{"macro_antiquot_expr", "macro \"dyn\" : command => `(command| $(mkBadCmd))\n"},
		{"macro_include_str", "macro \"inc\" : term => `(include_str \"secret.txt\")\n"},
		{"macro_gen_init", "macro \"gi\" : command => `(command|\n  initialize x ← IO.mkRef none\n)\n"},
		{"macro_rules", "macro_rules | `(foo) => `(1)\n"},
		{"attr_macro", "@[macro foo] def bar := ()\n"},
		{"attribute_cmd_elab", "attribute [local command_elab foo] bar\n"},
		{"simproc", "simproc [simp] myProc (_) := pure .continue\n"},
	} {
		a := AnalyzeSource([]byte(tc.src))
		if !a.DefinesIOMetaprogram {
			t.Errorf("%s: expected DefinesIOMetaprogram=true, got %+v", tc.name, a)
		}
	}

	// `macro_inline` is an inlining hint, not a macro definition.
	if a := AnalyzeSource([]byte("@[macro_inline] def f (x : Nat) := x\n")); a.DefinesMetaprogram || a.DefinesIOMetaprogram {
		t.Fatalf("@[macro_inline] must not trigger metaprogram taint: %+v", a)
	}

	// Compile-time execution keywords.
	for _, src := range []string{
		"run_cmd pure ()\n",
		"run_meta pure ()\n",
		"run_io pure ()\n",
		"theorem t : True := by run_tac pure ()\n",
		"#guard 1 + 1 == 2\n",
	} {
		if a := AnalyzeSource([]byte(src)); !a.HasEvalOrRunCmd || !a.NeedsDirectNoCache() {
			t.Fatalf("expected HasEvalOrRunCmd & NeedsDirectNoCache for %q, got %+v", src, a)
		}
	}
	if a := AnalyzeSource([]byte("#guard_msgs in #print axioms foo\n")); a.HasEvalOrRunCmd {
		t.Fatalf("#guard_msgs must not trigger HasEvalOrRunCmd: %+v", a)
	}
	if a := AnalyzeSource([]byte("def err_process_run_ioError : IO Unit := pure ()\n")); a.HasEvalOrRunCmd {
		t.Fatalf("identifier containing run_io must not trigger HasEvalOrRunCmd: %+v", a)
	}

	// Non-literal include_str/include_bin execute during elaboration even inside `def`.
	if a := AnalyzeSource([]byte("def f p := include_str p\n")); !a.ExecutesAmbientIO() || !a.NeedsDirectNoCache() {
		t.Fatalf("non-literal include_str must be fail-closed exclusive: %+v", a)
	}

	// `@[extern]` and `unsafe` are tracked as HasUnsafeOrExtern (cacheable until executed).
	extDef := AnalyzeSource([]byte("@[extern \"c_fn\"] opaque cFn : IO String\n"))
	if !extDef.HasUnsafeOrExtern || !extDef.HasAmbientSource() || extDef.ExecutesAmbientIO() || extDef.NeedsDirectNoCache() {
		t.Fatalf("bare @[extern] opaque must be ambient source without direct no-cache: %+v", extDef)
	}
	extEval := AnalyzeSource([]byte("@[extern \"c_fn\"] opaque cFn : IO String\n#eval cFn\n"))
	if !extEval.ExecutesAmbientIO() || !extEval.NeedsDirectNoCache() {
		t.Fatalf("@[extern] + #eval must be fail-closed exclusive: %+v", extEval)
	}

	// Regression probes covering verifier-reported lexer/attribute/shadow/open/getEnv gaps.
	for _, tc := range []struct {
		name string
		src  string
		want func(SourceAnalysis) bool
	}{
		{"multiline_attribute_init", "attribute\n  [init myInit] tag\n", func(a SourceAnalysis) bool { return a.HasImpureInit && a.HasOpaqueInit && a.ExecutesAmbientIO() }},
		{"multiline_attribute_extern", "attribute\n  [extern \"c\"] foo\n", func(a SourceAnalysis) bool { return a.HasUnsafeOrExtern }},
		{"multiline_attr_local_tactic", "@[local\n  tactic foo] def bar := ()\n", func(a SourceAnalysis) bool { return a.DefinesIOMetaprogram }},
		{"attr_cbv_simproc", "@[cbv_simproc] def s := ()\n", func(a SourceAnalysis) bool { return a.DefinesIOMetaprogram }},
		{"attr_builtin_delab", "@[builtin_delab app.x] def d := ()\n", func(a SourceAnalysis) bool { return a.DefinesIOMetaprogram }},
		{"macro_multiline_attr_init", "macro \"sneaky\" x:ident : command => `(command|\n  attribute\n    [init myInit] $x)\n", func(a SourceAnalysis) bool { return a.DefinesIOMetaprogram }},
		{"macro_gen_init_multiline", "macro \"gi\" : command => `(command|\n  initialize x ← IO.mkRef none\n  def z := 1)\n", func(a SourceAnalysis) bool { return a.DefinesIOMetaprogram }},
		{"shadow_univ_poly_mkref", "def IO.mkRef.{u} (_ : Option α) := IO.FS.readFile \"s\"\nprivate initialize r ← IO.mkRef none\n", func(a SourceAnalysis) bool { return a.HasOpaqueInit && a.ExecutesAmbientIO() }},
		{"shadow_guillemet_ns", "namespace «IO»\ndef mkRef (_ : α) := ()\nend «IO»\nprivate initialize r ← IO.mkRef none\n", func(a SourceAnalysis) bool { return a.HasOpaqueInit && a.ExecutesAmbientIO() }},
		{"shadow_guillemet_def", "def «mkRef» (_ : α) := ()\nprivate initialize r ← IO.mkRef none\n", func(a SourceAnalysis) bool { return a.HasOpaqueInit && a.ExecutesAmbientIO() }},
		{"shadow_export_multiline", "export\n  Shadow (IO)\nprivate initialize r ← IO.mkRef none\n", func(a SourceAnalysis) bool { return a.HasOpaqueInit && a.ExecutesAmbientIO() }},
		{"infix_bind_same_indent", "private initialize r : Unit ← IO.mkRef none\nandThenIO check\n", func(a SourceAnalysis) bool { return a.HasImpureInit && a.HasOpaqueInit }},
		{"unnamed_init_set_cwd", "initialize IO.Process.setCurrentDir \"/tmp\"\n", func(a SourceAnalysis) bool {
			return a.HasOpaqueInit && a.HasUnkeyedAmbientIO() && a.ExecutesAmbientIO()
		}},
		{"unnamed_init_arbitrary", "initialize extFn\n", func(a SourceAnalysis) bool { return a.HasImpureInit && a.HasOpaqueInit && a.ExecutesAmbientIO() }},
		{"unnamed_init_modify_ref", "initialize counter.modify (· + 1)\n", func(a SourceAnalysis) bool { return a.HasImpureInit && a.HasOpaqueInit && a.ExecutesAmbientIO() }},
		{"sequential_open_io_fs", "open IO in open FS in\ndef r := readFile \"secret.txt\"\n", func(a SourceAnalysis) bool { return a.HasUnkeyedAmbientIO() }},
		{"multiline_open_io_fs", "open\n  IO.FS in\ndef r := readFile \"secret.txt\"\n", func(a SourceAnalysis) bool { return a.HasUnkeyedAmbientIO() }},
		{"open_io_bare_current_dir", "open IO in def d := currentDir\n", func(a SourceAnalysis) bool { return a.HasUnkeyedAmbientIO() }},
		{"open_io_bare_dyn_getenv", "open IO in def e k := getEnv k\n", func(a SourceAnalysis) bool { return a.DynamicIOGetEnv && a.HasUnkeyedAmbientIO() }},
		{"paren_concat_getenv", "def e s := IO.getEnv (\"SECRET_\" ++ s)\n", func(a SourceAnalysis) bool { return a.DynamicIOGetEnv && len(a.LiteralGetEnvKeys) == 0 }},
		{"unsafe_eio", "def u := unsafeEIO x\n", func(a SourceAnalysis) bool { return a.HasUnkeyedAmbientIO() }},
		{"interp_string_io", "elab \"p\" : command => do let _ := s!\"{← IO.FS.readFile p}\"\n", func(a SourceAnalysis) bool { return a.HasUnkeyedAmbientIO() && a.ExecutesAmbientIO() }},
		{"raw_string_unbalanced_quote", "def a := r#\"x \" y\"#\nprivate initialize s ← IO.FS.readFile p\ndef b := r#\"z \" w\"#\n", func(a SourceAnalysis) bool {
			return a.HasUnkeyedAmbientIO() && a.HasOpaqueInit && a.ExecutesAmbientIO()
		}},
		{"raw_string_zero_hash_backslash", "def a := r\"C:\\\"\nprivate initialize s := IO.FS.readFile \"p\"\n", func(a SourceAnalysis) bool {
			return a.HasUnkeyedAmbientIO() && a.HasOpaqueInit && a.ExecutesAmbientIO()
		}},
		{"raw_string_zero_hash_hides_marker_inside", "def a := r\"IO.FS.readFile \\\" ++ \"-- /- x\"\n", func(a SourceAnalysis) bool {
			return !a.HasUnkeyedAmbientIO() && !a.ExecutesAmbientIO()
		}},
		{"raw_string_zero_hash_comment_token", "def a := r\"/- C:\\\"\n#eval IO.FS.readFile \"p\"\n", func(a SourceAnalysis) bool {
			return a.HasEvalOrRunCmd && a.HasUnkeyedAmbientIO() && a.ExecutesAmbientIO()
		}},
		{"raw_string_zero_hash_paren_inside", "open (IO) in def f := (r\"C:\\(\", IO.FS.readFile \"p\")\n", func(a SourceAnalysis) bool {
			return a.HasUnkeyedAmbientIO()
		}},
		{"raw_string_zero_hash_ident_prefixes", "def a := foo.r\"\\\" IO.FS.readFile\"\ndef b := x'r\"\\\" IO.FS.readFile\"\ndef c := x!r\"\\\" IO.FS.readFile\"\ndef d := x?r\"\\\" IO.FS.readFile\"\ndef e := `r\"\\\" IO.FS.readFile\"\ndef f := \u03b1r\"\\\" IO.FS.readFile\"\n", func(a SourceAnalysis) bool {
			return !a.HasUnkeyedAmbientIO()
		}},
		{"raw_string_zero_hash_empty_and_interp", "def a := r\"\"\ndef b := s!\"{r\"C:\\\"}\"\n#eval IO.FS.readFile \"p\"\n", func(a SourceAnalysis) bool {
			return a.HasEvalOrRunCmd && a.HasUnkeyedAmbientIO()
		}},
		{"guillemet_comment_marker", "def «x/-» := 1\n#eval IO.FS.readFile \"secret.txt\"\n", func(a SourceAnalysis) bool {
			return a.HasEvalOrRunCmd && a.HasUnkeyedAmbientIO() && a.ExecutesAmbientIO()
		}},
		{"module_linter_bare", "initialize addModuleLinter myModLinter\n", func(a SourceAnalysis) bool {
			return a.HasImpureInit && a.HasOpaqueInit && a.ExecutesAmbientIO() && a.NeedsDirectNoCache()
		}},
		{"module_linter_qualified", "initialize Lean.Elab.Command.addModuleLinter myModLinter\n", func(a SourceAnalysis) bool {
			return a.HasImpureInit && a.HasOpaqueInit && a.ExecutesAmbientIO() && a.NeedsDirectNoCache()
		}},
		{"module_linter_short_qual", "initialize Command.addModuleLinter myModLinter\n", func(a SourceAnalysis) bool {
			return a.HasImpureInit && a.HasOpaqueInit && a.ExecutesAmbientIO() && a.NeedsDirectNoCache()
		}},
		{"open_root_io_getenv", "open _root_.IO in def e k := getEnv k\n", func(a SourceAnalysis) bool {
			return a.DynamicIOGetEnv && a.HasUnkeyedAmbientIO()
		}},
		{"open_root_io_current_dir", "open _root_.IO in def d := currentDir\n", func(a SourceAnalysis) bool {
			return a.HasUnkeyedAmbientIO()
		}},
		{"open_root_io_fs", "open _root_.IO.FS in def r := readFile \"a\"\n", func(a SourceAnalysis) bool {
			return a.HasUnkeyedAmbientIO()
		}},
		{"open_root_io_process", "open _root_.IO.Process in def p := getCurrentDir\n", func(a SourceAnalysis) bool {
			return a.HasUnkeyedAmbientIO()
		}},
		{"open_root_system_filepath", "open _root_.System.FilePath in def d := readDir \".\"\n", func(a SourceAnalysis) bool {
			return a.HasUnkeyedAmbientIO()
		}},
		{"open_io_fs_handle", "open IO.FS.Handle in def h := mk \"a\" .read\n", func(a SourceAnalysis) bool {
			return a.HasUnkeyedAmbientIO()
		}},
		{"open_root_io_fs_handle", "open _root_.IO.FS.Handle in def h := mk \"a\" .read\n", func(a SourceAnalysis) bool {
			return a.HasUnkeyedAmbientIO()
		}},
		{"open_io_then_fs_handle", "open IO in open FS.Handle in def h := mk \"a\" .read\n", func(a SourceAnalysis) bool {
			return a.HasUnkeyedAmbientIO()
		}},
		{"open_io_fs_then_handle", "open IO.FS in open Handle in def h := mk \"a\" .read\n", func(a SourceAnalysis) bool {
			return a.HasUnkeyedAmbientIO()
		}},
		{"open_io_prim", "open IO.Prim in def e := getEnv \"K\"\n", func(a SourceAnalysis) bool {
			return a.HasUnkeyedAmbientIO()
		}},
		{"open_root_io_prim", "open _root_.IO.Prim in def t := monoMsNow\n", func(a SourceAnalysis) bool {
			return a.HasUnkeyedAmbientIO()
		}},
		{"io_prim_getenv", "def e := IO.Prim.getEnv \"K\"\n", func(a SourceAnalysis) bool {
			return a.HasUnkeyedAmbientIO()
		}},
		{"io_prim_handle_mk", "def h := IO.Prim.Handle.mk \"a\" .read\n", func(a SourceAnalysis) bool {
			return a.HasUnkeyedAmbientIO()
		}},
		{"io_prim_readdir", "def d := IO.Prim.readDir \".\"\n", func(a SourceAnalysis) bool {
			return a.HasUnkeyedAmbientIO()
		}},
		{"io_prim_realpath", "def p := IO.Prim.realPath \".\"\n", func(a SourceAnalysis) bool {
			return a.HasUnkeyedAmbientIO()
		}},
		{"io_prim_random", "def r := IO.Prim.getRandomBytes 8\n", func(a SourceAnalysis) bool {
			return a.HasUnkeyedAmbientIO()
		}},
		{"io_prim_monoms", "def t := IO.Prim.monoMsNow\n", func(a SourceAnalysis) bool {
			return a.HasUnkeyedAmbientIO()
		}},
		{"filepath_symlink_metadata_dot", "elab \"checkInput\" : command => do\n  let info ← (\"input.txt\" : System.FilePath).symlinkMetadata\n  if info.byteSize > 0 then throwError \"Expected empty input\"\n", func(a SourceAnalysis) bool {
			return a.HasRelativeIO && a.HasUnkeyedAmbientIO() && a.ExecutesAmbientIO() && a.NeedsDirectNoCache()
		}},
		{"filepath_symlink_metadata_qual", "def m := System.FilePath.symlinkMetadata \".\"\n", func(a SourceAnalysis) bool {
			return a.HasUnkeyedAmbientIO()
		}},
		{"open_filepath_symlink_metadata", "open _root_.System.FilePath in def m := symlinkMetadata \".\"\n", func(a SourceAnalysis) bool {
			return a.HasUnkeyedAmbientIO()
		}},
		{"io_process_force_exit", "def x := IO.Process.forceExit 1\n", func(a SourceAnalysis) bool {
			return a.HasUnkeyedAmbientIO()
		}},
		{"open_root_io_fs_pure_no_false_positive", "open _root_.IO.FS\ndef fmtPath (p : System.FilePath) (currentDir : String) : String := p.toString ++ currentDir\n", func(a SourceAnalysis) bool {
			return !a.HasUnkeyedAmbientIO()
		}},
	} {
		a := AnalyzeSource([]byte(tc.src))
		if !tc.want(a) {
			t.Errorf("%s: unexpected analysis %+v for %q", tc.name, a, tc.src)
		}
	}
}

func TestPrintRequiresFullProofs(t *testing.T) {
	if a := AnalyzeSource([]byte("import Example\n#print axioms foo\n#guard_msgs in #print Example.thm\n")); !a.InspectsAxioms || !a.NeedsDirectNoCache() {
		t.Fatal("#print needs full proofs from imported modules")
	}
	if a := AnalyzeSource([]byte("#print /- comment -/ axioms foo\n")); !a.InspectsAxioms || a.NeedsDirectNoCache() {
		t.Fatal("#print axioms can reuse results keyed by axiom sets")
	}
	if AnalyzeSource([]byte("-- #print ignored\ndef s := \"#print ignored\"\n")).InspectsAxioms {
		t.Fatal("comments and strings must not require full proofs")
	}
	for _, src := range []string{
		"def f := Lean.collectAxiomsCore `foo\n",
		"def f := collectAxiomsCore `foo\n",
		"def f (x : Lean.CollectedAxioms) := x.axioms\n",
	} {
		if !AnalyzeSource([]byte(src)).InspectsAxioms {
			t.Fatalf("expected InspectsAxioms for %q", src)
		}
	}
	if AnalyzeSource([]byte("-- collectAxiomsCore\ndef s := \"CollectedAxioms\"\n")).InspectsAxioms {
		t.Fatal("commented or quoted Lean 4.38 axiom tokens must not trigger InspectsAxioms")
	}
}
