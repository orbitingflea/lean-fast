package leanlex

import (
	"reflect"
	"testing"
	"unicode/utf8"
)

func TestParseLeanStringAtHexAndStringGap(t *testing.T) {
	cases := []struct {
		name string
		src  string
		want string
	}{
		{"basic_escapes", `"a\nb\rc\td\"\\'"`, "a\nb\rc\td\"\\'"},
		{"string_gap_lf", "\"hello\\\n    world\"", "helloworld"},
		{"string_gap_crlf", "\"hello\\\r\n\t  world\"", "helloworld"},
		{"hex_ascii", `"\x41"`, "A"},
		{"hex_high_utf8", `"\xe9"`, "\u00e9"},
		{"hex_0x80_utf8", `"\x80"`, "\u0080"},
		{"unicode_escape", `"\u03b1"`, "α"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got, end, ok := ParseLeanStringAt(tc.src, 0)
			if !ok || end != len(tc.src) {
				t.Fatalf("ParseLeanStringAt(%q) = (%q, %d, %v), want ok end=%d", tc.src, got, end, ok, len(tc.src))
			}
			if !utf8.ValidString(got) || got != tc.want {
				t.Fatalf("ParseLeanStringAt(%q) = %q (%x), want %q (%x)", tc.src, got, []byte(got), tc.want, []byte(tc.want))
			}
		})
	}
}

func TestLeanIdentifierBoundaries(t *testing.T) {
	for _, prefix := range []string{"α", "x₁", "x'", "f!", "f?", "!x"} {
		if _, ok := ScanCharLiteralEnd(prefix+"'a'", len(prefix)); ok {
			t.Errorf("treated a prime in %s'a' as a character literal", prefix)
		}
	}
	if end, ok := ScanCharLiteralEnd("←'α'", len("←")); !ok || end != len("←'α'") {
		t.Error("missed character literal after an operator")
	}
	if a := AnalyzeSource([]byte("αrun_cmd native_decide' IO.FS.readFileα IO.getEnv' k")); a.HasEvalOrRunCmd || a.HasNativeDecide || a.HasUnkeyedAmbientIO() {
		t.Errorf("matched part of an identifier: %+v", a)
	}
	if a := AnalyzeSource([]byte("#eval_unsafe\n#print_macro\n#my_attribute [init f] x\n#eval_msgs\n")); a.HasEvalOrRunCmd || a.HasUnsafeOrExtern || a.DefinesMetaprogram || a.HasImpureInit {
		t.Errorf("hash command name leaked inner keyword or matched extended command: %+v", a)
	}
	for _, cmd := range []string{
		"#eval! 1",
		`#eval!IO.FS.readFile "input.txt"`,
		"#eval1 + 2",
		"#evalIO.monoMsNow",
		"#guard!false",
		"#guard.true",
		"#guard'a' == 'a'",
		"#guard1 == 1",
		"#guard(true)",
		"#guardtrue",
	} {
		if a := AnalyzeSource([]byte(cmd)); !a.HasEvalOrRunCmd || !a.NeedsDirectNoCache() {
			t.Errorf("missed evaluation in %q: %+v", cmd, a)
		}
	}
	for _, cmd := range []string{"#guard_msgs in #check 1", "#guard_expr 1 = 1", "#guard_panic in #check 1", "#eval_msgs 1"} {
		if a := AnalyzeSource([]byte(cmd)); a.HasEvalOrRunCmd {
			t.Errorf("false positive HasEvalOrRunCmd in %q: %+v", cmd, a)
		}
	}

	if a := AnalyzeSource([]byte("#evalIO.monoMsNow\n")); !a.HasEvalOrRunCmd || !a.HasUnkeyedAmbientIO() || !a.ExecutesAmbientIO() || !a.NeedsDirectNoCache() {
		t.Errorf("missed #evalIO.monoMsNow evaluation/ambient IO: %+v", a)
	}

	if a := AnalyzeSource([]byte("#eval!IO.getEnv key\n")); !a.DynamicIOGetEnv || !a.HasUnkeyedAmbientIO() || !a.ExecutesAmbientIO() || !a.NeedsDirectNoCache() {
		t.Errorf("missed dynamic IO.getEnv after #eval!: %+v", a)
	}
	if a := AnalyzeSource([]byte("#eval!IO.getEnv \"MY_VAR\"\n")); a.DynamicIOGetEnv || !reflect.DeepEqual(a.LiteralGetEnvKeys, []string{"MY_VAR"}) {
		t.Errorf("missed literal IO.getEnv after #eval!: %+v", a)
	}
	for _, src := range []string{
		"#eval!IO.currentDir\n",
		"#eval!unsafeIO x\n",
		"#eval!include_str path\n",
		"#guard!IO.getEnv key\n",
		"open IO in #eval!getEnv key\n",
		"open IO in #eval!currentDir\n",
		"open IO.FS in #eval!readFile \"a\"\n",
		"def f (p : System.FilePath) := !IO.FS.pathExists p\n",
	} {
		if a := AnalyzeSource([]byte(src)); !a.HasUnkeyedAmbientIO() {
			t.Errorf("missed ambient IO in %q: %+v", src, a)
		}
	}
	if a := AnalyzeSource([]byte("#eval!r\"IO.FS.readFile\"\n")); a.HasUnkeyedAmbientIO() {
		t.Errorf("raw string after #eval! must mask contents: %+v", a)
	}
	if a := AnalyzeSource([]byte("#eval!x!r\"\\\" IO.FS.readFile\"\n")); a.HasUnkeyedAmbientIO() {
		t.Errorf("identifier x!r after #eval! must not start raw string: %+v", a)
	}
	if a := AnalyzeSource([]byte("private initialize r : (#guard!false) ← IO.mkRef 0\n")); a.HasPureInit || !a.HasOpaqueInit {
		t.Errorf("initialize type with #guard!false must not be classified pure: %+v", a)
	}
	if a := AnalyzeSource([]byte("private initialize r : (#eval!1) ← IO.mkRef 0\n")); a.HasPureInit || !a.HasOpaqueInit {
		t.Errorf("initialize type with #eval!1 must not be classified pure: %+v", a)
	}
}

func TestPrintCommandBoundaries(t *testing.T) {
	for _, tc := range []struct {
		src            string
		axioms, proofs bool
	}{
		{"#print /- gap -/ sig Foo.bar", false, false},
		{"#print sig t\n#print axioms u", true, false},
		{"#print axioms t\n#print sig u", true, false},
		{"#print sig t\n#print u", true, true},
		{"#print sig", true, true},
		{"#print sig\ninclude h", true, true},
		{"#print sig\n  omit h", true, true},
		{"#print sig\nderiving instance Repr for Unit", true, true},
		{"#print sig\nrecall foo : Nat", true, true},
		{"#print sig\nrecall? foo", true, true},
		{"#print axioms\nderiving instance Repr for Unit", true, true},
		{"#print sig\nassert_not_exists foo", true, true},
		{"#print sig\nseal foo", true, true},
		{"#print sig «deriving»", false, false},
		{"#print sig «recall»", false, false},
		{"#printaxioms'", true, true},
		{"#print axioms\ntheorem foo : True := True.intro", true, true},
		{"#print sig\n  «foo»", false, false},
		{"#print axioms'", true, true},
		{"#print axiomsα", true, true},
		{"#print axioms₁", true, true},
		{"#print sig'", true, true},
		{"#print sigπ", true, true},
		{"#print sig.foo", true, true},
		{"#print sig?", true, true},
	} {
		a := AnalyzeSource([]byte(tc.src))
		if a.InspectsAxioms != tc.axioms || a.PrintsProofs != tc.proofs || a.NeedsDirectNoCache() != tc.proofs {
			t.Errorf("%q: axioms=%v proofs=%v bypass=%v", tc.src, a.InspectsAxioms, a.PrintsProofs, a.NeedsDirectNoCache())
		}
	}
}
