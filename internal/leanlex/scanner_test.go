package leanlex

import (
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
	for _, prefix := range []string{"α", "x₁", "x'", "f!", "f?"} {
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
	for _, cmd := range []string{"#eval! 1", `#eval!IO.FS.readFile "input.txt"`, "#eval1 + 2"} {
		if a := AnalyzeSource([]byte(cmd)); !a.HasEvalOrRunCmd || !a.NeedsDirectNoCache() {
			t.Errorf("missed evaluation in %q", cmd)
		}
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
