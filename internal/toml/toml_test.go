package toml

import (
	"reflect"
	"testing"
)

func TestParseTOMLMapFeatures(t *testing.T) {
	input := `
name = "demo-pkg"
moreLeanArgs = ["-DautoImplicit=false"]
leanOptions = { weak.linter.style.header = true, "linter.quoted.opt" = -42, "pp.max" = 1_000 }

[[lean_lib]]
name = "DemoPkg"
globs = ["DemoPkg.*"]
`
	got, err := ParseMap([]byte(input))
	if err != nil {
		t.Fatalf("ParseMap: %v", err)
	}
	if got["name"] != "demo-pkg" {
		t.Fatalf("name = %v", got["name"])
	}
	opts, ok := got["leanOptions"].(map[string]any)
	if !ok {
		t.Fatalf("leanOptions type %T", got["leanOptions"])
	}
	weak := opts["weak"].(map[string]any)["linter"].(map[string]any)["style"].(map[string]any)
	if weak["header"] != true {
		t.Fatalf("nested dotted bool = %#v", weak)
	}
	if opts["linter.quoted.opt"] != int64(-42) {
		t.Fatalf("quoted negative int = %#v", opts["linter.quoted.opt"])
	}
	if opts["pp.max"] != uint64(1000) {
		t.Fatalf("underscored uint = %#v", opts["pp.max"])
	}
	libs, ok := got["lean_lib"].([]any)
	if !ok || len(libs) != 1 {
		t.Fatalf("lean_lib = %#v", got["lean_lib"])
	}
	wantGlobs := []any{"DemoPkg.*"}
	if !reflect.DeepEqual(libs[0].(map[string]any)["globs"], wantGlobs) {
		t.Fatalf("globs = %#v", libs[0])
	}
}

func TestParseMapValidNumbersAndTables(t *testing.T) {
	input := `
zero = 0
negZero = -0
posInt = +42
hexInt = 0x1a_2b
octInt = 0o7_55
binInt = 0b1010_0101
flt = 3.14
sci = 1e5
posInf = +inf
negNan = -nan

[a.b]
x = 1

[a]
y = 2

[[lean_lib]]
name = "A"
[lean_lib.leanOptions]
autoImplicit = false

[[lean_lib]]
name = "B"
[lean_lib.leanOptions]
autoImplicit = true
`
	got, err := ParseMap([]byte(input))
	if err != nil {
		t.Fatalf("ParseMap: %v", err)
	}
	if got["zero"] != uint64(0) || got["negZero"] != uint64(0) || got["posInt"] != uint64(42) {
		t.Fatalf("decimal ints = %#v %#v %#v", got["zero"], got["negZero"], got["posInt"])
	}
	if got["hexInt"] != uint64(0x1a2b) || got["octInt"] != uint64(0o755) || got["binInt"] != uint64(0b10100101) {
		t.Fatalf("prefixed ints = %#v %#v %#v", got["hexInt"], got["octInt"], got["binInt"])
	}
	if got["flt"] != float64(3.14) || got["sci"] != float64(1e5) {
		t.Fatalf("floats = %#v %#v", got["flt"], got["sci"])
	}
	a := got["a"].(map[string]any)
	if a["y"] != uint64(2) || a["b"].(map[string]any)["x"] != uint64(1) {
		t.Fatalf("super-table = %#v", a)
	}
	libs := got["lean_lib"].([]any)
	if len(libs) != 2 {
		t.Fatalf("lean_lib len = %d, want 2", len(libs))
	}
	if libs[0].(map[string]any)["leanOptions"].(map[string]any)["autoImplicit"] != false ||
		libs[1].(map[string]any)["leanOptions"].(map[string]any)["autoImplicit"] != true {
		t.Fatalf("lean_lib options = %#v", libs)
	}
}

func TestParseMapRejectsInvalidSyntax(t *testing.T) {
	cases := []struct {
		name  string
		input string
	}{
		{"trailing after value", "a = 1 b = 2\n"},
		{"trailing after table header", "[t] x = 1\n"},
		{"trailing after array table header", "[[t]] x = 1\n"},
		{"unknown bare token", "autoImplicit = flase\n"},
		{"capitalized bool", "precompileModules = True\n"},
		{"empty value at newline", "a =\nb = 1\n"},
		{"empty value before comment", "a = # comment\n"},
		{"empty value at eof", "a = "},
		{"leading zero int", "n = 010\n"},
		{"double zero int", "n = 00\n"},
		{"signed leading zero int", "n = +01\n"},
		{"double underscore int", "n = 1__0\n"},
		{"leading underscore int", "n = _1\n"},
		{"trailing underscore int", "n = 1_\n"},
		{"hex leading underscore", "n = 0x_1\n"},
		{"uppercase hex prefix", "n = 0X10\n"},
		{"hex float", "n = 0x1p2\n"},
		{"duplicate key", "a = 1\na = 2\n"},
		{"duplicate dotted key", "a.b = 1\na.b = 2\n"},
		{"duplicate inline table key", "t = { a = 1, a = 2 }\n"},
		{"duplicate table header", "[t]\na = 1\n[t]\nb = 2\n"},
		{"duplicate subtable under same array table", "[[lib]]\n[lib.opts]\na = 1\n[lib.opts]\nb = 2\n"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got, err := ParseMap([]byte(tc.input)); err == nil {
				t.Fatalf("ParseMap(%q) = %#v, want error", tc.input, got)
			}
		})
	}
}

func TestMultilineOpeningNewline(t *testing.T) {
	for _, delim := range []string{`"""`, `'''`} {
		for _, newline := range []string{"\n", "\r\n"} {
			want := newline + "  body" + newline
			got, err := ParseMap([]byte("key = " + delim + newline + want + delim))
			if err != nil || got["key"] != want {
				t.Errorf("opening %q: got %q, %v; want %q", delim+newline, got["key"], err, want)
			}
		}
	}
}
