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

func TestParseMapRejectsInvalidTOML(t *testing.T) {
	cases := []struct {
		name  string
		input string
	}{
		{"trailing_after_value", "a = 1 b = 2\n"},
		{"trailing_after_table", "[t] x = 1\n"},
		{"trailing_after_array_table", "[[t]] x = 1\n"},
		{"empty_value_newline", "a = \n"},
		{"empty_value_comment", "a = # comment\n"},
		{"unknown_bare_word", "autoImplicit = flase\n"},
		{"capitalized_bool", "precompileModules = True\n"},
		{"leading_zero_int", "n = 010\n"},
		{"double_zero_int", "n = 00\n"},
		{"signed_leading_zero", "n = +01\n"},
		{"consecutive_underscore", "n = 1__0\n"},
		{"leading_underscore", "n = _1\n"},
		{"trailing_underscore", "n = 1_\n"},
		{"prefix_underscore", "n = 0x_1\n"},
		{"signed_hex", "n = -0x1\n"},
		{"uppercase_hex_prefix", "n = 0X1\n"},
		{"float_dot_underscore", "n = 1._0\n"},
		{"float_underscore_dot", "n = 1_.0\n"},
		{"duplicate_root_key", "a = 1\na = 2\n"},
		{"duplicate_inline_key", "t = { a = 1, a = 2 }\n"},
		{"repeated_table", "[t]\na = 1\n[t]\nb = 2\n"},
		{"redefine_dotted_table", "a.b = 1\n[a]\nc = 2\n"},
		{"reopen_explicit_via_dotted", "[a.b]\nx = 1\n[a]\nb.y = 2\n"},
		{"extend_inline_table", "t = { a = 1 }\n[t]\nb = 2\n"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got, err := ParseMap([]byte(tc.input)); err == nil {
				t.Fatalf("ParseMap(%q) succeeded with %#v, want error", tc.input, got)
			}
		})
	}
}

func TestParseMapValidTOMLEdgeCases(t *testing.T) {
	input := `
z = 0
pz = +0
mz = -0
hex = 0xdead_beef
oct = 0o755
bin = 0b1010_0101
flt = 3.14_15
exp = 1e6
a.b = 1
a.c = 2

[parent.child]
x = 1

[parent]
y = 2

[dates]
d = 2024-01-02
ts = 1979-05-27T07:32:00Z
ts_space = 1979-05-27 07:32:00-07:00
lt = 07:32:00.5
`
	got, err := ParseMap([]byte(input))
	if err != nil {
		t.Fatalf("ParseMap valid edge cases: %v", err)
	}
	dates := got["dates"].(map[string]any)
	if dates["d"] != "2024-01-02" || dates["ts"] != "1979-05-27T07:32:00Z" || dates["ts_space"] != "1979-05-27 07:32:00-07:00" || dates["lt"] != "07:32:00.5" {
		t.Fatalf("dates = %#v", dates)
	}
	if got["z"] != uint64(0) || got["pz"] != uint64(0) || got["mz"] != uint64(0) {
		t.Fatalf("zeros = %v %v %v", got["z"], got["pz"], got["mz"])
	}
	if got["hex"] != uint64(0xdeadbeef) || got["oct"] != uint64(0o755) || got["bin"] != uint64(0b10100101) {
		t.Fatalf("bases = %v %v %v", got["hex"], got["oct"], got["bin"])
	}
	if got["flt"] != float64(3.1415) || got["exp"] != float64(1e6) {
		t.Fatalf("floats = %v %v", got["flt"], got["exp"])
	}
	parent := got["parent"].(map[string]any)
	if parent["y"] != uint64(2) || parent["child"].(map[string]any)["x"] != uint64(1) {
		t.Fatalf("parent = %#v", parent)
	}
}
