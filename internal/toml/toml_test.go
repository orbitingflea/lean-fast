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
