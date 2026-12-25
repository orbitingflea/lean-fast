package lakefile

import (
	"reflect"
	"testing"
)

func TestScanDynamicLakefileHintsEdgeCases(t *testing.T) {
	// BOM + CRLF + brace syntax + nested block comment before declaration + `/-` in string literal after comment + meta if/else.
	src := "\xEF\xBB\xBFpackage \u00abmy-pkg\u00bb where\r\n" +
		"  srcDir := \"src\"\r\n" +
		"/- header -/ def dummy := \"/-\"\r\n" +
		"require \"leanprover-community\" / batteries\r\n" +
		"meta if \"then\" == \"else\" then\r\n" +
		"  require alpha\r\n" +
		"else\r\n" +
		"  require beta\r\n" +
		"@[default_target] lean_exe cache { root := `\u00abCache\u00bb.Main, srcDir := \"tools\" }\r\n"
	h := ScanDynamicHints([]byte(src))
	if h.PkgName != "my-pkg" || h.PkgSrcDir != "src" || len(h.CacheExes) == 0 {
		t.Fatalf("unexpected hints: %+v", h)
	}
	wantReq := []string{"batteries", "alpha", "beta"}
	if !reflect.DeepEqual(h.Requires, wantReq) {
		t.Fatalf("requires = %v, want %v", h.Requires, wantReq)
	}
	if len(h.CacheExes) != 1 || h.CacheExes[0].Root != "\u00abCache\u00bb.Main" || h.CacheExes[0].SrcDir != "tools" {
		t.Fatalf("cacheExes = %+v", h.CacheExes)
	}

	// Truncated / malformed literals must terminate cleanly without panic.
	_ = ScanDynamicHints([]byte("def a := \"unterminated\n@[unclosed\nrequire \u00abunclosed\ndef b := r##\"nope"))
}

func TestScanDynamicLakefileHintsMetaIfVariants(t *testing.T) {
	cases := []struct {
		name     string
		src      string
		wantReqs []string
		wantExe  bool
		wantRoot string
	}{
		{
			name: "then_do_and_else_do",
			src: "meta if cond then do\n" +
				"  require a from git \"https://example.com/a\"\n" +
				"  lean_exe cache where\n" +
				"    root := `Cache.Main\n" +
				"else do\n" +
				"  require b\n" +
				"  require c\n",
			wantReqs: []string{"a", "b", "c"},
			wantExe:  true,
			wantRoot: "Cache.Main",
		},
		{
			name: "indented_do_blocks",
			src: "meta if cond then\n" +
				"  do\n" +
				"    require d\n" +
				"    require e\n" +
				"else\n" +
				"  do\n" +
				"    require f\n",
			wantReqs: []string{"d", "e", "f"},
		},
		{
			name: "unindented_single_command_then_and_else",
			src: "meta if cond then\n" +
				"require g from git \"https://example.com/g\"\n" +
				"else\n" +
				"require h from git \"https://example.com/h\"\n",
			wantReqs: []string{"g", "h"},
		},
		{
			name: "unindented_do_lines",
			src: "meta if cond then\n" +
				"do\n" +
				"  require n1\n" +
				"else\n" +
				"do\n" +
				"  require n2\n",
			wantReqs: []string{"n1", "n2"},
		},
		{
			name: "else_meta_if_chain_indented",
			src: "meta if c1 then\n" +
				"  require r1\n" +
				"else meta if c2 then\n" +
				"  require r2\n" +
				"else\n" +
				"  require r3\n",
			wantReqs: []string{"r1", "r2", "r3"},
		},
		{
			name: "else_meta_if_chain_unindented",
			src: "meta if c1 then\n" +
				"require u1\n" +
				"else meta if c2 then\n" +
				"require u2\n" +
				"else\n" +
				"require u3\n",
			wantReqs: []string{"u1", "u2", "u3"},
		},
		{
			name: "else_meta_if_with_do_blocks",
			src: "meta if c1 then do\n" +
				"  require d1\n" +
				"else meta if c2 then do\n" +
				"  require d2\n" +
				"else do\n" +
				"  require d3\n",
			wantReqs: []string{"d1", "d2", "d3"},
		},
		{
			name:     "inline_chain_and_inline_do",
			src:      "meta if c1 then do require i1\nelse meta if c2 then require i2 else require i3\n",
			wantReqs: []string{"i1", "i2", "i3"},
		},
		{
			name: "nested_meta_if_in_then",
			src: "meta if c1 then\n" +
				"  meta if c2 then\n" +
				"    require inner\n" +
				"  else\n" +
				"    require innerElse\n" +
				"else\n" +
				"  require outerElse\n",
			wantReqs: []string{"inner", "innerElse", "outerElse"},
		},
		{
			name:     "dotted_field_not_keyword",
			src:      "meta if cfg.then = cfg.else then require okdep\n",
			wantReqs: []string{"okdep"},
		},
		{
			name: "stray_else_ignored",
			src: "abbrev x := 1\n" +
				"else\n" +
				"  require bogus\n",
			wantReqs: nil,
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			h := ScanDynamicHints([]byte(tc.src))
			if !reflect.DeepEqual(h.Requires, tc.wantReqs) {
				t.Fatalf("requires = %v, want %v", h.Requires, tc.wantReqs)
			}
			if (len(h.CacheExes) > 0) != tc.wantExe {
				t.Fatalf("hasCacheExe = %v, want %v", len(h.CacheExes) > 0, tc.wantExe)
			}
			if tc.wantRoot != "" && (len(h.CacheExes) != 1 || h.CacheExes[0].Root != tc.wantRoot) {
				t.Fatalf("cacheExes = %+v, want root %q", h.CacheExes, tc.wantRoot)
			}
		})
	}
}

func TestScanDynamicLakefileHintsCommentAndLiteralGuards(t *testing.T) {
	// 1. Multi-line string, raw string, interpolated string with comment brace, and `--` line
	//    comment containing `/-` must NOT corrupt block-comment depth or dedent `where` fields.
	src := "" +
		"def s := \"\n/-\n\"\n" +
		"def rs := r#\"\n/-\n\"#\n" +
		"def rz := r\"C:\\\"\n" +
		"def is := s!\"{ /- } -/ 1 }\n/-\n\"\n" +
		"-- line comment with /- unclosed\n" +
		"package mypkg where\n" +
		"/- col0 comment\nspanning -/ srcDir := \"src\"\n" +
		"/- leadA -/ /- leadB -/ lean_exe cache where\n" +
		"/- inline doc -/  root := `Cache.Main\n"
	h := ScanDynamicHints([]byte(src))
	if h.PkgName != "mypkg" || h.PkgSrcDir != "src" || len(h.CacheExes) == 0 {
		t.Fatalf("unexpected hints: %+v", h)
	}
	if len(h.CacheExes) != 1 || h.CacheExes[0].Root != "Cache.Main" {
		t.Fatalf("cacheExes = %+v, want root Cache.Main", h.CacheExes)
	}

	// 2. Realistic multi-dependency dynamic lakefile with Reservoir scope syntax, backslash-newline
	//    string continuation, doc comments, cache-test exe name, and `post_update` block.
	realStyle := "" +
		"import Lake\nopen Lake DSL\n" +
		"/-!\n## Dependencies\n-/\n" +
		"require \"leanprover-community\" / \"batteries\" @ git \"main\"\n" +
		"require \"leanprover-community\" / \"Qq\" @ git \"master\"\n" +
		"require \"leanprover-community\" / \"proofwidgets\" @ git \"main\"\n" +
		"  with NameMap.empty.insert `errorOnBuild\n" +
		"    \"line one \\\n" +
		"    line two\"\n" +
		"abbrev opts := #[(`pp.fun, true)]\n" +
		"package mathlib where\n" +
		"  testDriver := \"MathlibTest\"\n" +
		"@[default_target]\n" +
		"lean_lib Mathlib where\n" +
		"  leanOptions := opts\n" +
		"lean_lib Cache where\n" +
		"  allowNonModules := true\n" +
		"lean_exe cache where\n" +
		"  root := `Cache.Main\n" +
		"lean_exe \u00abcache-test\u00bb where\n" +
		"  root := `Cache.Test\n" +
		"post_update pkg do\n" +
		"  IO.println s!\"cache: \\\n" +
		"    {pkg.baseName}\"\n"
	h2 := ScanDynamicHints([]byte(realStyle))
	wantReq := []string{"batteries", "Qq", "proofwidgets"}
	if h2.PkgName != "mathlib" || len(h2.CacheExes) == 0 || !reflect.DeepEqual(h2.Requires, wantReq) {
		t.Fatalf("real-style hints = %+v, want pkg=mathlib hasCacheExe=true reqs=%v", h2, wantReq)
	}
	if len(h2.CacheExes) != 1 || h2.CacheExes[0].Root != "Cache.Main" {
		t.Fatalf("real-style cacheExes = %+v, want single Cache.Main", h2.CacheExes)
	}
	if !reflect.DeepEqual(h2.LibNames, []string{"Mathlib"}) {
		t.Fatalf("real-style libNames = %v, want [Mathlib]", h2.LibNames)
	}
}
