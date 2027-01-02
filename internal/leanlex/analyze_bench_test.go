package leanlex

import (
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
)

var benchAnalysisSink SourceAnalysis

func syntheticLargeLeanSource(lines int) []byte {
	var b strings.Builder
	b.Grow(lines * 64)
	b.WriteString("import Std.Data.HashMap\nnamespace Bench.Demo\n")
	for i := 0; i < lines; i++ {
		b.WriteString("theorem demo_lemma_")
		b.WriteString(strings.Repeat("a", (i%7)+1))
		b.WriteString(" (x y : Nat) (h : x = y) : x + 1 = y + 1 := by simp [h]\n")
	}
	b.WriteString("end Bench.Demo\n")
	return []byte(b.String())
}

func BenchmarkAnalyzeSourceSynthetic(b *testing.B) {
	for _, tc := range []struct {
		name  string
		lines int
	}{
		{"small_4KB", 60},
		{"medium_64KB", 950},
		{"large_512KB", 7600},
	} {
		src := syntheticLargeLeanSource(tc.lines)
		b.Run(tc.name, func(b *testing.B) {
			b.SetBytes(int64(len(src)))
			b.ReportAllocs()
			b.ResetTimer()
			var sink SourceAnalysis
			for i := 0; i < b.N; i++ {
				sink = AnalyzeSource(src)
			}
			benchAnalysisSink = sink
		})
	}
}

func BenchmarkAnalyzeSourceRealStd(b *testing.B) {
	home, err := os.UserHomeDir()
	if err != nil {
		b.Skip("no home dir")
	}
	matches, _ := filepath.Glob(filepath.Join(home, ".elan", "toolchains", "*", "src", "lean", "Std"))
	if len(matches) == 0 {
		b.Skip("local Lean Std sources not installed")
	}
	stdDir := matches[0]
	var files [][]byte
	var totalBytes int64
	_ = filepath.WalkDir(stdDir, func(path string, d os.DirEntry, err error) error {
		if err != nil || d.IsDir() || !strings.HasSuffix(path, ".lean") {
			return nil
		}
		raw, rErr := os.ReadFile(path)
		if rErr != nil {
			return nil
		}
		files = append(files, raw)
		totalBytes += int64(len(raw))
		return nil
	})
	if len(files) == 0 {
		b.Skip("no .lean files in Std")
	}
	b.SetBytes(totalBytes)
	b.ReportAllocs()
	b.ResetTimer()
	var sink SourceAnalysis
	for i := 0; i < b.N; i++ {
		for _, src := range files {
			sink = AnalyzeSource(src)
		}
	}
	benchAnalysisSink = sink
}

func TestAnalyzeSourceSinglePassEdgeCases(t *testing.T) {
	cases := []struct {
		name string
		src  string
		want SourceAnalysis
	}{
		{
			name: "open_IO_after_bare_getEnv",
			src:  "def f (k : String) := getEnv k\nopen IO",
			want: SourceAnalysis{DynamicIOGetEnv: true, HasRelativeIO: true},
		},
		{
			name: "namespace_IO_after_initialize",
			src:  "initialize x : IO.Ref Nat ← IO.mkRef 0\nnamespace IO",
			want: SourceAnalysis{
				HasImpureInit: true, HasOpaqueInit: true, ShadowsInitAlloc: true,
				DefinesMetaprogram: true, DefinesIOMetaprogram: true,
			},
		},
		{
			name: "guillemet_opened_fs_readFile",
			src:  `open IO.FS in def f := «readFile» "a"`,
			want: SourceAnalysis{HasRelativeIO: true},
		},
		{
			name: "dot_bang_unsafe",
			src:  "def x := a.!unsafe",
			want: SourceAnalysis{HasUnsafeOrExtern: true},
		},
		{
			name: "trailing_dot_unsafe_ignored",
			src:  "def x := unsafe.",
			want: SourceAnalysis{},
		},
		{
			name: "leading_dot_unsafe_ignored",
			src:  "def x := .unsafe",
			want: SourceAnalysis{},
		},
		{
			name: "double_dot_unsafe_ignored",
			src:  "def x := a..unsafe",
			want: SourceAnalysis{},
		},
		{
			name: "ambient_io_inside_attribute_args",
			src:  `@[foo (IO.FS.readFile "x")] def y := 1`,
			want: SourceAnalysis{HasRelativeIO: true},
		},
		{
			name: "print_dot_pathExists",
			src:  "#print.pathExists",
			want: SourceAnalysis{HasRelativeIO: true, InspectsAxioms: true, PrintsProofs: true},
		},
		{
			name: "print_underscore_macro",
			src:  "#print_macro",
			want: SourceAnalysis{InspectsAxioms: true, PrintsProofs: true},
		},
		{
			name: "eval_bang_glued_getEnv",
			src:  "#eval!IO.getEnv k",
			want: SourceAnalysis{DynamicIOGetEnv: true, HasRelativeIO: true, HasEvalOrRunCmd: true},
		},
		{
			name: "eval_double_bang_glued_getEnv",
			src:  "#eval!!IO.getEnv k",
			want: SourceAnalysis{DynamicIOGetEnv: true, HasRelativeIO: true, HasEvalOrRunCmd: true},
		},
		{
			name: "guard_bang_glued_getEnv",
			src:  "#guard!IO.getEnv k",
			want: SourceAnalysis{DynamicIOGetEnv: true, HasRelativeIO: true, HasEvalOrRunCmd: true},
		},
		{
			name: "eval_underscore_unsafe_does_not_taint_unsafe",
			src:  "#eval_unsafe",
			want: SourceAnalysis{HasEvalOrRunCmd: true},
		},
		{
			name: "empty_literal_getEnv",
			src:  `def e := IO.getEnv ""`,
			want: SourceAnalysis{},
		},
		{
			name: "open_IO_empty_literal_getEnv",
			src:  `open IO in def e := getEnv ""`,
			want: SourceAnalysis{},
		},
		{
			name: "interp_string_embedded_io",
			src:  `def s (p : System.FilePath) := s!"{← IO.FS.readFile p}"`,
			want: SourceAnalysis{HasRelativeIO: true},
		},
		{
			name: "chained_open_IO_then_FS",
			src:  `open IO in open FS in def f := readFile "x"`,
			want: SourceAnalysis{HasRelativeIO: true},
		},
		{
			name: "root_qualified_open_handle",
			src:  `open _root_.IO.FS.Handle in def f := mk "x"`,
			want: SourceAnalysis{HasRelativeIO: true},
		},
		{
			name: "open_IO_three_seg_prim_handle_mk",
			src:  `open IO in def x := Prim.Handle.mk "a"`,
			want: SourceAnalysis{HasRelativeIO: true},
		},
		{
			name: "open_IO_four_seg_prefixed_prim_handle_mk_exact_kw_only",
			src:  `open IO in def x := Foo.Prim.Handle.mk "a"`,
			want: SourceAnalysis{},
		},
		{
			name: "open_IO_FS_qualified_handle_mk",
			src:  `open IO.FS in def x := Foo.Handle.mk "a"`,
			want: SourceAnalysis{HasRelativeIO: true},
		},
		{
			name: "unicode_prefix_run_cmd_not_keyword",
			src:  "def αrun_cmd := 1",
			want: SourceAnalysis{},
		},
		{
			name: "unicode_suffix_readFile_not_token",
			src:  "def IO.FS.readFileα := 1",
			want: SourceAnalysis{},
		},
		{
			name: "prim_getEnv_literal_still_relative_io",
			src:  `def x := IO.Prim.getEnv "K"`,
			want: SourceAnalysis{LiteralGetEnvKeys: []string{"K"}, HasRelativeIO: true},
		},
		{
			name: "paren_dot_symlinkMetadata",
			src:  `def x := ("a" : System.FilePath).symlinkMetadata`,
			want: SourceAnalysis{HasRelativeIO: true},
		},
		{
			name: "index_dot_isDir",
			src:  "def x := arr[0].isDir",
			want: SourceAnalysis{HasRelativeIO: true},
		},
		{
			name: "attribute_init_and_following_io",
			src:  `attribute [init f] def g := IO.FS.readFile "a"`,
			want: SourceAnalysis{
				HasRelativeIO: true, HasImpureInit: true, HasOpaqueInit: true,
				DefinesMetaprogram: true, DefinesIOMetaprogram: true,
			},
		},
		{
			name: "hash_my_attribute_not_attribute_keyword",
			src:  "#my_attribute [init f] def g := 1",
			want: SourceAnalysis{},
		},
		{
			name: "print_sig_guillemet",
			src:  "#print sig «deriving»",
			want: SourceAnalysis{},
		},
		{
			name: "print_axioms",
			src:  "#print axioms foo",
			want: SourceAnalysis{InspectsAxioms: true},
		},
		{
			name: "print_proof",
			src:  "#print foo",
			want: SourceAnalysis{InspectsAxioms: true, PrintsProofs: true},
		},
		{
			name: "open_IO_renaming_shadows_init",
			src:  "open IO renaming getEnv → myGetEnv",
			want: SourceAnalysis{DynamicIOGetEnv: true, HasRelativeIO: true, ShadowsInitAlloc: true},
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got := AnalyzeSource([]byte(tc.src))
			if !reflect.DeepEqual(got, tc.want) {
				t.Fatalf("AnalyzeSource(%q):\n got: %+v\nwant: %+v", tc.src, got, tc.want)
			}
		})
	}
}
