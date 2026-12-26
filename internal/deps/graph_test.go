package deps

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"runtime"
	"sort"
	"strings"
	"testing"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/lakefile"
)

func naivePruneNestedDirs(dirs []string) []string {
	seen, clean := map[string]struct{}{}, make([]string, 0, len(dirs))
	for _, d := range dirs {
		if c := canonPath(d); !hasKey(seen, c) {
			seen[c], clean = struct{}{}, append(clean, c)
		}
	}
	sort.Slice(clean, func(i, j int) bool {
		return len(clean[i]) < len(clean[j]) || (len(clean[i]) == len(clean[j]) && clean[i] < clean[j])
	})
	var out []string
	for _, d := range clean {
		if !anyWithin(out, d) {
			out = append(out, d)
		}
	}
	return out
}

func TestPruneNestedDirsSemanticsAndParity(t *testing.T) {
	if got := pruneNestedDirs(nil); len(got) != 0 {
		t.Fatalf("pruneNestedDirs(nil) = %v, want empty", got)
	}

	root := t.TempDir()
	realRoot := canonPath(root)
	a := filepath.Join(root, "a", "b")
	aExtra := filepath.Join(root, "a", "b-extra")
	aUnder := filepath.Join(root, "a", "b_2")
	aChild := filepath.Join(root, "a", "b", "c", "d")
	other := filepath.Join(root, "z")
	for _, d := range []string{a, aExtra, aUnder, aChild, other} {
		if err := os.MkdirAll(d, 0o755); err != nil {
			t.Fatalf("mkdir %s: %v", d, err)
		}
	}

	input := []string{aChild, aExtra, a, aUnder, a, other, filepath.Join(a, "missing", "nested")}
	if runtime.GOOS != "windows" {
		outside := t.TempDir()
		symIn := filepath.Join(root, "sym_in")
		symOut := filepath.Join(root, "sym_out")
		symBroken := filepath.Join(root, "sym_broken")
		if err := os.Symlink(aChild, symIn); err != nil {
			t.Fatalf("symlink sym_in: %v", err)
		}
		if err := os.Symlink(outside, symOut); err != nil {
			t.Fatalf("symlink sym_out: %v", err)
		}
		if err := os.Symlink(filepath.Join(root, "does-not-exist"), symBroken); err != nil {
			t.Fatalf("symlink sym_broken: %v", err)
		}
		input = append(input, symIn, symOut, symBroken)
	}

	got := pruneNestedDirs(input)
	want := naivePruneNestedDirs(input)
	if !reflect.DeepEqual(got, want) {
		t.Fatalf("pruneNestedDirs mismatch:\n got: %v\nwant: %v", got, want)
	}

	// Root ancestor prunes all descendants.
	gotRoot := pruneNestedDirs([]string{aChild, realRoot, aExtra})
	if !reflect.DeepEqual(gotRoot, []string{realRoot}) {
		t.Fatalf("root prune = %v, want [%s]", gotRoot, realRoot)
	}

	// Relative `hasKeptAncestor` edge cases around `.` and `..`.
	keptDot := map[string]struct{}{".": {}}
	if hasKeptAncestor(keptDot, filepath.Join("..", "escape")) {
		t.Fatal("hasKeptAncestor wrongly matched ../escape under .")
	}
	if !hasKeptAncestor(keptDot, filepath.Join("sub", "dir")) {
		t.Fatal("hasKeptAncestor missed sub/dir under .")
	}
	keptDotDot := map[string]struct{}{"..": {}}
	if !hasKeptAncestor(keptDotDot, filepath.Join("..", "child")) {
		t.Fatal("hasKeptAncestor missed ../child under ..")
	}
	if hasKeptAncestor(keptDotDot, filepath.Join("..", "..", "up")) {
		t.Fatal("hasKeptAncestor wrongly matched ../../up under ..")
	}

	// Large-scale parity check against naive implementation.
	scaleDirs := make([]string, 0, 600)
	for i := 0; i < 600; i++ {
		switch i % 4 {
		case 0:
			scaleDirs = append(scaleDirs, filepath.Join(root, fmt.Sprintf("p%03d", i), "build"))
		case 1:
			base := (i / 4) * 4
			scaleDirs = append(scaleDirs, filepath.Join(root, fmt.Sprintf("p%03d", base), "build", "sub", fmt.Sprintf("n%d", i)))
		case 2:
			base := (i / 4) * 4
			scaleDirs = append(scaleDirs, filepath.Join(root, fmt.Sprintf("p%03d-sibling", base), "build"))
		case 3:
			base := (i / 4) * 4
			scaleDirs = append(scaleDirs, filepath.Join(root, fmt.Sprintf("p%03d", base), "build"))
		}
	}
	if gotScale, wantScale := pruneNestedDirs(scaleDirs), naivePruneNestedDirs(scaleDirs); !reflect.DeepEqual(gotScale, wantScale) {
		t.Fatalf("scale pruneNestedDirs mismatch: len(got)=%d len(want)=%d", len(gotScale), len(wantScale))
	}
}

func TestReadModuleImportsChunkBoundariesAndErrors(t *testing.T) {
	dir := t.TempDir()
	padTo := func(prefix string, targetLen int) string {
		if len(prefix) >= targetLen {
			return prefix
		}
		// Pad using a valid block comment so header scanning crosses targetLen cleanly.
		need := targetLen - len(prefix)
		if need < 5 {
			return prefix + strings.Repeat(" ", need)
		}
		return prefix + "/-" + strings.Repeat("a", need-5) + "-/\n"
	}

	bodyTail := strings.Repeat("theorem filler : True := trivial\n", 4000)

	cases := []struct {
		name    string
		content string
		wantErr bool
	}{
		{
			name:    "large_body_short_header",
			content: "import Alpha.One\npublic meta import all Beta.Two\ndef start := 0\n" + bodyTail,
		},
		{
			name:    "import_ident_split_across_chunk_boundary",
			content: padTo("import First\n", headerReadInitSize-len("import SplitMod")) + "import SplitMod.Tail\ndef x := 1\n" + bodyTail,
		},
		{
			name:    "public_line_comment_split_across_chunk_boundary",
			content: padTo("import First\n", headerReadInitSize-25) + "public -- long comment crossing 4096 boundary\nimport AfterPublic\ndef x := 1\n" + bodyTail,
		},
		{
			name:    "public_meta_comment_split_across_chunk_boundary",
			content: padTo("import First\n", headerReadInitSize-30) + "public meta -- crossing 4096 boundary here\nimport AfterPublicMeta\ndef x := 1\n" + bodyTail,
		},
		{
			name:    "block_comment_spanning_multiple_chunks",
			content: "import Before\n/- " + strings.Repeat("block ", 2000) + "-/\nimport After\ndef x := 1\n" + bodyTail,
		},
		{
			name:    "doc_comment_marker_split_across_boundary",
			content: padTo("import Before\n", headerReadInitSize-2) + "/-! doc comment terminates header\nimport Ignored.InDoc\n-/\nimport Ignored.AfterDoc\n" + bodyTail,
		},
		{
			name:    "guillemet_ident_split_across_boundary",
			content: padTo("import Before\n", headerReadInitSize-14) + "import Foo.\u00abbar baz\u00bb.Qux\ndef x := 1\n" + bodyTail,
		},
		{
			name:    "exact_chunk_size_trailing_line_comment_no_newline",
			content: padTo("import Exact\n", headerReadInitSize-10) + "-- 1234567",
		},
		{
			name:    "short_bom_only",
			content: "\xef\xbb\xbf",
		},
		{
			name:    "large_bom_body_no_imports",
			content: "\xef\xbb\xbfdef noImports := 1\n" + bodyTail,
		},
		{
			name:    "unterminated_block_comment_short",
			content: "import Foo\n/- unclosed",
			wantErr: true,
		},
		{
			name:    "unterminated_block_comment_multi_chunk",
			content: "import Foo\n/- " + strings.Repeat("still open ", 1000),
			wantErr: true,
		},
	}

	var reusableBuf []byte
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			fp := filepath.Join(dir, tc.name+".lean")
			if err := os.WriteFile(fp, []byte(tc.content), 0o644); err != nil {
				t.Fatalf("write: %v", err)
			}
			want, wantScanErr := scanModuleImports([]byte(tc.content))
			if (wantScanErr != nil) != tc.wantErr {
				t.Fatalf("reference scanModuleImports err = %v, wantErr=%v", wantScanErr, tc.wantErr)
			}
			got, nextBuf, err := readModuleImports(fp, reusableBuf)
			reusableBuf = nextBuf
			if tc.wantErr {
				if err == nil {
					t.Fatalf("readModuleImports succeeded (%v), want error", got)
				}
				if kind, ok := ErrorKind(err); !ok || kind != abstract.ErrInvalidInput {
					t.Fatalf("error kind = (%q, %v), want ErrInvalidInput (err=%v)", kind, ok, err)
				}
				return
			}
			if err != nil {
				t.Fatalf("readModuleImports unexpected error: %v", err)
			}
			if !reflect.DeepEqual(got, want) {
				t.Fatalf("imports mismatch:\n got: %v\nwant: %v", got, want)
			}
		})
	}

	// Unreadable file returns ErrOther.
	if runtime.GOOS != "windows" && os.Geteuid() != 0 {
		noRead := filepath.Join(dir, "unreadable.lean")
		if err := os.WriteFile(noRead, []byte("import Foo\n"), 0o644); err != nil {
			t.Fatalf("write unreadable: %v", err)
		}
		if err := os.Chmod(noRead, 0o000); err != nil {
			t.Fatalf("chmod 0000: %v", err)
		}
		t.Cleanup(func() { _ = os.Chmod(noRead, 0o644) })
		_, _, err := readModuleImports(noRead, nil)
		if err == nil {
			t.Fatal("expected error reading chmod-0000 file")
		}
		if kind, ok := ErrorKind(err); !ok || kind != abstract.ErrOther {
			t.Fatalf("unreadable kind = (%q, %v), want ErrOther (err=%v)", kind, ok, err)
		}
	}
}

func TestDiscoverBoundariesSymlinkEscapesBrokenAndUnreadable(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("symlink/chmod semantics require Unix")
	}

	root := t.TempDir()
	outside := t.TempDir()
	writeFile(t, filepath.Join(outside, "Secret.lean"), "import Mathlib.LeakedSecret\n")
	writeFile(t, filepath.Join(outside, "DirFile.lean"), "import Mathlib.LeakedDir\n")

	writeFile(t, filepath.Join(root, "lakefile.toml"), "name = \"proj\"\n[[lean_lib]]\nname = \"Proj\"\n")
	writeFile(t, filepath.Join(root, "Proj.lean"), ""+
		"import Proj.Real\n"+
		"import Proj.Alias\n"+
		"import Proj.EscapeFile\n"+
		"import Proj.EscapeDir.DirFile\n"+
		"import Proj.Broken\n"+
		"import Mathlib.Ok\n"+
		"import Mathlib.EscPkgFile\n"+
		"import Mathlib.EscPkgDir.DirFile\n"+
		"import Uncached.Entry\n")
	writeFile(t, filepath.Join(root, "Proj", "Real.lean"), "import Mathlib.Ok\nimport Mathlib.FromReal\n")
	if err := os.Symlink(filepath.Join(root, "Proj", "Real.lean"), filepath.Join(root, "Proj", "Alias.lean")); err != nil {
		t.Fatalf("symlink Alias: %v", err)
	}
	if err := os.Symlink(filepath.Join(outside, "Secret.lean"), filepath.Join(root, "Proj", "EscapeFile.lean")); err != nil {
		t.Fatalf("symlink EscapeFile: %v", err)
	}
	if err := os.Symlink(outside, filepath.Join(root, "Proj", "EscapeDir")); err != nil {
		t.Fatalf("symlink EscapeDir: %v", err)
	}
	if err := os.Symlink(filepath.Join(root, "Proj", "NoSuchFile.lean"), filepath.Join(root, "Proj", "Broken.lean")); err != nil {
		t.Fatalf("symlink Broken: %v", err)
	}

	mDir := filepath.Join(root, ".lake", "packages", "mathlib")
	writeFile(t, filepath.Join(mDir, "lakefile.toml"), "name = \"mathlib\"\n[[lean_lib]]\nname = \"Mathlib\"\n")
	writeFile(t, filepath.Join(mDir, "Mathlib", "Ok.lean"), "def ok := 1\n")
	writeFile(t, filepath.Join(mDir, "Mathlib", "FromReal.lean"), "def r := 1\n")
	if err := os.Symlink(filepath.Join(outside, "Secret.lean"), filepath.Join(mDir, "Mathlib", "EscPkgFile.lean")); err != nil {
		t.Fatalf("symlink EscPkgFile: %v", err)
	}
	if err := os.Symlink(outside, filepath.Join(mDir, "Mathlib", "EscPkgDir")); err != nil {
		t.Fatalf("symlink EscPkgDir: %v", err)
	}

	// Uncached package with an escaping symlink module that must NOT be enqueued.
	uDir := filepath.Join(root, ".lake", "packages", "uncached")
	writeFile(t, filepath.Join(uDir, "lakefile.toml"), "name = \"uncached\"\n[[lean_lib]]\nname = \"Uncached\"\n")
	writeFile(t, filepath.Join(uDir, "Uncached", "Entry.lean"), "import Uncached.EscapeMod\nimport Mathlib.FromUncached\n")
	if err := os.Symlink(filepath.Join(outside, "Secret.lean"), filepath.Join(uDir, "Uncached", "EscapeMod.lean")); err != nil {
		t.Fatalf("symlink Uncached EscapeMod: %v", err)
	}

	writeManifest(t, root, map[string]any{
		"name": "proj",
		"packages": []map[string]any{
			{"name": "mathlib", "type": "git", "rev": "1"},
			{"name": "uncached", "type": "git", "rev": "2"},
		},
	})

	_, roots, uncached, err := discoverBoundaries(context.Background(), root, nil)
	if err != nil {
		t.Fatalf("discoverBoundaries: %v", err)
	}
	// Notice Mathlib.EscPkgFile and Mathlib.EscPkgDir.DirFile still match Mathlib
	// via lib root metadata fallback (same as baseline), while Secret.lean's
	// Mathlib.LeakedSecret / Mathlib.LeakedDir MUST NEVER be read!
	wantRoots := []abstract.ModuleName{
		"Mathlib.EscPkgDir.DirFile",
		"Mathlib.EscPkgFile",
		"Mathlib.FromReal",
		"Mathlib.FromUncached",
		"Mathlib.Ok",
	}
	if !reflect.DeepEqual(roots, wantRoots) {
		t.Fatalf("roots = %v, want %v", roots, wantRoots)
	}
	if !reflect.DeepEqual(uncached, []string{"uncached"}) {
		t.Fatalf("uncached = %v, want [uncached]", uncached)
	}

	// Direct check that canonCache.resolveRegularInside rejects escapes.
	cc := newCanonCache()
	cRoot := cc.canon(root)
	for _, esc := range []string{
		filepath.Join(root, "Proj", "EscapeFile.lean"),
		filepath.Join(root, "Proj", "EscapeDir", "DirFile.lean"),
		filepath.Join(root, "Proj", "Broken.lean"),
	} {
		if _, ok := cc.resolveRegularInside(cRoot, esc); ok {
			t.Fatalf("resolveRegularInside(%s) = true, want false", esc)
		}
	}
	if res, ok := cc.resolveRegularInside(cRoot, filepath.Join(root, "Proj", "Alias.lean")); !ok || res != canonPath(filepath.Join(root, "Proj", "Real.lean")) {
		t.Fatalf("resolveRegularInside(Alias.lean) = (%q, %v)", res, ok)
	}
}

// naiveResolvePkgModule is an independent linear reference oracle for
// pkgModuleResolver precedence parity testing.
func naiveResolvePkgModule(pkgs []*pkgInfo, mod string, includeExe bool) (*pkgInfo, string) {
	rel, _, ok := modRelPath(mod)
	if !ok {
		return nil, ""
	}
	cc := newCanonCache()
	for _, p := range pkgs {
		canonRoot := cc.canon(p.rootDir)
		for _, d := range p.srcDirs {
			c := filepath.Join(d, rel)
			if _, ok := cc.resolveRegularInside(canonRoot, c); ok {
				return p, c
			}
		}
		if includeExe {
			for _, l := range p.cfg.Libs {
				if l.IsExe && l.SrcDir != "" && isCacheName(l.Name) {
					c := filepath.Join(l.SrcDir, rel)
					if _, ok := cc.resolveRegularInside(canonRoot, c); ok {
						return p, c
					}
				}
			}
			for _, ex := range p.hints.CacheExes {
				if sd := resolvePkgHintSubDir(cc, p.rootDir, p.cfg.PkgSrcDir, ex.SrcDir); sd != "" {
					c := filepath.Join(sd, rel)
					if _, ok := cc.resolveRegularInside(canonRoot, c); ok {
						return p, c
					}
				}
			}
		}
	}
	var best *pkgInfo
	bestLen := -1
	for _, p := range pkgs {
		for _, l := range p.cfg.Libs {
			if l.IsExe {
				continue
			}
			for _, r := range l.Roots {
				if r = strings.TrimSpace(r); r != "" && (mod == r || strings.HasPrefix(mod, r+".")) && len(r) > bestLen {
					bestLen, best = len(r), p
				}
			}
			for _, g := range l.Globs {
				if b, ok := strings.CutSuffix(g, ".+"); ok && b != "" && strings.HasPrefix(mod, b+".") && len(b) > bestLen {
					bestLen, best = len(b), p
				} else if b, ok := strings.CutSuffix(g, ".*"); ok && b != "" && (mod == b || strings.HasPrefix(mod, b+".")) && len(b) > bestLen {
					bestLen, best = len(b), p
				} else if mod == g && len(g) > bestLen {
					bestLen, best = len(g), p
				}
			}
		}
		for _, ln := range p.hints.LibNames {
			if ln = strings.TrimSpace(ln); ln != "" && (mod == ln || strings.HasPrefix(mod, ln+".")) && len(ln) > bestLen {
				bestLen, best = len(ln), p
			}
		}
	}
	return best, ""
}

func TestPkgModuleResolverPrecedenceParity(t *testing.T) {
	root := t.TempDir()
	mkPkg := func(name string, cfg lakefile.Config, hints lakefile.DynamicHints) *pkgInfo {
		pDir := filepath.Join(root, name)
		if err := os.MkdirAll(pDir, 0o755); err != nil {
			t.Fatalf("mkdir %s: %v", pDir, err)
		}
		cDir := canonPath(pDir)
		return &pkgInfo{
			name:    name,
			rootDir: cDir,
			baseDir: cDir,
			cfg:     cfg,
			hints:   hints,
			srcDirs: []string{cDir},
		}
	}

	p0 := mkPkg("p0", lakefile.Config{
		Libs: []lakefile.LibTargetSpec{{Name: "APlus", Globs: []string{"A.+"}}},
	}, lakefile.DynamicHints{})
	p1 := mkPkg("p1", lakefile.Config{
		Libs: []lakefile.LibTargetSpec{{Name: "ARoot", Roots: []string{"A"}}},
	}, lakefile.DynamicHints{})
	p2 := mkPkg("p2", lakefile.Config{
		Libs: []lakefile.LibTargetSpec{
			{Name: "ABStar", Globs: []string{"A.B.*"}},
			{Name: "cache", IsExe: true, SrcDir: filepath.Join(root, "p2", "exe")},
		},
	}, lakefile.DynamicHints{})
	p3 := mkPkg("p3", lakefile.Config{
		Libs: []lakefile.LibTargetSpec{{Name: "ABCExact", Globs: []string{"A.B.C"}}},
	}, lakefile.DynamicHints{})
	p4 := mkPkg("p4", lakefile.Config{}, lakefile.DynamicHints{LibNames: []string{"A.B", "HintOnly"}})

	// Materialize a few real files including an exe file in p2 and a duplicate file in p1 & p2.
	writeFile(t, filepath.Join(p1.rootDir, "Disk", "Mod.lean"), "def d := 1\n")
	writeFile(t, filepath.Join(p2.rootDir, "Disk", "Mod.lean"), "def d2 := 2\n")
	writeFile(t, filepath.Join(p2.rootDir, "exe", "CacheTool.lean"), "def c := 1\n")
	writeFile(t, filepath.Join(p0.rootDir, "TopOnly.lean"), "def t := 1\n")

	pkgs := []*pkgInfo{p0, p1, p2, p3, p4}
	queries := []string{
		"A",
		"A.X",
		"A.B",
		"A.B.X",
		"A.B.C",
		"A.B.C.D",
		"HintOnly",
		"HintOnly.Sub",
		"Disk.Mod",
		"CacheTool",
		"TopOnly",
		"Unknown.Mod",
	}

	for _, includeExe := range []bool{false, true} {
		res := newPkgModuleResolver(pkgs, newCanonCache(), includeExe)
		for _, mod := range queries {
			wantPkg, wantPath := naiveResolvePkgModule(pkgs, mod, includeExe)
			rel, segs, ok := modRelPath(mod)
			if !ok {
				t.Fatalf("modRelPath(%q) failed", mod)
			}
			gotPkg, gotPath, gotCanon := res.resolve(mod, rel, segs)
			if gotPkg != wantPkg || gotPath != wantPath {
				t.Fatalf("includeExe=%v mod=%q: got (%v, %q), want (%v, %q)", includeExe, mod, pkgName(gotPkg), gotPath, pkgName(wantPkg), wantPath)
			}
			if gotPath != "" && gotCanon != canonPath(gotPath) {
				t.Fatalf("includeExe=%v mod=%q: canon=%q, want %q", includeExe, mod, gotCanon, canonPath(gotPath))
			}
		}
	}
}

func TestTopDirIndexUnreadableSearchableFallback(t *testing.T) {
	if runtime.GOOS == "windows" || os.Geteuid() == 0 {
		t.Skip("chmod 0111 fallback test requires non-root Unix")
	}
	root := t.TempDir()
	p0Dir := filepath.Join(root, "p0")
	p1Dir := filepath.Join(root, "p1")
	writeFile(t, filepath.Join(p0Dir, "Shared", "Mod.lean"), "def zero := 0\n")
	writeFile(t, filepath.Join(p1Dir, "Shared", "Mod.lean"), "def one := 1\n")
	if err := os.Chmod(p0Dir, 0o111); err != nil {
		t.Fatalf("chmod 0111: %v", err)
	}
	t.Cleanup(func() { _ = os.Chmod(p0Dir, 0o755) })

	p0 := &pkgInfo{name: "p0", rootDir: canonPath(p0Dir), baseDir: canonPath(p0Dir), srcDirs: []string{canonPath(p0Dir)}}
	p1 := &pkgInfo{name: "p1", rootDir: canonPath(p1Dir), baseDir: canonPath(p1Dir), srcDirs: []string{canonPath(p1Dir)}}

	// p0 has lower order than p1, so even when p0 is unreadable (0111) it must still win over p1.
	res := newPkgModuleResolver([]*pkgInfo{p0, p1}, newCanonCache(), false)
	rel, segs, ok := modRelPath("Shared.Mod")
	if !ok {
		t.Fatal("modRelPath failed")
	}
	gotPkg, gotPath, _ := res.resolve("Shared.Mod", rel, segs)
	if gotPkg != p0 || !bytes.HasPrefix([]byte(gotPath), []byte(p0.rootDir)) {
		t.Fatalf("got (%v, %q), want p0", pkgName(gotPkg), gotPath)
	}
}

func pkgName(p *pkgInfo) string {
	if p == nil {
		return "<nil>"
	}
	return p.name
}

func TestReadModuleImportsMissingFile(t *testing.T) {
	_, _, err := readModuleImports(filepath.Join(t.TempDir(), "absent.lean"), nil)
	if err == nil {
		t.Fatal("expected error for missing file")
	}
	if !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("expected wrapped os.ErrNotExist, got %v", err)
	}
}
