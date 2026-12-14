package workspace

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/lakefile"
	"github.com/orbitingflea/lean-fast/internal/leanlex"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

func mustWriteFile(t *testing.T, path, content string) {
	t.Helper()
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		t.Fatalf("mkdir %s: %v", path, err)
	}
	if err := os.WriteFile(path, []byte(content), 0o644); err != nil {
		t.Fatalf("write %s: %v", path, err)
	}
}

func runGit(t *testing.T, dir string, args ...string) string {
	t.Helper()
	cmd := exec.Command("git", append([]string{"-C", dir}, args...)...)
	cmd.Env = append(os.Environ(),
		"GIT_AUTHOR_NAME=Test",
		"GIT_AUTHOR_EMAIL=test@example.com",
		"GIT_COMMITTER_NAME=Test",
		"GIT_COMMITTER_EMAIL=test@example.com",
	)
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("git %v in %s failed: %v\n%s", args, dir, err, string(out))
	}
	return strings.TrimSpace(string(out))
}

// skipWithoutLean skips a test that needs an installed Lean toolchain. With
// LEAN_FAST_REQUIRE_LEAN_TESTS=1 (set in CI) and no -short, it fails instead.
func skipWithoutLean(t *testing.T, format string, args ...any) {
	t.Helper()
	if os.Getenv("LEAN_FAST_REQUIRE_LEAN_TESTS") == "1" && !testing.Short() {
		t.Fatalf("Lean toolchain required by LEAN_FAST_REQUIRE_LEAN_TESTS=1: "+format, args...)
	}
	t.Skipf(format, args...)
}

func installedTestToolchainID(t *testing.T) string {
	t.Helper()
	const preferred = "leanprover/lean4:v4.36.0-rc2"
	home, err := os.UserHomeDir()
	if err == nil {
		cand := filepath.Join(home, ".elan", "toolchains", toolchain.SanitizeToolchainID(preferred), "bin", "lean")
		if _, sErr := os.Stat(cand); sErr == nil {
			return preferred
		}
	}
	tc, err := toolchain.Resolve(context.Background(), "", toolchain.ResolveOptions{})
	if err != nil {
		skipWithoutLean(t, "no installed elan toolchain on host: %v", err)
	}
	return tc.RawID
}

func TestResolveToolchainUpwardAndFallback(t *testing.T) {
	if got := toolchain.SanitizeToolchainID("  leanprover/lean4:v4.36.0-rc2\n"); got != "leanprover--lean4---v4.36.0-rc2" {
		t.Fatalf("SanitizeToolchainID = %q", got)
	}

	tcID := installedTestToolchainID(t)
	ctx := context.Background()

	proj := t.TempDir()
	mustWriteFile(t, filepath.Join(proj, "lean-toolchain"), "# pinned toolchain\n"+tcID+"\n")
	subDir := filepath.Join(proj, "A", "B", "C")
	if err := os.MkdirAll(subDir, 0o755); err != nil {
		t.Fatal(err)
	}
	prospectiveFile := filepath.Join(subDir, "NonExistent.lean")

	tc, err := toolchain.Resolve(ctx, prospectiveFile, toolchain.ResolveOptions{})
	if err != nil {
		t.Fatalf("ResolveToolchain upward: %v", err)
	}
	if tc.RawID != tcID {
		t.Fatalf("RawID = %q, want %q", tc.RawID, tcID)
	}
	if tc.Sanitized != toolchain.SanitizeToolchainID(tcID) {
		t.Fatalf("Sanitized = %q", tc.Sanitized)
	}
	if tc.Digest.IsZero() {
		t.Fatal("expected non-zero Toolchain.Digest")
	}
	if decoded, err := hex.DecodeString(tc.Digest.Hex()); err != nil || !bytes.Equal(decoded, tc.Digest[:]) {
		t.Fatalf("Digest.Hex() roundtrip failed: err=%v hex=%q", err, tc.Digest.Hex())
	}
	for _, p := range []string{tc.Sysroot.BinLean(), tc.Sysroot.BinLeanc(), filepath.Join(string(tc.Sysroot.LibLeanDir()), "Init.olean")} {
		if _, err := os.Stat(p); err != nil {
			t.Fatalf("missing verified toolchain file %s: %v", p, err)
		}
	}

	standaloneDir := t.TempDir()
	standaloneFile := filepath.Join(standaloneDir, "Scratch.lean")
	tcViaDonor, err := toolchain.Resolve(ctx, standaloneFile, toolchain.ResolveOptions{FallbackDirs: []string{proj}})
	if err != nil {
		t.Fatalf("ResolveToolchain donor fallback: %v", err)
	}
	if tcViaDonor.RawID != tcID || tcViaDonor.Digest != tc.Digest {
		t.Fatalf("fallback toolchain mismatch: got %+v, want %+v", tcViaDonor, tc)
	}

	emptyDir := t.TempDir()
	mustWriteFile(t, filepath.Join(emptyDir, "lean-toolchain"), "  \n# only comment\n")
	if _, err := toolchain.Resolve(ctx, emptyDir, toolchain.ResolveOptions{}); err == nil {
		t.Fatal("expected error on empty lean-toolchain file")
	}

	badDir := t.TempDir()
	mustWriteFile(t, filepath.Join(badDir, "lean-toolchain"), "leanprover/lean4:v0.0.0-does-not-exist\n")
	if _, err := toolchain.Resolve(ctx, badDir, toolchain.ResolveOptions{}); err == nil {
		t.Fatal("expected error on missing toolchain version")
	}
}

func TestScanHeaderEdgeCasesAndLatency(t *testing.T) {
	t.Run("plain_file_implicit_init", func(t *testing.T) {
		src := []byte("-- header comment\nimport Alpha.Beta\nimport Gamma\n\ntheorem x : True := trivial\n")
		hdr, err := leanlex.ScanHeader(src)
		if err != nil {
			t.Fatalf("ScanHeader: %v", err)
		}
		if hdr.IsModule || hdr.Prelude {
			t.Fatalf("unexpected flags: %+v", hdr)
		}
		want := []ImportSpec{
			{Module: "Init", IsExported: true, IsMeta: false},
			{Module: "Init", IsExported: true, IsMeta: true},
			{Module: "Alpha.Beta", IsExported: true, IsMeta: false},
			{Module: "Gamma", IsExported: true, IsMeta: false},
		}
		if !reflect.DeepEqual(hdr.Imports, want) {
			t.Fatalf("imports = %+v, want %+v", hdr.Imports, want)
		}
	})

	t.Run("module_prelude_suppresses_init", func(t *testing.T) {
		src := []byte("\xEF\xBB\xBF/- Apache -/\nmodule\nprelude\npublic import Init.Prelude\npublic section\n")
		hdr, err := leanlex.ScanHeader(src)
		if err != nil {
			t.Fatalf("ScanHeader: %v", err)
		}
		if !hdr.IsModule || !hdr.Prelude {
			t.Fatalf("expected IsModule && Prelude, got %+v", hdr)
		}
		want := []ImportSpec{
			{Module: "Init.Prelude", IsExported: true, IsMeta: false, ImportAll: false},
		}
		if !reflect.DeepEqual(hdr.Imports, want) {
			t.Fatalf("imports = %+v, want %+v", hdr.Imports, want)
		}
	})

	t.Run("nested_comments_modifiers_guillemets_and_docstrings", func(t *testing.T) {
		src := []byte(`/-
Copyright 2026
/- nested comment with /-- fake docstring -/ and /-! fake moddoc -/ and import NotReal -/
still in outer comment
-/
module -- shake: keep-all
-- import IgnoredLineComment
import Priv.One
public import Pub.Two
meta import Meta.Three
public meta import PubMeta.Four
import all AllPriv.Five
public import all AllPub.Six
public meta import all AllPubMeta.Seven
public import «Foo bar».«Baz.Qux».«all»
public import Plain.Prefix.«Mid seg».Tail

/-!
# Module Docstring Immediately Ending Header
import FakeInsideModDoc
unclosed /- inside body string literal below must never be touched:
-/
public section
def s := "/- not a header comment\nimport Bogus"
`)
		hdr, err := leanlex.ScanHeader(src)
		if err != nil {
			t.Fatalf("ScanHeader: %v", err)
		}
		if !hdr.IsModule || hdr.Prelude {
			t.Fatalf("unexpected header flags: %+v", hdr)
		}
		want := []ImportSpec{
			{Module: "Init", IsExported: true, IsMeta: false},
			{Module: "Init", IsExported: true, IsMeta: true},
			{Module: "Priv.One", IsExported: false, IsMeta: false, ImportAll: false},
			{Module: "Pub.Two", IsExported: true, IsMeta: false, ImportAll: false},
			{Module: "Meta.Three", IsExported: false, IsMeta: true, ImportAll: false},
			{Module: "PubMeta.Four", IsExported: true, IsMeta: true, ImportAll: false},
			{Module: "AllPriv.Five", IsExported: false, IsMeta: false, ImportAll: true},
			{Module: "AllPub.Six", IsExported: true, IsMeta: false, ImportAll: true},
			{Module: "AllPubMeta.Seven", IsExported: true, IsMeta: true, ImportAll: true},
			{Module: "«Foo bar».«Baz.Qux».all", IsExported: true, IsMeta: false, ImportAll: false},
			{Module: "Plain.Prefix.«Mid seg».Tail", IsExported: true, IsMeta: false, ImportAll: false},
		}
		if !reflect.DeepEqual(hdr.Imports, want) {
			t.Fatalf("imports =\n%+v\nwant:\n%+v", hdr.Imports, want)
		}

		segs := leanlex.SplitModuleSegments("«Foo bar».«Baz.Qux».all")
		wantSegs := []string{"Foo bar", "Baz.Qux", "all"}
		if !reflect.DeepEqual(segs, wantSegs) {
			t.Fatalf("SplitModuleSegments = %#v, want %#v", segs, wantSegs)
		}
		artBase := ModuleArtifactBase("/cache/lib/lean", "«Foo bar».«Baz.Qux».all")
		wantBase := filepath.Join("/cache/lib/lean", "Foo bar", "Baz.Qux", "all") + ".olean"
		if artBase != wantBase {
			t.Fatalf("ModuleArtifactBase = %q, want %q", artBase, wantBase)
		}
	})

	t.Run("keyword_prefix_rollback_and_doccomment_boundary", func(t *testing.T) {
		cases := []struct {
			src     string
			isMod   bool
			wantLen int
		}{
			{"moduleFoo\n", false, 2},
			{"preludeFoo\n", false, 2},
			{"module\nimport allFoo.Bar\n/-- theorem doc -/\npublic theorem t : True := trivial\n", true, 3},
			{"module\nimport A\nmeta def helper := 1\n", true, 3},
			{"module\nimport A\npublic def helper := 1\n", true, 3},
		}
		for _, tc := range cases {
			hdr, err := leanlex.ScanHeader([]byte(tc.src))
			if err != nil {
				t.Fatalf("ScanHeader(%q): %v", tc.src, err)
			}
			if hdr.IsModule != tc.isMod || len(hdr.Imports) != tc.wantLen {
				t.Fatalf("ScanHeader(%q) = %+v", tc.src, hdr)
			}
		}
		hdr, err := leanlex.ScanHeader([]byte("import allFoo.Bar\n"))
		if err != nil {
			t.Fatal(err)
		}
		if hdr.Imports[2].ImportAll || hdr.Imports[2].Module != "allFoo.Bar" {
			t.Fatalf("allFoo misparsed as import all: %+v", hdr.Imports[2])
		}
	})

	t.Run("malformed_headers_rejected", func(t *testing.T) {
		bad := []string{
			"/- unterminated comment\nimport Foo\n",
			"/- outer /- inner -/ still open\n",
			"import\n",
			"import Foo.\n",
			"import «unterminated\n",
			"import «»\n",
			"import (Bad)\n",
		}
		for _, s := range bad {
			if _, err := leanlex.ScanHeader([]byte(s)); err == nil {
				t.Fatalf("expected error for malformed header %q", s)
			}
		}
	})

	t.Run("microsecond_latency", func(t *testing.T) {
		var sb strings.Builder
		sb.WriteString("/- Copyright (c) 2026 Authors. Released under Apache 2.0. -/\nmodule\n")
		for i := 0; i < 25; i++ {
			sb.WriteString("public import DemoPkg.Algorithms.Part.Mod\n")
		}
		sb.WriteString("/-! # Big body ignored by ScanHeader -/\n")
		sb.WriteString(strings.Repeat("theorem dummy : True := trivial\n", 500))
		payload := []byte(sb.String())

		const iters = 1000
		start := time.Now()
		for i := 0; i < iters; i++ {
			hdr, err := leanlex.ScanHeader(payload)
			if err != nil || len(hdr.Imports) != 27 {
				t.Fatalf("iter %d: %v (%d)", i, err, len(hdr.Imports))
			}
		}
		avg := time.Since(start) / iters
		t.Logf("ScanHeader average over %d runs (25 imports + 500-line body): %v", iters, avg)
		if avg > 200*time.Microsecond {
			t.Fatalf("ScanHeader unexpectedly slow: %v/op", avg)
		}
	})
}

func TestLakefileTOMLAndLeanDiscovery(t *testing.T) {
	tcID := installedTestToolchainID(t)
	ctx := context.Background()
	cacheRoot := t.TempDir()

	t.Run("toml_multiroots_globs_and_options", func(t *testing.T) {
		proj := t.TempDir()
		mustWriteFile(t, filepath.Join(proj, "lean-toolchain"), tcID+"\n")
		mustWriteFile(t, filepath.Join(proj, "lakefile.toml"), `
name = "multi-root-demo"
defaultTargets = ["MainLib"]

[leanOptions]
autoImplicit = false
relaxedAutoImplicit = false
backward.linearDepTypes = true
maxSynthPendingDepth = 4
weak.linter.mathlibStandardSet = true
linter.unusedVariables = false

[[lean_lib]]
name = "MainLib"
roots = ["DemoPkg", "Turing"]

[[lean_lib]]
name = "CustomSrc"
srcDir = "extra"
roots = ["Extra"]
leanOptions = { relaxedAutoImplicit = true, linter.all = true }

[[lean_lib]]
name = "DemoTests"
roots = []
globs = ["DemoTests.+"]
leanOptions = { autoImplicit = true, weak.linter.style.header = false }
allowNonModules = true

[[lean_exe]]
name = "mk_all"
srcDir = "scripts"
root = "MkAll"
`)
		layout, err := discoverProject(ctx, cacheRoot, proj, "")
		if err != nil {
			t.Fatalf("DiscoverProject TOML: %v", err)
		}
		if layout.PackageName != "multi-root-demo" {
			t.Fatalf("PackageName = %q", layout.PackageName)
		}
		wantBaseOpts := []LeanOption{
			{Name: "weak.linter.mathlibStandardSet", Value: true},
			{Name: "autoImplicit", Value: false},
			{Name: "backward.linearDepTypes", Value: true},
			{Name: "linter.unusedVariables", Value: false},
			{Name: "maxSynthPendingDepth", Value: int64(4)},
			{Name: "relaxedAutoImplicit", Value: false},
		}
		if !reflect.DeepEqual(layout.SemanticOpts, wantBaseOpts) {
			t.Fatalf("SemanticOpts = %#v, want %#v", layout.SemanticOpts, wantBaseOpts)
		}
		if len(layout.Libs) != 4 {
			t.Fatalf("len(Libs) = %d, want 4: %+v", len(layout.Libs), layout.Libs)
		}
		if !reflect.DeepEqual(layout.Libs[0].Roots, []string{"DemoPkg", "Turing"}) {
			t.Fatalf("MainLib roots = %#v", layout.Libs[0].Roots)
		}

		turingOpts := layout.semanticOptsForFile(filepath.Join(layout.ProjectRoot, "Turing", "Machine.lean"))
		if !reflect.DeepEqual(turingOpts, wantBaseOpts) {
			t.Fatalf("Turing file opts = %#v", turingOpts)
		}
		testOpts := layout.semanticOptsForFile(filepath.Join(layout.ProjectRoot, "DemoTests", "Unit.lean"))
		wantTestOpts := []LeanOption{
			{Name: "weak.linter.mathlibStandardSet", Value: true},
			{Name: "weak.linter.style.header", Value: false},
			{Name: "autoImplicit", Value: true},
			{Name: "backward.linearDepTypes", Value: true},
			{Name: "linter.unusedVariables", Value: false},
			{Name: "maxSynthPendingDepth", Value: int64(4)},
			{Name: "relaxedAutoImplicit", Value: false},
		}
		if !reflect.DeepEqual(testOpts, wantTestOpts) {
			t.Fatalf("DemoTests opts = %#v, want %#v", testOpts, wantTestOpts)
		}
		extraOpts := layout.semanticOptsForFile(filepath.Join(layout.ProjectRoot, "extra", "Extra", "Core.lean"))
		wantExtraOpts := []LeanOption{
			{Name: "weak.linter.mathlibStandardSet", Value: true},
			{Name: "autoImplicit", Value: false},
			{Name: "backward.linearDepTypes", Value: true},
			{Name: "linter.all", Value: true},
			{Name: "linter.unusedVariables", Value: false},
			{Name: "maxSynthPendingDepth", Value: int64(4)},
			{Name: "relaxedAutoImplicit", Value: true},
		}
		if !reflect.DeepEqual(extraOpts, wantExtraOpts) {
			t.Fatalf("CustomSrc opts = %#v, want %#v", extraOpts, wantExtraOpts)
		}
	})

	t.Run("lean_dsl_abbrevs_roots_and_singleline", func(t *testing.T) {
		if testing.Short() {
			t.Skip("skipping live Lean subprocess test in -short mode")
		}
		proj := t.TempDir()
		mustWriteFile(t, filepath.Join(proj, "lean-toolchain"), tcID+"\n")
		mustWriteFile(t, filepath.Join(proj, "lakefile.lean"), "import Lake\nopen Lake DSL\n\n"+
			"abbrev linterSet : Array LeanOption := #[\n"+
			"  ⟨`linter.style.header, true⟩,\n"+
			"  ⟨`weak.linter.mathlibStandardSet, true⟩\n"+
			"]\n\n"+
			"abbrev sharedOpts := #[\n"+
			"  ⟨`autoImplicit, false⟩,\n"+
			"  ⟨`backward.whnf.reducibleClassField, false⟩,\n"+
			"  ⟨`maxSynthPendingDepth, .ofNat 3⟩\n"+
			"] ++ linterSet\n\n"+
			"abbrev aliasOpts := sharedOpts\n\n"+
			"package «lean-dsl-pkg» where\n"+
			"  leanOptions := aliasOpts\n\n"+
			"@[default_target]\n"+
			"lean_lib CoreLib where\n"+
			"  srcDir := \"src\"\n"+
			"  roots := #[`Alpha, `Beta]\n\n"+
			"lean_lib SuiteTests where\n"+
			"  globs := #[`SuiteTests.+]\n"+
			"  leanOptions := aliasOpts.push ⟨`relaxedAutoImplicit, false⟩ |>.push ⟨`weak.linter.privateModule, false⟩\n"+
			"  allowNonModules := true\n\n"+
			"lean_lib SingleLine where leanOptions := #[⟨`autoImplicit, true⟩]\n")

		layout, err := discoverProjectWithOptions(ctx, cacheRoot, proj, "", discoverOptions{
			ClientEnv: toolchain.SanitizeClientEnv(os.Environ(), nil, nil),
		})
		if err != nil {
			t.Fatalf("DiscoverProjectWithOptions(eval) lakefile.lean: %v", err)
		}
		if layout.PackageName != "lean-dsl-pkg" {
			t.Fatalf("PackageName = %q", layout.PackageName)
		}
		if !reflect.DeepEqual(layout.DefaultTargets, []string{"CoreLib"}) {
			t.Fatalf("DefaultTargets = %#v", layout.DefaultTargets)
		}
		wantPkgOpts := []LeanOption{
			{Name: "weak.linter.mathlibStandardSet", Value: true},
			{Name: "autoImplicit", Value: false},
			{Name: "backward.whnf.reducibleClassField", Value: false},
			{Name: "linter.style.header", Value: true},
			{Name: "maxSynthPendingDepth", Value: int64(3)},
		}
		if !reflect.DeepEqual(layout.SemanticOpts, wantPkgOpts) {
			t.Fatalf("pkg SemanticOpts = %#v, want %#v", layout.SemanticOpts, wantPkgOpts)
		}
		if len(layout.Libs) != 3 {
			t.Fatalf("len(Libs) = %d: %+v", len(layout.Libs), layout.Libs)
		}
		if !reflect.DeepEqual(layout.Libs[0].Roots, []string{"Alpha", "Beta"}) ||
			layout.Libs[0].SrcDir != filepath.Join(layout.ProjectRoot, "src") {
			t.Fatalf("CoreLib parsed wrong: %+v", layout.Libs[0])
		}
		suiteOpts := layout.semanticOptsForFile(filepath.Join(layout.ProjectRoot, "SuiteTests", "Check.lean"))
		wantSuiteOpts := []LeanOption{
			{Name: "weak.linter.mathlibStandardSet", Value: true},
			{Name: "weak.linter.privateModule", Value: false},
			{Name: "autoImplicit", Value: false},
			{Name: "backward.whnf.reducibleClassField", Value: false},
			{Name: "linter.style.header", Value: true},
			{Name: "maxSynthPendingDepth", Value: int64(3)},
			{Name: "relaxedAutoImplicit", Value: false},
		}
		if !reflect.DeepEqual(suiteOpts, wantSuiteOpts) {
			t.Fatalf("SuiteTests opts = %#v, want %#v", suiteOpts, wantSuiteOpts)
		}
		singleOpts := layout.semanticOptsForFile(filepath.Join(layout.ProjectRoot, "SingleLine", "X.lean"))
		foundSingleAuto := false
		for _, o := range singleOpts {
			if o.Name == "autoImplicit" && o.Value == true {
				foundSingleAuto = true
			}
		}
		if !foundSingleAuto {
			t.Fatalf("single-line where override failed: %#v", singleOpts)
		}
	})
}

func makeSyntheticDonorRepo(t *testing.T, tcID string) string {
	t.Helper()
	donor := t.TempDir()
	mustWriteFile(t, filepath.Join(donor, "lean-toolchain"), tcID+"\n")
	mustWriteFile(t, filepath.Join(donor, "lakefile.toml"), `
name = "synth"
[leanOptions]
autoImplicit = false
[[lean_lib]]
name = "Synth"
`)
	mustWriteFile(t, filepath.Join(donor, "lake-manifest.json"), `{
  "version": "1.1.0",
  "name": "synth",
  "lakeDir": ".lake",
  "packagesDir": ".lake/packages",
  "packages": [
    {"name": "extpkg", "rev": "1111111111111111111111111111111111111111"}
  ]
}`)
	mustWriteFile(t, filepath.Join(donor, "Synth", "Base.lean"), "module\npublic def baseVal : Nat := 1\n")
	mustWriteFile(t, filepath.Join(donor, "Synth", "Client.lean"), "module\npublic import Synth.Base\nimport ExtPkg\npublic theorem ok : baseVal = 1 := rfl\n")

	runGit(t, donor, "init")
	runGit(t, donor, "add", ".")
	runGit(t, donor, "commit", "-m", "initial")

	mustWriteFile(t, filepath.Join(donor, ".lake", "packages", "extpkg", ".lake", "build", "lib", "lean", "ExtPkg.olean"), "fake-ext-olean")
	now := time.Now().Add(2 * time.Second)
	for _, ext := range []string{".olean", ".olean.server", ".olean.private"} {
		p := filepath.Join(donor, ".lake", "build", "lib", "lean", "Synth", "Base"+ext)
		mustWriteFile(t, p, "fake-base"+ext)
		_ = os.Chtimes(p, now, now)
	}
	return donor
}

func writeTestDonorRecord(t *testing.T, cacheRoot, wtDir, donorDir string) OverlayDir {
	t.Helper()
	realDonor, err := toolchain.CanonicalPathAllowMissingTail(donorDir)
	if err != nil {
		t.Fatalf("canonical donor %s: %v", donorDir, err)
	}
	ovDir, _, realWT, err := overlayPaths(cacheRoot, wtDir)
	if err != nil {
		t.Fatalf("OverlayPaths %s: %v", wtDir, err)
	}
	rec := donorRecord{
		SchemaVersion: 1,
		WorktreeDir:   realWT,
		DonorDir:      realDonor,
		RecordedUnix:  time.Now().Unix(),
	}
	if err := fsutil.WriteJSONAtomic(ovDir.DonorRecordPath(), rec); err != nil {
		t.Fatalf("write donor.json: %v", err)
	}
	return ovDir
}

func TestWorktreeCommondirAndDonorIsolation(t *testing.T) {
	tcID := installedTestToolchainID(t)
	ctx := context.Background()
	cacheRoot := t.TempDir()
	donor := makeSyntheticDonorRepo(t, tcID)

	tmpCopy, err := os.MkdirTemp("/tmp", "lean-fast-4a-test-wtcopy-*")
	if err != nil {
		t.Fatal(err)
	}
	defer os.RemoveAll(tmpCopy)

	for _, rel := range []string{"lean-toolchain", "lakefile.toml", "lake-manifest.json", "Synth/Base.lean", "Synth/Client.lean"} {
		b, err := os.ReadFile(filepath.Join(donor, rel))
		if err != nil {
			t.Fatal(err)
		}
		mustWriteFile(t, filepath.Join(tmpCopy, rel), string(b))
	}

	discovered, err := discoverProject(ctx, cacheRoot, tmpCopy, donor)
	if err != nil {
		t.Fatalf("DiscoverProject on non-git /tmp copy with explicit donor: %v", err)
	}
	if len(discovered.PackageSearchDirs) != 1 || len(discovered.MissingPackages) != 0 {
		t.Fatalf("expected 1 borrowed package, got dirs=%v missing=%v", discovered.PackageSearchDirs, discovered.MissingPackages)
	}
	if _, err := os.Lstat(filepath.Join(tmpCopy, ".lake")); !os.IsNotExist(err) {
		t.Fatalf(".lake unexpectedly created inside worktree copy: err=%v", err)
	}
	if status := runGit(t, donor, "status", "--porcelain", "--ignored"); status != "" {
		var nonLake []string
		for _, line := range strings.Split(status, "\n") {
			if !strings.Contains(line, ".lake/") {
				nonLake = append(nonLake, line)
			}
		}
		if len(nonLake) > 0 {
			t.Fatalf("donor repo polluted: %v", nonLake)
		}
	}

	ovDir := writeTestDonorRecord(t, cacheRoot, tmpCopy, donor)
	rediscovered, err := discoverProject(ctx, cacheRoot, tmpCopy, "")
	if err != nil {
		t.Fatalf("rediscover linked /tmp copy via donor.json: %v", err)
	}
	if len(rediscovered.PackageSearchDirs) != 1 || len(rediscovered.MissingPackages) != 0 {
		t.Fatalf("expected 1 borrowed package from donor.json, got dirs=%v missing=%v",
			rediscovered.PackageSearchDirs, rediscovered.MissingPackages)
	}
	if err := os.RemoveAll(string(ovDir)); err != nil {
		t.Fatalf("remove overlay dir: %v", err)
	}

	wtBase, err := os.MkdirTemp("/tmp", "lean-fast-4a-test-gitwt-*")
	if err != nil {
		t.Fatal(err)
	}
	defer os.RemoveAll(wtBase)
	gitWT := filepath.Join(wtBase, "wt-branch")

	runGit(t, donor, "worktree", "add", "-b", "feat/test-wt", gitWT)
	defer func() {
		cmd := exec.Command("git", "-C", donor, "worktree", "remove", "--force", gitWT)
		_ = cmd.Run()
	}()
	if _, err := os.Lstat(filepath.Join(gitWT, ".lake")); !os.IsNotExist(err) {
		t.Fatalf(".lake created inside git worktree: %v", err)
	}
	viaCommonDir, err := discoverProject(ctx, cacheRoot, gitWT, "")
	if err != nil {
		t.Fatalf("DiscoverProject via git commondir: %v", err)
	}
	if viaCommonDir.DonorRoot == "" || len(viaCommonDir.PackageSearchDirs) != 1 {
		t.Fatalf("git worktree commondir failed to locate primary donor: %+v", viaCommonDir)
	}

	badTCDonor := t.TempDir()
	mustWriteFile(t, filepath.Join(badTCDonor, "lean-toolchain"), "leanprover/lean4:v4.0.0\n")
	if _, err := discoverProject(ctx, cacheRoot, tmpCopy, badTCDonor); err == nil || !strings.Contains(err.Error(), "toolchain") {
		t.Fatalf("expected toolchain mismatch error, got %v", err)
	}

	mustWriteFile(t, filepath.Join(tmpCopy, "lake-manifest.json"), `{
  "version": "1.1.0",
  "name": "synth",
  "packages": [
    {"name": "extpkg", "rev": "2222222222222222222222222222222222222222"}
  ]
}`)
	mismatched, err := discoverProject(ctx, cacheRoot, tmpCopy, donor)
	if err != nil {
		t.Fatalf("DiscoverProject with rev mismatch: %v", err)
	}
	if !reflect.DeepEqual(mismatched.MissingPackages, []string{"extpkg"}) || mismatched.DonorLocalBuildDir != "" {
		t.Fatalf("expected extpkg refused on rev mismatch and empty DonorLocalBuildDir, got missing=%v localBuild=%q",
			mismatched.MissingPackages, mismatched.DonorLocalBuildDir)
	}
	_, err = PlanCheck(ctx, cacheRoot, CheckPlanInput{
		WorktreeDir:   tmpCopy,
		Targets:       []string{"Synth.Client"},
		DonorOverride: donor,
	})
	if err == nil || !strings.Contains(err.Error(), "extpkg") {
		t.Fatalf("expected actionable missing package error for ExtPkg, got %v", err)
	}
}

func TestPlanCheckDAGRuntimeIRSkipDonorStdinAndLocalArts(t *testing.T) {
	tcID := installedTestToolchainID(t)
	ctx := context.Background()
	cacheRoot := t.TempDir()

	t.Run("cycles_detected_with_path", func(t *testing.T) {
		proj := t.TempDir()
		mustWriteFile(t, filepath.Join(proj, "lean-toolchain"), tcID+"\n")
		mustWriteFile(t, filepath.Join(proj, "lakefile.toml"), "name = \"cyc\"\n[[lean_lib]]\nname = \"Cyc\"\n")
		mustWriteFile(t, filepath.Join(proj, "Cyc", "A.lean"), "module\npublic import Cyc.B\n")
		mustWriteFile(t, filepath.Join(proj, "Cyc", "B.lean"), "module\npublic import Cyc.C\n")
		mustWriteFile(t, filepath.Join(proj, "Cyc", "C.lean"), "module\npublic import Cyc.A\n")

		_, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
			WorktreeDir: proj,
			Targets:     []string{"Cyc.A"},
		})
		if err == nil || !strings.Contains(err.Error(), "cycle") || !strings.Contains(err.Error(), "->") {
			t.Fatalf("expected cycle error with arrow path, got %v", err)
		}

		mustWriteFile(t, filepath.Join(proj, "Cyc", "Self.lean"), "import Cyc.Self\n")
		_, err = PlanCheck(ctx, cacheRoot, CheckPlanInput{
			WorktreeDir: proj,
			Targets:     []string{"Cyc.Self"},
		})
		if err == nil || !strings.Contains(err.Error(), "Cyc.Self -> Cyc.Self") {
			t.Fatalf("expected self-cycle error, got %v", err)
		}
	})

	t.Run("topo_levels_and_runtime_ir_propagation", func(t *testing.T) {
		proj := t.TempDir()
		mustWriteFile(t, filepath.Join(proj, "lean-toolchain"), tcID+"\n")
		mustWriteFile(t, filepath.Join(proj, "lakefile.toml"), `
name = "dag"
[[lean_lib]]
name = "Dag"
[[lean_lib]]
name = "DagTests"
roots = []
globs = ["DagTests.+"]
allowNonModules = true
[[lean_exe]]
name = "helper"
srcDir = "scripts"
root = "Helper"
`)
		mustWriteFile(t, filepath.Join(proj, "Dag", "M0.lean"), "module\npublic def m0 := 0\n")
		mustWriteFile(t, filepath.Join(proj, "Dag", "M1.lean"), "module\npublic import Dag.M0\n")
		mustWriteFile(t, filepath.Join(proj, "Dag", "MetaTop.lean"), "module\nmeta import Dag.M1\n")

		mustWriteFile(t, filepath.Join(proj, "Dag", "A0.lean"), "module\npublic def a0 := 0\n")
		mustWriteFile(t, filepath.Join(proj, "Dag", "A1.lean"), "module\npublic import Dag.A0\n")
		mustWriteFile(t, filepath.Join(proj, "Dag", "AllTop.lean"), "module\nimport all Dag.A1\n")

		mustWriteFile(t, filepath.Join(proj, "Dag", "N0.lean"), "module\npublic def n0 := 0\n")
		mustWriteFile(t, filepath.Join(proj, "Dag", "N1.lean"), "module\npublic import Dag.N0\n")
		mustWriteFile(t, filepath.Join(proj, "DagTests", "NonMod.lean"), "import Dag.N1\n")
		mustWriteFile(t, filepath.Join(proj, "scripts", "Helper.lean"), "def main : IO Unit := pure ()\n")

		plan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
			WorktreeDir: proj,
			All:         true,
		})
		if err != nil {
			t.Fatalf("PlanCheck --all: %v", err)
		}
		if len(plan.Levels) != 3 {
			t.Fatalf("expected 3 topological levels, got %d", len(plan.Levels))
		}

		byMod := make(map[string]PlannedModule)
		levelOf := make(map[string]int)
		for lv, slice := range plan.Levels {
			for _, pm := range slice {
				byMod[pm.Module] = pm
				levelOf[pm.Module] = lv
			}
		}
		if _, leakedExe := byMod["Helper"]; leakedExe {
			t.Fatal("lean_exe script leaked into --all library check")
		}
		if levelOf["Dag.M0"] != 0 || levelOf["Dag.M1"] != 1 || levelOf["Dag.MetaTop"] != 2 {
			t.Fatalf("bad topological levels: %v", levelOf)
		}
		if !byMod["Dag.M1"].NeedsRuntimeIR || !byMod["Dag.M0"].NeedsRuntimeIR {
			t.Fatalf("meta import failed to propagate NeedsRuntimeIR transitively: M1=%v M0=%v",
				byMod["Dag.M1"].NeedsRuntimeIR, byMod["Dag.M0"].NeedsRuntimeIR)
		}
		if !byMod["Dag.A1"].NeedsRuntimeIR || byMod["Dag.A0"].NeedsRuntimeIR {
			t.Fatalf("import all should demand IR on A1 (true) but NOT transitively on A0 (false): A1=%v A0=%v",
				byMod["Dag.A1"].NeedsRuntimeIR, byMod["Dag.A0"].NeedsRuntimeIR)
		}
		if !byMod["Dag.N1"].NeedsRuntimeIR || !byMod["Dag.N0"].NeedsRuntimeIR {
			t.Fatalf("non-module importer failed to demand transitive IR: N1=%v N0=%v",
				byMod["Dag.N1"].NeedsRuntimeIR, byMod["Dag.N0"].NeedsRuntimeIR)
		}
	})

	t.Run("git_dirty_stdin_volatile_donor_and_overlay_skip", func(t *testing.T) {
		donor := makeSyntheticDonorRepo(t, tcID)
		wtBase, err := os.MkdirTemp("/tmp", "lean-fast-4a-test-planwt-*")
		if err != nil {
			t.Fatal(err)
		}
		defer os.RemoveAll(wtBase)
		wt := filepath.Join(wtBase, "wt")
		runGit(t, donor, "worktree", "add", "-b", "feat/plan", wt)
		defer func() {
			cmd := exec.Command("git", "-C", donor, "worktree", "remove", "--force", wt)
			_ = cmd.Run()
		}()

		cleanPlan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{WorktreeDir: wt})
		if err != nil {
			t.Fatalf("clean git dirty plan: %v", err)
		}
		if len(cleanPlan.Levels) != 0 {
			t.Fatalf("expected 0 levels on clean git worktree, got %d", len(cleanPlan.Levels))
		}

		mustWriteFile(t, filepath.Join(wt, "Synth", "Client.lean"),
			"module\npublic import Synth.Base\nimport ExtPkg\npublic theorem edited : baseVal = 1 := rfl\n")
		mustWriteFile(t, filepath.Join(wt, "Synth", "Untracked.lean"),
			"module\npublic import Synth.Base\npublic theorem u : baseVal = 1 := rfl\n")

		dirtyPlan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{WorktreeDir: wt})
		if err != nil {
			t.Fatalf("dirty git plan: %v", err)
		}
		if len(dirtyPlan.Levels) != 2 {
			t.Fatalf("expected 2 levels (Base -> Client, Untracked), got %d", len(dirtyPlan.Levels))
		}
		baseNode := dirtyPlan.Levels[0][0]
		if baseNode.Module != "Synth.Base" || baseNode.InitialPlan != PlanLinkDonor || baseNode.PreResolved == nil {
			t.Fatalf("expected unmodified Synth.Base classified as PlanLinkDonor, got %+v", baseNode)
		}
		for _, pm := range dirtyPlan.Levels[1] {
			if pm.InitialPlan != PlanElaborate || !pm.IsTarget || pm.IsVolatile || pm.EmitOleanBase == "" {
				t.Fatalf("unexpected level-1 dirty target state: %+v", pm)
			}
		}

		stdinTarget := filepath.Join(wt, "Synth", "EphemeralBuf.lean")
		stdinPlan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
			WorktreeDir: wt,
			Stdin: &StdinOverlay{
				Target:  stdinTarget,
				Content: []byte("module\npublic import Synth.Base\npublic theorem live : baseVal = 1 := rfl\n"),
			},
		})
		if err != nil {
			t.Fatalf("StdinOverlay plan: %v", err)
		}
		if len(stdinPlan.Levels) != 2 {
			t.Fatalf("expected 2 levels for stdin buffer, got %d", len(stdinPlan.Levels))
		}
		ephem := stdinPlan.Levels[1][0]
		if !ephem.IsVolatile || ephem.EmitOleanBase != "" || ephem.InitialPlan != PlanElaborate || ephem.Module != "Synth.EphemeralBuf" {
			t.Fatalf("StdinOverlay invariants violated: %+v", ephem)
		}
		if stdinPlan.Levels[0][0].IsVolatile || stdinPlan.Levels[0][0].InitialPlan != PlanLinkDonor {
			t.Fatalf("stdin local dep Synth.Base mistreated: %+v", stdinPlan.Levels[0][0])
		}

		clientPM := dirtyPlan.Levels[1][0]
		if clientPM.Module != "Synth.Client" {
			clientPM = dirtyPlan.Levels[1][1]
		}
		clientResolved := map[string]ResolvedModuleArtifact{
			"Synth.Base": *baseNode.PreResolved,
		}
		clientCASKey := ComputeModuleCASKeyForModule(dirtyPlan.Layout.Toolchain.Digest, dirtyPlan.Layout.PackageName, clientPM, clientResolved)
		clientCASLib := ModuleCASOverlayLib(cacheRoot, clientCASKey)
		clientCASBase := ModuleArtifactBase(string(clientCASLib), clientPM.Module)
		for _, ext := range []string{"", ".server", ".private"} {
			mustWriteFile(t, clientCASBase+ext, "overlay-olean"+ext)
		}
		err = SaveFastModuleMeta(clientCASLib, FastModuleMeta{
			Module:           "Synth.Client",
			IsModule:         true,
			HeaderPrelude:    clientPM.Header.Prelude,
			DirectImports:    clientPM.Header.Imports,
			WroteIR:          false,
			BackendCompiled:  true,
			SourceHash:       clientPM.SourceHash.Hex(),
			SemanticOptsHash: clientPM.OptsHash.Hex(),
			UpstreamExportHashes: map[string]string{
				"Synth.Base": baseNode.PreResolved.OleanExportHash,
			},
			OleanExportHash:      "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
			ModuleAutomationHash: "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
			AxiomDigest:          "cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc",
			OleanParts:           []string{clientCASBase, clientCASBase + ".server", clientCASBase + ".private"},
		})
		if err != nil {
			t.Fatalf("SaveFastModuleMeta: %v", err)
		}

		skipPlan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
			WorktreeDir: wt,
			Targets:     []string{"Synth.Client"},
		})
		if err != nil {
			t.Fatalf("skipPlan: %v", err)
		}
		if skipPlan.Levels[1][0].InitialPlan != PlanSkipOverlay {
			t.Fatalf("expected PlanSkipOverlay for unchanged Synth.Client, got %s", skipPlan.Levels[1][0].InitialPlan)
		}

		_ = SaveFastModuleMeta(clientCASLib, FastModuleMeta{
			Module:               "Synth.Client",
			IsModule:             true,
			WroteIR:              false,
			BackendCompiled:      true,
			SourceHash:           clientPM.SourceHash.Hex(),
			SemanticOptsHash:     clientPM.OptsHash.Hex(),
			UpstreamExportHashes: map[string]string{"Synth.Base": "stale-upstream-hash"},
			OleanExportHash:      "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
			ModuleAutomationHash: "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
		})
		invalidatedPlan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
			WorktreeDir: wt,
			Targets:     []string{"Synth.Client"},
		})
		if err != nil {
			t.Fatal(err)
		}
		if invalidatedPlan.Levels[1][0].InitialPlan != PlanElaborate {
			t.Fatalf("stale UpstreamExportHashes failed to invalidate overlay: %s", invalidatedPlan.Levels[1][0].InitialPlan)
		}
	})

	t.Run("build_local_arts_import_lattice_trimming", func(t *testing.T) {
		mkRes := func(name string, withIR bool) ResolvedModuleArtifact {
			var ir []string
			if withIR {
				ir = []string{"/" + name + ".ir.sig", "/" + name + ".ir"}
			}
			return ResolvedModuleArtifact{
				Module:               name,
				IsModule:             true,
				BaseOleanPath:        "/" + name + ".olean",
				OleanParts:           []string{"/" + name + ".olean", "/" + name + ".olean.server", "/" + name + ".olean.private"},
				IRParts:              ir,
				OleanExportHash:      "exp-" + name,
				ModuleAutomationHash: "auto-" + name,
			}
		}
		pubLeafHdr, _ := leanlex.ScanHeader([]byte("module\n"))
		privLeafHdr, _ := leanlex.ScanHeader([]byte("module\n"))
		midHdr, _ := leanlex.ScanHeader([]byte("module\npublic import PubLeaf\nimport PrivLeaf\n"))
		rootPubHdr, _ := leanlex.ScanHeader([]byte("module\npublic import Mid\n"))
		rootAllHdr, _ := leanlex.ScanHeader([]byte("module\nimport all Mid\n"))
		rootNonModHdr, _ := leanlex.ScanHeader([]byte("import Mid\n"))

		depHdrs := map[string]ParsedHeader{
			"PubLeaf":  pubLeafHdr,
			"PrivLeaf": privLeafHdr,
			"Mid":      midHdr,
		}
		resolved := map[string]ResolvedModuleArtifact{
			"PubLeaf":  mkRes("PubLeaf", true),
			"PrivLeaf": mkRes("PrivLeaf", true),
			"Mid":      mkRes("Mid", true),
		}

		artsPub, err := BuildLocalArtsForModule(rootPubHdr, depHdrs, resolved)
		if err != nil {
			t.Fatalf("BuildLocalArtsForModule(rootPub): %v", err)
		}
		wantPub := []LocalArtSpec{
			{Module: "Mid", OleanParts: []string{"/Mid.olean"}},
			{Module: "PubLeaf", OleanParts: []string{"/PubLeaf.olean"}},
		}
		if !reflect.DeepEqual(artsPub, wantPub) {
			t.Fatalf("artsPub =\n%+v\nwant:\n%+v", artsPub, wantPub)
		}

		artsAll, err := BuildLocalArtsForModule(rootAllHdr, depHdrs, resolved)
		if err != nil {
			t.Fatalf("BuildLocalArtsForModule(rootAll): %v", err)
		}
		wantAll := []LocalArtSpec{
			{
				Module:     "Mid",
				OleanParts: []string{"/Mid.olean", "/Mid.olean.server", "/Mid.olean.private"},
				IRParts:    []string{"/Mid.ir.sig", "/Mid.ir"},
				ImportAll:  true,
			},
			{Module: "PrivLeaf", OleanParts: []string{"/PrivLeaf.olean"}},
			{Module: "PubLeaf", OleanParts: []string{"/PubLeaf.olean"}},
		}
		if !reflect.DeepEqual(artsAll, wantAll) {
			t.Fatalf("artsAll =\n%+v\nwant:\n%+v", artsAll, wantAll)
		}

		artsNonMod, err := BuildLocalArtsForModule(rootNonModHdr, depHdrs, resolved)
		if err != nil {
			t.Fatalf("BuildLocalArtsForModule(rootNonMod): %v", err)
		}
		if len(artsNonMod) != 3 {
			t.Fatalf("expected non-module importer to load all 3 modules with IR, got %+v", artsNonMod)
		}
		for _, a := range artsNonMod {
			if len(a.OleanParts) != 3 || len(a.IRParts) != 2 {
				t.Fatalf("non-module art incomplete: %+v", a)
			}
		}
	})
}

func BenchmarkScanHeader(b *testing.B) {
	src := []byte("/- Copyright 2026 -/\nmodule\npublic import DemoPkg.Init\npublic import Mathlib.Tactic.Lemma\nimport DemoPkg.Probability.PMF\n/-! # Doc -/\npublic section\n")
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if _, err := leanlex.ScanHeader(src); err != nil {
			b.Fatal(err)
		}
	}
}

func TestFastModuleMetaRejectsKernelSkippedSchema(t *testing.T) {
	lib := OverlayLibDir(filepath.Join(t.TempDir(), "lib", "lean"))
	err := SaveFastModuleMeta(lib, FastModuleMeta{
		Module:             "Pkg.Mod",
		HeaderRootStatus:   HeaderRootListed,
		OleanExportHash:    "abc",
		HasStubbedTheorems: true,
		SorryCount:         1,
		SorryDecls:         []string{"Pkg.Mod.thm"},
		Diagnostics: []CachedModuleDiag{
			{Line: 4, Col: 2, Severity: "warning", IsSorry: true, Message: "declaration uses `sorry`"},
		},
	})
	if err != nil {
		t.Fatalf("SaveFastModuleMeta: %v", err)
	}
	loaded, err := loadFastModuleMeta(lib, "Pkg.Mod")
	if err != nil {
		t.Fatalf("current v=%d schema must load: %v", FastMetaSchemaVersion, err)
	}
	if loaded.SchemaVersion != FastMetaSchemaVersion || loaded.WarningCount != 1 || loaded.HeaderRootStatus != HeaderRootListed || !loaded.HasStubbedTheorems {
		t.Fatalf("unexpected loaded v=%d meta: %+v", FastMetaSchemaVersion, loaded)
	}

	path := ModuleMetaPath(lib, "Pkg.Mod")
	raw, err := os.ReadFile(path)
	if err != nil {
		t.Fatalf("read meta: %v", err)
	}

	for _, staleVer := range []int{1, 2, 3, 4, 5} {
		var fields map[string]any
		if err := json.Unmarshal(raw, &fields); err != nil {
			t.Fatalf("decode meta: %v", err)
		}
		fields["v"] = staleVer
		old, err := json.Marshal(fields)
		if err != nil {
			t.Fatalf("encode meta: %v", err)
		}
		if err := os.WriteFile(path, old, 0o600); err != nil {
			t.Fatalf("write meta: %v", err)
		}
		if _, err := loadFastModuleMeta(lib, "Pkg.Mod"); err == nil {
			t.Fatalf("schema v=%d must be rejected", staleVer)
		}
	}

	var tampered map[string]any
	if err := json.Unmarshal(raw, &tampered); err != nil {
		t.Fatal(err)
	}
	tampered["warning_count"] = 5
	badBytes, _ := json.Marshal(tampered)
	if err := os.WriteFile(path, badBytes, 0o600); err != nil {
		t.Fatal(err)
	}
	if _, err := loadFastModuleMeta(lib, "Pkg.Mod"); err == nil {
		t.Fatal("mismatched warning_count vs diagnostics must be rejected")
	}
}

func TestExactKeyOptionFoldingAndWeakFirstOrdering(t *testing.T) {
	cases := []struct {
		name   string
		layers [][]LeanOption
		want   []LeanOption
	}{
		{
			name: "pkg_weak_and_lib_strict_remain_distinct_weak_sorted_first",
			layers: [][]LeanOption{
				{{Name: "weak.linter.foo", Value: true}},
				{{Name: "linter.foo", Value: false}},
			},
			want: []LeanOption{
				{Name: "weak.linter.foo", Value: true},
				{Name: "linter.foo", Value: false},
			},
		},
		{
			name: "pkg_strict_never_clobbered_by_target_weak",
			layers: [][]LeanOption{
				{{Name: "linter.unusedVariables", Value: true}},
				{{Name: "weak.linter.unusedVariables", Value: false}},
			},
			want: []LeanOption{
				{Name: "weak.linter.unusedVariables", Value: false},
				{Name: "linter.unusedVariables", Value: true},
			},
		},
		{
			name: "pkg_strict_false_never_clobbered_by_target_weak_true",
			layers: [][]LeanOption{
				{{Name: "linter.unusedVariables", Value: false}},
				{{Name: "weak.linter.unusedVariables", Value: true}},
			},
			want: []LeanOption{
				{Name: "weak.linter.unusedVariables", Value: true},
				{Name: "linter.unusedVariables", Value: false},
			},
		},
		{
			name: "exact_key_last_writer_wins",
			layers: [][]LeanOption{
				{{Name: "weak.linter.bar", Value: true}, {Name: "weak.linter.num", Value: 10}},
				{{Name: "weak.linter.bar", Value: false}, {Name: "weak.linter.num", Value: uint32(25)}},
			},
			want: []LeanOption{
				{Name: "weak.linter.bar", Value: false},
				{Name: "weak.linter.num", Value: int64(25)},
			},
		},
		{
			name: "intra_layer_exact_keys_weak_precedes_strict",
			layers: [][]LeanOption{
				{
					{Name: "weak.x", Value: true},
					{Name: "x", Value: true},
					{Name: "weak.x", Value: false},
				},
			},
			want: []LeanOption{
				{Name: "weak.x", Value: false},
				{Name: "x", Value: true},
			},
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got := lakefile.FoldLeanOptions(tc.layers...)
			if !reflect.DeepEqual(got, tc.want) {
				t.Fatalf("FoldLeanOptions = %#v, want %#v", got, tc.want)
			}
		})
	}
}

func TestLakefileLeanModifiersOrderAndWeakMap(t *testing.T) {
	if testing.Short() {
		t.Skip("skipping live Lean subprocess test in -short mode")
	}
	tcID := installedTestToolchainID(t)
	ctx := context.Background()
	proj := t.TempDir()
	mustWriteFile(t, filepath.Join(proj, "lean-toolchain"), tcID+"\n")
	src := `import Lake
open Lake DSL

private abbrev privLinters : Array LeanOption := #[
  ⟨` + "`" + `linter.missingDocs, true⟩,
  ⟨` + "`" + `linter.style.longFile, .ofNat 1500⟩
]

private def localExtra : Array LeanOption := #[
  ⟨` + "`" + `custom.nat, .ofNat 7⟩,
  ⟨` + "`" + `sat.solver, .ofString "z3 -in"⟩
]

namespace OptHelpers
protected abbrev baseSet :=
  privLinters.map fun s ↦ { s with name := ` + "`" + `weak ++ s.name }
end OptHelpers

package demo where
  leanOptions := #[
    ⟨` + "`" + `linter.overrideMe, true⟩,
    ⟨` + "`" + `weak.linter.missingDocs, true⟩
  ] ++ #[
    ⟨` + "`" + `weak.linter.overrideMe, false⟩
  ]

lean_lib Demo where
  leanOptions :=
    OptHelpers.baseSet ++
    localExtra ++
    #[⟨` + "`" + `weak.linter.missingDocs, false⟩]
`
	lakePath := filepath.Join(proj, "lakefile.lean")
	mustWriteFile(t, lakePath, src)
	tc, err := toolchain.Resolve(ctx, proj, toolchain.ResolveOptions{})
	if err != nil {
		t.Fatalf("toolchain.Resolve: %v", err)
	}
	cfg, err := lakefile.Load(ctx, tc, proj, lakePath, "lean", lakefile.LoadOptions{ClientEnv: toolchain.SanitizeClientEnv(os.Environ(), nil, nil)})
	if err != nil {
		t.Fatalf("lakefile.Load(eval): %v", err)
	}
	wantPkg := []LeanOption{
		{Name: "weak.linter.missingDocs", Value: true},
		{Name: "weak.linter.overrideMe", Value: false},
		{Name: "linter.overrideMe", Value: true},
	}
	if !reflect.DeepEqual(cfg.SemanticOpts, wantPkg) {
		t.Fatalf("pkg opts = %#v, want %#v", cfg.SemanticOpts, wantPkg)
	}
	if len(cfg.Libs) != 1 {
		t.Fatalf("libs = %+v", cfg.Libs)
	}
	wantMerged := []LeanOption{
		{Name: "weak.linter.missingDocs", Value: false},
		{Name: "weak.linter.overrideMe", Value: false},
		{Name: "weak.linter.style.longFile", Value: int64(1500)},
		{Name: "custom.nat", Value: int64(7)},
		{Name: "linter.overrideMe", Value: true},
		{Name: "sat.solver", Value: "z3 -in"},
	}
	if !reflect.DeepEqual(cfg.Libs[0].SemanticOpts, wantMerged) {
		t.Fatalf("merged lib opts = %#v, want %#v", cfg.Libs[0].SemanticOpts, wantMerged)
	}
}

func TestSemanticOptionsHashLFOPTS2TypeDistinctness(t *testing.T) {
	ext := Hash256(sha256.Sum256([]byte("ext")))
	distinct := [][]LeanOption{
		{{Name: "opt.x", Value: true}},
		{{Name: "opt.x", Value: "true"}},
		{{Name: "opt.x", Value: int64(1)}},
		{{Name: "opt.x", Value: false}},
		{{Name: "opt.x", Value: int64(0)}},
		{{Name: "weak.opt.x", Value: true}},
	}
	seen := make(map[Hash256]int)
	for i, opts := range distinct {
		d, err := lakefile.SemanticOptionsHash(opts, ext)
		if err != nil {
			t.Fatalf("SemanticOptionsHash(%#v): %v", opts, err)
		}
		if prev, dup := seen[d]; dup {
			t.Fatalf("LFOPTS2 collision between %#v (case %d) and %#v (case %d)", distinct[prev], prev, opts, i)
		}
		seen[d] = i
	}

	intForms := []any{int(4), int64(4), uint64(4), json.Number("4"), float64(4)}
	ref, err := lakefile.SemanticOptionsHash([]LeanOption{{Name: "n", Value: int64(4)}}, ext)
	if err != nil {
		t.Fatalf("SemanticOptionsHash ref: %v", err)
	}
	for _, v := range intForms {
		got, err := lakefile.SemanticOptionsHash([]LeanOption{{Name: "n", Value: v}}, ext)
		if err != nil || got != ref {
			t.Fatalf("hash mismatch for %T(%v): got=%v ref=%v err=%v", v, v, got, ref, err)
		}
	}

	bad := []LeanOption{
		{Name: "", Value: true},
		{Name: "bad\x00name", Value: true},
		{Name: "frac", Value: float64(1.5)},
		{Name: "overflow", Value: uint64(math.MaxUint64)},
		{Name: "jsonfrac", Value: json.Number("2.25")},
		{Name: "slice", Value: []string{"no"}},
	}
	for _, b := range bad {
		if _, err := lakefile.SemanticOptionsHash([]LeanOption{b}, ext); err == nil {
			t.Fatalf("expected error for invalid option %#v", b)
		}
	}
}

func TestHeaderRootStatusAndOverlayInvalidation(t *testing.T) {
	tcID := installedTestToolchainID(t)
	ctx := context.Background()
	cacheRoot := t.TempDir()
	proj := t.TempDir()

	mustWriteFile(t, filepath.Join(proj, "lean-toolchain"), tcID+"\n")
	mustWriteFile(t, filepath.Join(proj, "lakefile.toml"), `
name = "hdr-status"
[[lean_lib]]
name = "Lib"
srcDir = "src"
roots = ["Pkg", "NoRoot"]
`)
	mustWriteFile(t, filepath.Join(proj, "Pkg.lean"), "module\npublic import Pkg.Sub.Unlisted\n")
	mustWriteFile(t, filepath.Join(proj, "src", "Pkg", "Sub", "Listed.lean"), "module\npublic def a := 1\n")
	mustWriteFile(t, filepath.Join(proj, "src", "Pkg", "Sub", "Unlisted.lean"), "module\npublic def b := 2\n")
	mustWriteFile(t, filepath.Join(proj, "src", "NoRoot", "Leaf.lean"), "module\npublic def c := 3\n")

	rootFile := filepath.Join(proj, "src", "Pkg.lean")
	mustWriteFile(t, rootFile, "module\npublic import Pkg.Sub.Listed\n")

	if got, ok := modPathToRootPath(filepath.Join(proj, "src", "Pkg", "Sub", "Listed.lean"), "Pkg.Sub.Listed"); !ok || got != rootFile {
		t.Fatalf("ModPathToRootPath = (%q, %v), want (%q, true)", got, ok, rootFile)
	}
	if _, ok := modPathToRootPath(filepath.Join(proj, "src", "Wrong", "Listed.lean"), "Pkg.Listed"); ok {
		t.Fatal("expected ModPathToRootPath mismatch to fail")
	}

	statusCases := []struct {
		file string
		mod  string
		want HeaderRootStatus
	}{
		{rootFile, "Pkg", HeaderRootSelf},
		{filepath.Join(proj, "src", "Pkg", "Sub", "Listed.lean"), "Pkg.Sub.Listed", HeaderRootListed},
		{filepath.Join(proj, "src", "Pkg", "Sub", "Unlisted.lean"), "Pkg.Sub.Unlisted", HeaderRootUnlisted},
		{filepath.Join(proj, "src", "NoRoot", "Leaf.lean"), "NoRoot.Leaf", HeaderRootAbsent},
		{filepath.Join(proj, "src", "Wrong", "Leaf.lean"), "Pkg.Leaf", HeaderRootAbsent},
	}
	for _, tc := range statusCases {
		if got, _ := classifyHeaderRootCached(tc.file, tc.mod, nil); got != tc.want {
			t.Fatalf("classifyHeaderRootCached(%s, %s) = %s (%d), want %s (%d)",
				tc.file, tc.mod, got, got, tc.want, tc.want)
		}
	}

	malformedDir := t.TempDir()
	mustWriteFile(t, filepath.Join(malformedDir, "Broken.lean"), "/- unterminated comment\nimport Broken.Leaf\n")
	mustWriteFile(t, filepath.Join(malformedDir, "Broken", "Leaf.lean"), "module\n")
	if got, _ := classifyHeaderRootCached(filepath.Join(malformedDir, "Broken", "Leaf.lean"), "Broken.Leaf", nil); got != HeaderRootMalformed {
		t.Fatalf("expected HeaderRootMalformed, got %s", got)
	}

	selfStdinPlan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
		WorktreeDir: proj,
		Stdin: &StdinOverlay{
			Target:  rootFile,
			Content: []byte("module\npublic import Pkg.Sub.Listed\npublic import Pkg.Sub.Unlisted\n"),
		},
	})
	if err != nil {
		t.Fatalf("selfStdinPlan: %v", err)
	}
	byMod := make(map[string]PlannedModule)
	for _, lvl := range selfStdinPlan.Levels {
		for _, pm := range lvl {
			byMod[pm.Module] = pm
		}
	}
	if byMod["Pkg"].HeaderRootStatus != HeaderRootSelf {
		t.Fatalf("Pkg HeaderRootStatus = %s, want self", byMod["Pkg"].HeaderRootStatus)
	}
	if byMod["Pkg.Sub.Unlisted"].HeaderRootStatus != HeaderRootUnlisted {
		t.Fatalf("stdin buffer on Pkg.lean must not replace disk Pkg.lean for Pkg.Sub.Unlisted, got %s",
			byMod["Pkg.Sub.Unlisted"].HeaderRootStatus)
	}

	p1, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
		WorktreeDir: proj,
		Targets:     []string{"Pkg.Sub.Unlisted"},
	})
	if err != nil {
		t.Fatal(err)
	}
	pmUnlisted := p1.Levels[0][0]
	if pmUnlisted.HeaderRootStatus != HeaderRootUnlisted {
		t.Fatalf("HeaderRootStatus = %s, want unlisted", pmUnlisted.HeaderRootStatus)
	}
	casUnlisted := ComputeModuleCASKeyForModule(
		p1.Layout.Toolchain.Digest, p1.Layout.PackageName, pmUnlisted, nil,
	)
	casLib := ModuleCASOverlayLib(cacheRoot, casUnlisted)
	base := ModuleArtifactBase(string(casLib), pmUnlisted.Module)
	for _, ext := range []string{"", ".server", ".private"} {
		mustWriteFile(t, base+ext, "olean"+ext)
	}
	if err := SaveFastModuleMeta(casLib, FastModuleMeta{
		Module:               pmUnlisted.Module,
		IsModule:             true,
		BackendCompiled:      true,
		HeaderPrelude:        pmUnlisted.Header.Prelude,
		DirectImports:        pmUnlisted.Header.Imports,
		HeaderRootStatus:     HeaderRootUnlisted,
		SourceHash:           pmUnlisted.SourceHash.Hex(),
		SemanticOptsHash:     pmUnlisted.OptsHash.Hex(),
		OleanExportHash:      "1111",
		ModuleAutomationHash: "2222",
		AxiomDigest:          "3333",
		OleanParts:           []string{base, base + ".server", base + ".private"},
	}); err != nil {
		t.Fatal(err)
	}

	pCached, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
		WorktreeDir: proj,
		Targets:     []string{"Pkg.Sub.Unlisted"},
	})
	if err != nil {
		t.Fatal(err)
	}
	if pCached.Levels[0][0].InitialPlan != PlanSkipOverlay {
		t.Fatalf("expected PlanSkipOverlay while unlisted, got %s", pCached.Levels[0][0].InitialPlan)
	}

	mustWriteFile(t, rootFile, "module\npublic import Pkg.Sub.Listed\npublic import Pkg.Sub.Unlisted\n")
	pAfterMkAll, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
		WorktreeDir: proj,
		Targets:     []string{"Pkg.Sub.Unlisted"},
	})
	if err != nil {
		t.Fatal(err)
	}
	pmListed := pAfterMkAll.Levels[0][0]
	if pmListed.HeaderRootStatus != HeaderRootListed {
		t.Fatalf("after root update HeaderRootStatus = %s, want listed", pmListed.HeaderRootStatus)
	}
	if pmListed.InitialPlan != PlanElaborate {
		t.Fatalf("root listing transition failed to invalidate cached unlisted artifact, got %s", pmListed.InitialPlan)
	}
}

func TestFastModuleMetaV3WarningsSorrySkipAndRelocation(t *testing.T) {
	tcID := installedTestToolchainID(t)
	ctx := context.Background()
	cacheRoot := t.TempDir()

	wtA := t.TempDir()
	wtB := t.TempDir()
	for _, wt := range []string{wtA, wtB} {
		mustWriteFile(t, filepath.Join(wt, "lean-toolchain"), tcID+"\n")
		mustWriteFile(t, filepath.Join(wt, "lakefile.toml"), "name = \"reloc\"\n[[lean_lib]]\nname = \"Reloc\"\n")
		mustWriteFile(t, filepath.Join(wt, "Reloc", "WarnSorry.lean"), "module\npublic theorem s (unused : Nat) : True := by sorry\n")
	}

	planA, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
		WorktreeDir: wtA,
		Targets:     []string{"Reloc.WarnSorry"},
	})
	if err != nil {
		t.Fatal(err)
	}
	pmA := planA.Levels[0][0]
	casKey := ComputeModuleCASKeyForModule(
		planA.Layout.Toolchain.Digest, planA.Layout.PackageName, pmA, nil,
	)
	casLib := ModuleCASOverlayLib(cacheRoot, casKey)
	base := ModuleArtifactBase(string(casLib), pmA.Module)
	for _, ext := range []string{"", ".server", ".private"} {
		mustWriteFile(t, base+ext, "olean"+ext)
	}

	ownRel := DehydrateCachedDiagFile(pmA.AbsFile, pmA.AbsFile, planA.Layout.ProjectRoot)
	dispRel := DehydrateCachedDiagFile("Reloc/WarnSorry.lean", pmA.AbsFile, planA.Layout.ProjectRoot)
	sibRel := DehydrateCachedDiagFile(filepath.Join(planA.Layout.ProjectRoot, "Reloc", "Macro.lean"), pmA.AbsFile, planA.Layout.ProjectRoot)
	if ownRel != "" || dispRel != "" || sibRel != "Reloc/Macro.lean" {
		t.Fatalf("unexpected dehydrated paths: own=%q disp=%q sib=%q", ownRel, dispRel, sibRel)
	}

	err = SaveFastModuleMeta(casLib, FastModuleMeta{
		Module:               pmA.Module,
		IsModule:             true,
		BackendCompiled:      true,
		HeaderPrelude:        pmA.Header.Prelude,
		DirectImports:        pmA.Header.Imports,
		HeaderRootStatus:     pmA.HeaderRootStatus,
		SourceHash:           pmA.SourceHash.Hex(),
		SemanticOptsHash:     pmA.OptsHash.Hex(),
		OleanExportHash:      "aaaa",
		ModuleAutomationHash: "bbbb",
		AxiomDigest:          "cccc",
		OleanParts:           []string{base, base + ".server", base + ".private"},
		SorryCount:           1,
		SorryDecls:           []string{"s"},
		Diagnostics: []CachedModuleDiag{
			{RelFile: ownRel, Line: 2, Col: 18, Severity: "warning", Message: "unused variable `unused`"},
			{RelFile: sibRel, Line: 2, Col: 43, Severity: "warning", IsSorry: true, Message: "declaration uses `sorry`"},
		},
	})
	if err != nil {
		t.Fatal(err)
	}

	planB, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
		WorktreeDir: wtB,
		Targets:     []string{"Reloc.WarnSorry"},
		DenySorry:   true,
	})
	if err != nil {
		t.Fatal(err)
	}
	pmB := planB.Levels[0][0]
	if pmB.InitialPlan != PlanSkipOverlay || pmB.PreResolved == nil {
		t.Fatalf("expected PlanSkipOverlay across worktrees with sorry+warnings, got %+v", pmB)
	}
	if pmB.PreResolved.WarningCount != 2 || pmB.PreResolved.SorryCount != 1 || !reflect.DeepEqual(pmB.PreResolved.SorryDecls, []string{"s"}) {
		t.Fatalf("unexpected PreResolved metadata: %+v", pmB.PreResolved)
	}
	gotOwnB := RehydrateCachedDiagAbsFile(pmB.PreResolved.Diagnostics[0].RelFile, pmB.AbsFile, planB.Layout.ProjectRoot)
	gotSibB := RehydrateCachedDiagAbsFile(pmB.PreResolved.Diagnostics[1].RelFile, pmB.AbsFile, planB.Layout.ProjectRoot)
	if gotOwnB != pmB.AbsFile {
		t.Fatalf("rehydrated own file = %q, want %q", gotOwnB, pmB.AbsFile)
	}
	wantSibB := filepath.Join(planB.Layout.ProjectRoot, "Reloc", "Macro.lean")
	if gotSibB != wantSibB {
		t.Fatalf("rehydrated sibling file = %q, want %q", gotSibB, wantSibB)
	}
}

func TestTOMLQuotedOptionKeysNegativeIntsAndArgDefines(t *testing.T) {
	tcID := installedTestToolchainID(t)
	ctx := context.Background()
	cacheRoot := t.TempDir()

	wtQuoted := t.TempDir()
	mustWriteFile(t, filepath.Join(wtQuoted, "lean-toolchain"), tcID+"\n")
	mustWriteFile(t, filepath.Join(wtQuoted, "lakefile.toml"), `name = "q"
[leanOptions]
"linter.missingDocs" = true
linter.unusedVariables = true

[[lean_lib]]
name = "Q"
moreLeanArgs = ["-Dlinter.docPrime=true"]
weakLeanArgs = ["-Dweak.linter.flexible=true"]
leanOptions = { weak.linter.unusedVariables = false }
`)
	mustWriteFile(t, filepath.Join(wtQuoted, "Q.lean"), "module\npublic def x : Nat := 1\n")

	plan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{WorktreeDir: wtQuoted, Targets: []string{"Q.lean"}})
	if err != nil {
		t.Fatalf("PlanCheck quoted/args: %v", err)
	}
	got := make(map[string]any)
	for _, o := range plan.Levels[0][0].SemanticOpts {
		got[o.Name] = o.Value
	}
	if got["«linter.missingDocs»"] != true {
		t.Fatalf("quoted dotted TOML key must encode as guillemeted single segment, got %v", got)
	}
	if got["linter.unusedVariables"] != true || got["weak.linter.unusedVariables"] != false {
		t.Fatalf("weak and strict keys must both survive distinctly: %v", got)
	}
	if got["linter.docPrime"] != true || got["weak.linter.flexible"] != true {
		t.Fatalf("expected moreLeanArgs/weakLeanArgs -D options, got %v", got)
	}

	wtNeg := t.TempDir()
	mustWriteFile(t, filepath.Join(wtNeg, "lean-toolchain"), tcID+"\n")
	mustWriteFile(t, filepath.Join(wtNeg, "lakefile.toml"), "name = \"neg\"\n[leanOptions]\nweak.foo = -5\n[[lean_lib]]\nname = \"Neg\"\n")
	mustWriteFile(t, filepath.Join(wtNeg, "Neg.lean"), "def x : Nat := 0\n")
	if _, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{WorktreeDir: wtNeg, Targets: []string{"Neg.lean"}}); err == nil {
		t.Fatalf("expected negative integer TOML leanOption to fail ResolveLayout")
	}
}

func TestLakefileLeanGlobsStructOptionsAndMaps(t *testing.T) {
	if testing.Short() {
		t.Skip("skipping live Lean subprocess test in -short mode")
	}
	tcID := installedTestToolchainID(t)
	ctx := context.Background()
	cacheRoot := t.TempDir()

	wt := t.TempDir()
	mustWriteFile(t, filepath.Join(wt, "lean-toolchain"), tcID+"\n")
	mustWriteFile(t, filepath.Join(wt, "lakefile.lean"), `import Lake
open Lake DSL

abbrev strictLinters : Array LeanOption := #[
  { name := `+"`linter.missingDocs"+`, value := true },
  ⟨`+"`linter.nonexistentFuture"+`, Lean.LeanOptionValue.ofBool true⟩
]

package p where
  leanOptions := strictLinters.map fun o => ⟨o.name.replacePrefix .anonymous `+"`weak"+`, o.value⟩

@[default_target]
lean_lib Foo where
  globs := #[.submodules `+"`Foo"+`]

@[default_target]
lean_lib Relaxed where
  globs := #[Glob.andSubmodules `+"`Relaxed"+`]
  leanOptions := strictLinters.map fun o => { o with value := .ofBool false }
`)
	mustWriteFile(t, filepath.Join(wt, "Foo", "Sub.lean"), "def a : Nat := 1\n")
	mustWriteFile(t, filepath.Join(wt, "Relaxed.lean"), "def b : Nat := 2\n")

	plan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
		WorktreeDir: wt,
		All:         true,
		ClientEnv:   toolchain.SanitizeClientEnv(os.Environ(), nil, nil),
	})
	if err != nil {
		t.Fatalf("PlanCheck lakefile.lean: %v", err)
	}
	byMod := make(map[string][]LeanOption)
	for _, lvl := range plan.Levels {
		for _, pm := range lvl {
			byMod[pm.Module] = pm.SemanticOpts
		}
	}
	fooOpts, okFoo := byMod["Foo.Sub"]
	relOpts, okRel := byMod["Relaxed"]
	if !okFoo || !okRel {
		t.Fatalf("expected Foo.Sub and Relaxed in plan, got %v", byMod)
	}
	fooMap := map[string]any{}
	for _, o := range fooOpts {
		fooMap[o.Name] = o.Value
	}
	if fooMap["weak.linter.missingDocs"] != true || fooMap["weak.linter.nonexistentFuture"] != true {
		t.Fatalf("expected replacePrefix weak options on Foo.Sub, got %v", fooMap)
	}
	if _, strictLeak := fooMap["linter.nonexistentFuture"]; strictLeak {
		t.Fatalf("must not leak unprefixed strict option from replacePrefix map: %v", fooMap)
	}
	relMap := map[string]any{}
	for _, o := range relOpts {
		relMap[o.Name] = o.Value
	}
	if relMap["linter.missingDocs"] != false || relMap["linter.nonexistentFuture"] != false {
		t.Fatalf("expected struct-update map to flip values to false on Relaxed, got %v", relMap)
	}
}

func TestDefaultTargetsExeOrphansAndSpecificLibGlobs(t *testing.T) {
	tcID := installedTestToolchainID(t)
	ctx := context.Background()
	cacheRoot := t.TempDir()

	wt := t.TempDir()
	mustWriteFile(t, filepath.Join(wt, "lean-toolchain"), tcID+"\n")
	mustWriteFile(t, filepath.Join(wt, "lakefile.toml"), `name = "proj"
defaultTargets = ["Foo", "FooTests", "app"]

[[lean_lib]]
name = "Foo"
roots = ["Foo"]
leanOptions = { linter.missingDocs = true }

[[lean_lib]]
name = "FooTests"
roots = []
globs = ["Foo.Tests.+"]
leanOptions = { linter.missingDocs = false }

[[lean_lib]]
name = "Archive"
roots = ["Archive"]

[[lean_exe]]
name = "app"
root = "Main"
`)
	mustWriteFile(t, filepath.Join(wt, "Foo.lean"), "import Foo.Used\n")
	mustWriteFile(t, filepath.Join(wt, "Foo", "Used.lean"), "def u : Nat := 1\n")
	mustWriteFile(t, filepath.Join(wt, "Foo", "Orphan.lean"), "def orphan : Nat := 2\n")
	mustWriteFile(t, filepath.Join(wt, "Foo", "Tests", "Basic.lean"), "import Foo\ndef t : Nat := u\n")
	mustWriteFile(t, filepath.Join(wt, "Archive.lean"), "def old : Nat := 3\n")
	mustWriteFile(t, filepath.Join(wt, "Main.lean"), "def main : IO Unit := pure ()\n")

	planDef, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{WorktreeDir: wt, DefaultTargetsOnly: true})
	if err != nil {
		t.Fatalf("PlanCheck DefaultTargetsOnly: %v", err)
	}
	seenDef := map[string]PlannedModule{}
	for _, lvl := range planDef.Levels {
		for _, pm := range lvl {
			seenDef[pm.Module] = pm
		}
	}
	for _, must := range []string{"Foo", "Foo.Used", "Foo.Tests.Basic", "Main"} {
		if _, ok := seenDef[must]; !ok {
			t.Fatalf("expected %s in DefaultTargetsOnly plan, got %v", must, seenDef)
		}
	}
	for _, mustSkip := range []string{"Foo.Orphan", "Archive"} {
		if _, bad := seenDef[mustSkip]; bad {
			t.Fatalf("must not include %s in DefaultTargetsOnly plan", mustSkip)
		}
	}
	testMod := seenDef["Foo.Tests.Basic"]
	foundMissingDocsFalse := false
	for _, o := range testMod.SemanticOpts {
		if o.Name == "linter.missingDocs" {
			if o.Value != false {
				t.Fatalf("Foo.Tests.Basic matched Foo instead of more-specific FooTests glob: %v", testMod.SemanticOpts)
			}
			foundMissingDocsFalse = true
		}
	}
	if !foundMissingDocsFalse {
		t.Fatalf("Foo.Tests.Basic missing linter.missingDocs=false from FooTests: %v", testMod.SemanticOpts)
	}

	planAll, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{WorktreeDir: wt, All: true})
	if err != nil {
		t.Fatalf("PlanCheck All: %v", err)
	}
	seenAll := map[string]bool{}
	for _, lvl := range planAll.Levels {
		for _, pm := range lvl {
			seenAll[pm.Module] = true
		}
	}
	for _, mustAll := range []string{"Foo", "Foo.Used", "Foo.Orphan", "Foo.Tests.Basic", "Archive", "Main"} {
		if !seenAll[mustAll] {
			t.Fatalf("expected %s in All plan covering every workspace module, got %v", mustAll, seenAll)
		}
	}

	wtBadDef := t.TempDir()
	mustWriteFile(t, filepath.Join(wtBadDef, "lean-toolchain"), tcID+"\n")
	mustWriteFile(t, filepath.Join(wtBadDef, "lakefile.toml"), "name = \"baddef\"\ndefaultTargets = [\"DoesNotExist\"]\n[[lean_lib]]\nname = \"RealLib\"\n")
	mustWriteFile(t, filepath.Join(wtBadDef, "RealLib.lean"), "def ok : Nat := 1\n")
	if _, badErr := PlanCheck(ctx, cacheRoot, CheckPlanInput{WorktreeDir: wtBadDef, DefaultTargetsOnly: true}); badErr == nil {
		t.Fatal("expected unmatched defaultTargets to fail loudly rather than checking zero modules")
	}

	if testing.Short() {
		t.Skip("skipping live Lean lakefile.lean evaluation in -short mode")
	}
	wtDynOpts := t.TempDir()
	mustWriteFile(t, filepath.Join(wtDynOpts, "lean-toolchain"), tcID+"\n")
	mustWriteFile(t, filepath.Join(wtDynOpts, "lakefile.lean"), "import Lake\nopen Lake DSL\npackage p where\n  leanOptions := customHelperOpts\n@[default_target]\nlean_lib LibA\n")
	mustWriteFile(t, filepath.Join(wtDynOpts, "LibA.lean"), "def a : Nat := 1\n")
	if _, optErr := discoverProject(ctx, cacheRoot, wtDynOpts, ""); optErr == nil {
		t.Fatal("expected unparseable lakefile.lean leanOptions expression to fail loudly")
	}

	wtDynArgs := t.TempDir()
	mustWriteFile(t, filepath.Join(wtDynArgs, "lean-toolchain"), tcID+"\n")
	mustWriteFile(t, filepath.Join(wtDynArgs, "lakefile.lean"), "import Lake\nopen Lake DSL\npackage p where\n  moreLeanArgs := dynamicArgsList\n@[default_target]\nlean_lib LibA\n")
	mustWriteFile(t, filepath.Join(wtDynArgs, "LibA.lean"), "def a : Nat := 1\n")
	if _, argErr := discoverProject(ctx, cacheRoot, wtDynArgs, ""); argErr == nil {
		t.Fatal("expected unparseable lakefile.lean moreLeanArgs expression to fail loudly")
	}
}

func TestMalformedHeaderRootHashDonorTraceAndExternalSrcDirReloc(t *testing.T) {
	pDir := t.TempDir()
	mustWriteFile(t, filepath.Join(pDir, "Pkg.lean"), "import Pkg.A\nimport Pkg.B\nimport\n")
	sub := filepath.Join(pDir, "Pkg", "Sub.lean")
	mustWriteFile(t, sub, "def s : Nat := 0\n")

	st1, h1 := classifyHeaderRootCached(sub, "Pkg.Sub", nil)
	mustWriteFile(t, filepath.Join(pDir, "Pkg.lean"), "import Pkg.A\nimport\n")
	st2, h2 := classifyHeaderRootCached(sub, "Pkg.Sub", nil)
	if st1 != HeaderRootMalformed || st2 != HeaderRootMalformed || h1 == "" || h2 == "" || h1 == h2 {
		t.Fatalf("malformed roots must produce distinct hashes: st1=%v h1=%q st2=%v h2=%q", st1, h1, st2, h2)
	}
	var z Hash256
	pm1 := PlannedModule{Module: "Pkg.Sub", Header: ParsedHeader{IsModule: true}, HeaderRootStatus: st1, HeaderRootHash: h1}
	pm2 := PlannedModule{Module: "Pkg.Sub", Header: ParsedHeader{IsModule: true}, HeaderRootStatus: st2, HeaderRootHash: h2}
	k1 := ComputeModuleCASKeyForModule(z, "p", pm1, nil)
	k2 := ComputeModuleCASKeyForModule(z, "p", pm2, nil)
	if k1 == k2 {
		t.Fatalf("CAS key must change when malformed root header edits: %s", k1)
	}

	wsParent := t.TempDir()
	wsAApp := filepath.Join(wsParent, "wsA", "app")
	wsAShared := filepath.Join(wsParent, "wsA", "shared")
	wsBApp := filepath.Join(wsParent, "wsB", "app")
	wsBShared := filepath.Join(wsParent, "wsB", "shared")
	modA := filepath.Join(wsAShared, "Sh", "Sub.lean")
	sibA := filepath.Join(wsAShared, "Sh.lean")
	modB := filepath.Join(wsBShared, "Sh", "Sub.lean")
	wantSibB := filepath.Join(wsBShared, "Sh.lean")

	dehyd := DehydrateCachedDiagFile(sibA, modA, wsAApp, wsAShared)
	if strings.Contains(dehyd, "wsA") || filepath.IsAbs(dehyd) {
		t.Fatalf("external srcDir dehydration leaked host/wsA path: %q", dehyd)
	}
	gotB := RehydrateCachedDiagAbsFile(dehyd, modB, wsBApp, wsBShared)
	if gotB != wantSibB {
		t.Fatalf("rehydrated external srcDir path = %q, want %q", gotB, wantSibB)
	}

	donorRoot := t.TempDir()
	wtRoot := t.TempDir()
	donorBase := filepath.Join(donorRoot, ".lake", "build", "lib", "lean", "Foo", "Dep.olean")
	mustWriteFile(t, donorBase, "clean-olean-bytes")
	mustWriteFile(t, filepath.Join(donorRoot, "Foo", "Dep.lean"), "def x (u : Nat) : Nat := sorry\n")
	traceJSON := `{"log":[{"message":".> lean ...","level":"trace"},{"message":"Foo/Dep.lean:1:7: Variable name ` + "`u`" + ` is not explicitly referenced.","level":"warning"},{"message":"Foo/Dep.lean:1:25: declaration uses ` + "`sorry`" + `","level":"warning"}]}`
	mustWriteFile(t, strings.TrimSuffix(donorBase, ".olean")+".trace", traceJSON)
	info := parseDonorLakeTraceInfo(donorTraceSpec{donorBase: donorBase, projectRoot: wtRoot, donorRoot: donorRoot, modAbsFile: filepath.Join(wtRoot, "Foo", "Dep.lean"), wantIsModule: false, srcDirs: []string{wtRoot}})
	if !info.TraceOK || info.WarnCount != 2 || info.SorryCount != 1 || len(info.Diags) != 2 {
		t.Fatalf("parseDonorLakeTraceInfo unexpected: ok=%v warns=%d sorries=%d diags=%+v", info.TraceOK, info.WarnCount, info.SorryCount, info.Diags)
	}
	if oleanPartsMentionSorryAx([]string{donorBase}) {
		t.Fatalf("clean olean bytes should not mention sorryAx")
	}
	mustWriteFile(t, donorBase+".private", "header...sorryAx...tail")
	if !oleanPartsMentionSorryAx([]string{donorBase, donorBase + ".private"}) {
		t.Fatalf("expected sorryAx bytes in .private to be flagged")
	}
}

func TestDirtyLakefileTriggersPlanCheck(t *testing.T) {
	repo := t.TempDir()
	mustWriteFile(t, filepath.Join(repo, "lean-toolchain"), installedTestToolchainID(t)+"\n")
	mustWriteFile(t, filepath.Join(repo, "lakefile.lean"), "import Lake\nopen Lake DSL\npackage \"lf\"\nlean_lib \"Lf\"\n")
	mustWriteFile(t, filepath.Join(repo, "Lf.lean"), "def x : Nat := 1\n")
	runGit(t, repo, "init")
	runGit(t, repo, "add", "-A")
	runGit(t, repo, "commit", "-m", "init")

	mustWriteFile(t, filepath.Join(repo, "lakefile.lean"), "import Lake\nopen Lake DSL\npackage \"lf\"\n@[default_target] lean_lib \"Lf\"\n")
	plan, err := PlanCheck(context.Background(), t.TempDir(), CheckPlanInput{
		WorktreeDir:                  repo,
		IncludeConfigAndAssetChanges: true,
	})
	if err != nil {
		t.Fatalf("PlanCheck after lakefile.lean edit: %v", err)
	}
	if len(plan.Levels) != 1 || len(plan.Levels[0]) != 1 || plan.Levels[0][0].Module != "Lf" || !plan.Levels[0][0].IsTarget {
		t.Fatalf("expected dirty lakefile.lean to promote Lf target, got %+v", plan.Levels)
	}
}

func TestStubbedAuxMetaValidationAndConflictDetection(t *testing.T) {
	auxA1 := json.RawMessage(`{"n":["dup","_proof_1_1"],"l":[],"t":"aaaa","th":true,"ex":true}`)
	auxB2 := json.RawMessage(`{"n":["dup","_proof_1_1"],"l":[],"t":"bbbb","th":true,"ex":true}`)
	auxB1Same := json.RawMessage(`{"n":["dup","_proof_1_1"],"l":[],"t":"aaaa","th":true,"ex":true}`)
	auxPrivA := json.RawMessage(`{"n":["dup","_proof_1_1"],"l":[],"t":"aaaa","th":true,"ex":false}`)
	auxPrivB := json.RawMessage(`{"n":["dup","_proof_1_1"],"l":[],"t":"bbbb","th":true,"ex":false}`)

	pmNonMod := &PlannedModule{
		Module:         "Demo.C",
		TransitiveDeps: []string{"Demo.A", "Demo.B"},
		Header:         ParsedHeader{IsModule: false},
	}
	if !hasStubbedAuxConflict(pmNonMod, map[string]ResolvedModuleArtifact{
		"Demo.A": {Module: "Demo.A", StubbedAuxDecls: []json.RawMessage{auxA1}},
		"Demo.B": {Module: "Demo.B", StubbedAuxDecls: []json.RawMessage{auxB2}},
	}) {
		t.Fatal("expected conflicting stubbed aux proof types to be flagged")
	}
	if hasStubbedAuxConflict(pmNonMod, map[string]ResolvedModuleArtifact{
		"Demo.A": {Module: "Demo.A", StubbedAuxDecls: []json.RawMessage{auxA1}},
		"Demo.B": {Module: "Demo.B", StubbedAuxDecls: []json.RawMessage{auxB1Same}},
	}) {
		t.Fatal("identical stubbed theorem aux signatures should be subsumed without conflict")
	}

	pmModPub := &PlannedModule{
		Module:         "Demo.C",
		TransitiveDeps: []string{"Demo.A", "Demo.B"},
		Header:         ParsedHeader{IsModule: true},
	}
	if hasStubbedAuxConflict(pmModPub, map[string]ResolvedModuleArtifact{
		"Demo.A": {Module: "Demo.A", StubbedAuxDecls: []json.RawMessage{auxPrivA}},
		"Demo.B": {Module: "Demo.B", StubbedAuxDecls: []json.RawMessage{auxPrivB}},
	}) {
		t.Fatal("private stubbed aux decls should not conflict under plain module import")
	}
	pmModAll := &PlannedModule{
		Module:            "Demo.C",
		TransitiveDeps:    []string{"Demo.A", "Demo.B"},
		Header:            ParsedHeader{IsModule: true},
		PrivateExportDeps: map[string]bool{"Demo.A": true, "Demo.B": true},
	}
	if !hasStubbedAuxConflict(pmModAll, map[string]ResolvedModuleArtifact{
		"Demo.A": {Module: "Demo.A", StubbedAuxDecls: []json.RawMessage{auxPrivA}},
		"Demo.B": {Module: "Demo.B", StubbedAuxDecls: []json.RawMessage{auxPrivB}},
	}) {
		t.Fatal("private stubbed aux decls must conflict under import all")
	}

	pmLegacy := &PlannedModule{
		Module:     "Demo.A",
		SourceHash: fsutil.Hash256{1},
		OptsHash:   fsutil.Hash256{2},
	}
	legacyMeta := &FastModuleMeta{
		SchemaVersion:      FastMetaSchemaVersion,
		Module:             "Demo.A",
		SourceHash:         pmLegacy.SourceHash.Hex(),
		SemanticOptsHash:   pmLegacy.OptsHash.Hex(),
		OleanExportHash:    "exp",
		AxiomDigest:        "ax",
		HasStubbedTheorems: true,
		StubbedAuxTracked:  false,
	}
	if metaMatchesModule(legacyMeta, pmLegacy, nil) {
		t.Fatal("expected legacy stubbed .fastmeta without StubbedAuxTracked to be rejected")
	}
	legacyMeta.StubbedAuxTracked = true
	if !metaMatchesModule(legacyMeta, pmLegacy, nil) {
		t.Fatal("expected stubbed .fastmeta with StubbedAuxTracked=true to be accepted")
	}
}
