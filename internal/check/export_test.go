package check

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
	"github.com/orbitingflea/lean-fast/internal/workspace"
)

func TestExportOleanDirValidation(t *testing.T) {
	tmp := t.TempDir()
	proj := filepath.Join(tmp, "proj")
	cache := filepath.Join(tmp, "cache")
	shared := filepath.Join(tmp, "shared")
	for _, d := range []string{proj, cache, shared, filepath.Join(proj, ".lake"), filepath.Join(proj, ".git")} {
		if err := os.MkdirAll(d, 0o755); err != nil {
			t.Fatal(err)
		}
	}
	if err := os.WriteFile(filepath.Join(proj, "Main.lean"), []byte("def x := 1\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	regFile := filepath.Join(tmp, "not-a-dir")
	if err := os.WriteFile(regFile, []byte("x"), 0o644); err != nil {
		t.Fatal(err)
	}
	realOut := filepath.Join(tmp, "real-out")
	if err := os.MkdirAll(realOut, 0o755); err != nil {
		t.Fatal(err)
	}
	symOut := filepath.Join(tmp, "sym-out")
	if err := os.Symlink(realOut, symOut); err != nil {
		t.Fatal(err)
	}
	coldCache := filepath.Join(tmp, "cold-cache")
	danglingToColdCache := filepath.Join(tmp, "sym-cold-cache")
	if err := os.Symlink(coldCache, danglingToColdCache); err != nil {
		t.Fatal(err)
	}
	danglingBroken := filepath.Join(tmp, "sym-broken")
	if err := os.Symlink(filepath.Join(tmp, "does-not-exist"), danglingBroken); err != nil {
		t.Fatal(err)
	}
	symToFile := filepath.Join(tmp, "sym-file")
	if err := os.Symlink(regFile, symToFile); err != nil {
		t.Fatal(err)
	}

	cfg := abstract.Config{
		ProjectDir: abstract.DirPath(proj),
		CacheDir:   abstract.DirPath(cache),
	}
	coldCfg := abstract.Config{
		ProjectDir: abstract.DirPath(proj),
		CacheDir:   abstract.DirPath(coldCache),
	}

	badReqs := []struct {
		name string
		req  abstract.CheckRequest
	}{
		{
			name: "nul_byte",
			req:  abstract.CheckRequest{CheckAll: true, ExportOleanDir: abstract.DirPath(filepath.Join(tmp, "bad\x00dir"))},
		},
		{
			name: "whitespace_only",
			req:  abstract.CheckRequest{CheckAll: true, ExportOleanDir: "   "},
		},
		{
			name: "with_stdin_file",
			req: abstract.CheckRequest{
				StdinFile:      "Main.lean",
				StdinContent:   []byte("def x := 1\n"),
				ExportOleanDir: abstract.DirPath(filepath.Join(tmp, "out-stdin")),
			},
		},
		{
			name: "regular_file",
			req:  abstract.CheckRequest{CheckAll: true, ExportOleanDir: abstract.DirPath(regFile)},
		},
		{
			name: "under_regular_file",
			req:  abstract.CheckRequest{CheckAll: true, ExportOleanDir: abstract.DirPath(filepath.Join(regFile, "sub"))},
		},
		{
			name: "symlink_leaf",
			req:  abstract.CheckRequest{CheckAll: true, ExportOleanDir: abstract.DirPath(symOut)},
		},
		{
			name: "equals_project_dir",
			req:  abstract.CheckRequest{CheckAll: true, ExportOleanDir: abstract.DirPath(proj)},
		},
		{
			name: "parent_of_project_dir",
			req:  abstract.CheckRequest{CheckAll: true, ExportOleanDir: abstract.DirPath(tmp)},
		},
		{
			name: "inside_dot_lake",
			req:  abstract.CheckRequest{CheckAll: true, ExportOleanDir: abstract.DirPath(filepath.Join(proj, ".lake", "build", "lib", "lean"))},
		},
		{
			name: "inside_dot_git",
			req:  abstract.CheckRequest{CheckAll: true, ExportOleanDir: abstract.DirPath(filepath.Join(proj, ".git", "out"))},
		},
		{
			name: "inside_cache_dir",
			req:  abstract.CheckRequest{CheckAll: true, ExportOleanDir: abstract.DirPath(filepath.Join(cache, "exported"))},
		},
		{
			name: "inside_shared_deps",
			req: abstract.CheckRequest{
				CheckAll:       true,
				SharedDepsDir:  abstract.DirPath(shared),
				ExportOleanDir: abstract.DirPath(filepath.Join(shared, "out")),
			},
		},
		{
			name: "dangling_symlink_ancestor_broken",
			req:  abstract.CheckRequest{CheckAll: true, ExportOleanDir: abstract.DirPath(filepath.Join(danglingBroken, "sub", "out"))},
		},
		{
			name: "symlink_ancestor_to_regular_file",
			req:  abstract.CheckRequest{CheckAll: true, ExportOleanDir: abstract.DirPath(filepath.Join(symToFile, "out"))},
		},
	}

	for _, tc := range badReqs {
		t.Run(tc.name, func(t *testing.T) {
			_, fail := validateInputs(cfg, tc.req)
			if fail == nil || fail.Kind != abstract.ErrInvalidInput {
				t.Fatalf("validateInputs(%s) failure = %+v, want ErrInvalidInput", tc.name, fail)
			}
		})
	}

	// Dangling symlink pointing at not-yet-created cold CacheDir must fail fast
	// before AcquireSession/store.Open creates CacheDir.
	if _, fail := validateInputs(coldCfg, abstract.CheckRequest{
		CheckAll:       true,
		ExportOleanDir: abstract.DirPath(filepath.Join(danglingToColdCache, "sub")),
	}); fail == nil || fail.Kind != abstract.ErrInvalidInput {
		t.Fatalf("expected ErrInvalidInput for dangling symlink to cold cache, got %+v", fail)
	}

	// Valid symlink ancestor pointing to an existing safe directory (like /tmp -> /private/tmp)
	// resolves cleanly and canonicalizes.
	if vin, fail := validateInputs(cfg, abstract.CheckRequest{
		CheckAll:       true,
		ExportOleanDir: abstract.DirPath(filepath.Join(symOut, "nested", "export")),
	}); fail != nil {
		t.Fatalf("expected valid symlink ancestor to pass, got %+v", fail)
	} else {
		canonRealOut, _ := filepath.EvalSymlinks(realOut)
		want := filepath.Join(canonRealOut, "nested", "export")
		if vin.exportOleanDir != want {
			t.Fatalf("canonicalized exportOleanDir = %q, want %q", vin.exportOleanDir, want)
		}
	}

	// Dedicated subdirectory inside ProjectDir (outside .lake/.git) and outside ProjectDir are both valid.
	for _, okDir := range []string{
		filepath.Join(tmp, "fresh-export"),
		filepath.Join(proj, ".lean-fast-export"),
	} {
		vin, fail := validateInputs(cfg, abstract.CheckRequest{
			CheckAll:       true,
			ExportOleanDir: abstract.DirPath(okDir),
		})
		if fail != nil {
			t.Fatalf("validateInputs(%s) unexpected failure: %+v", okDir, fail)
		}
		if vin.exportOleanDir == "" {
			t.Fatalf("validateInputs(%s) returned empty exportOleanDir", okDir)
		}
	}

	// Layout-level overlap checks.
	canonProj, _ := filepath.EvalSymlinks(proj)
	donorDir := filepath.Join(tmp, "donor")
	sysroot := filepath.Join(tmp, "sysroot")
	pkgSearch := filepath.Join(tmp, "extpkg", "lib", "lean")
	srcSub := filepath.Join(canonProj, "src")
	layout := &workspace.ProjectLayout{
		ProjectRoot:        canonProj,
		DonorRoot:          donorDir,
		DonorLocalBuildDir: workspace.ReadOnlySearchDir(filepath.Join(donorDir, ".lake", "build", "lib", "lean")),
		Toolchain:          toolchain.Toolchain{Sysroot: toolchain.SysrootDir(sysroot)},
		PackageSearchDirs:  []workspace.ReadOnlySearchDir{workspace.ReadOnlySearchDir(pkgSearch)},
		SrcDirs:            []string{canonProj, srcSub},
	}
	for name, badDir := range map[string]string{
		"donor_root":     filepath.Join(donorDir, "out"),
		"sysroot":        filepath.Join(sysroot, "lib"),
		"pkg_search_dir": filepath.Join(pkgSearch, "sub"),
		"nonroot_srcdir": filepath.Join(srcSub, "out"),
	} {
		if f := validateExportOleanDirWithLayout(mustValidateExportOleanDir(t, badDir, canonProj), canonProj, layout); f == nil || f.Kind != abstract.ErrInvalidInput {
			t.Fatalf("validateExportOleanDirWithLayout(%s=%q) = %+v, want ErrInvalidInput", name, badDir, f)
		}
	}
	// Root SrcDir == canonProj still permits dedicated subdir under canonProj.
	if f := validateExportOleanDirWithLayout(filepath.Join(canonProj, ".lean-fast-export"), canonProj, layout); f != nil {
		t.Fatalf("expected dedicated project subdir to pass layout check, got %+v", f)
	}

	// Subdirectory ProjectDir (<root>/src or <root>/Sub) must validate against layout.ProjectRoot
	// rather than canonProj, protecting <root>/.lake, <root>/.git, and non-root SrcDirs while
	// permitting dedicated export dirs under <root>.
	subLayout := &workspace.ProjectLayout{
		ProjectRoot: canonProj,
		DonorRoot:   canonProj,
		SrcDirs:     []string{canonProj, srcSub},
	}
	subNoDonorLayout := &workspace.ProjectLayout{
		ProjectRoot: canonProj,
		SrcDirs:     []string{canonProj, srcSub},
	}
	otherSub := filepath.Join(canonProj, "Sub")
	for name, badDir := range map[string]string{
		"subdir_root_dot_lake": filepath.Join(canonProj, ".lake", "build", "lib", "lean"),
		"subdir_root_dot_git":  filepath.Join(canonProj, ".git", "out"),
		"subdir_root_itself":   canonProj,
		"subdir_nonroot_src":   filepath.Join(srcSub, "out"),
	} {
		if f := validateExportOleanDirWithLayout(badDir, srcSub, subNoDonorLayout); f == nil || f.Kind != abstract.ErrInvalidInput {
			t.Fatalf("validateExportOleanDirWithLayout(%s=%q from srcSub) = %+v, want ErrInvalidInput", name, badDir, f)
		}
	}
	if f := validateExportOleanDirWithLayout(filepath.Join(canonProj, ".lean-fast-export"), otherSub, subLayout); f != nil {
		t.Fatalf("expected <root>/.lean-fast-export from subdir ProjectDir to pass, got %+v", f)
	}

	// Linked git worktree whose primary checkout has no .lake directory yet (layout.DonorRoot == "")
	// must still reject overlaps with the primary checkout and its .git directory.
	primaryRepo := filepath.Join(tmp, "primary-no-lake")
	wtRepo := filepath.Join(tmp, "linked-wt")
	wtGitDir := filepath.Join(primaryRepo, ".git", "worktrees", "linked-wt")
	for _, d := range []string{wtGitDir, wtRepo} {
		if err := os.MkdirAll(d, 0o755); err != nil {
			t.Fatal(err)
		}
	}
	if err := os.WriteFile(filepath.Join(wtGitDir, "commondir"), []byte("../..\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(wtRepo, ".git"), []byte("gitdir: "+wtGitDir+"\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	canonWT, _ := filepath.EvalSymlinks(wtRepo)
	canonPrimary, _ := filepath.EvalSymlinks(primaryRepo)
	wtLayout := &workspace.ProjectLayout{
		ProjectRoot: canonWT,
		SrcDirs:     []string{canonWT},
	}
	for name, badDir := range map[string]string{
		"unbuilt_primary_out":     filepath.Join(canonPrimary, "out"),
		"unbuilt_primary_dot_git": filepath.Join(canonPrimary, ".git", "out"),
	} {
		if f := validateExportOleanDirWithLayout(badDir, canonWT, wtLayout); f == nil || f.Kind != abstract.ErrInvalidInput {
			t.Fatalf("validateExportOleanDirWithLayout(%s=%q) = %+v, want ErrInvalidInput", name, badDir, f)
		}
	}

	// Symlinked .lake / .lake/build / .git under ProjectDir, SharedDepsDir, DonorRoot, and
	// primary checkout must block both lexical paths (.lake/build/ir, .git/out) and their
	// external symlink targets.
	symProj := filepath.Join(tmp, "sym-proj")
	extLake := filepath.Join(tmp, "ext-lake")
	extGit := filepath.Join(tmp, "ext-git")
	extSharedLake := filepath.Join(tmp, "ext-shared-lake")
	extDonorLake := filepath.Join(tmp, "ext-donor-lake")
	extBuild := filepath.Join(tmp, "ext-build")
	symShared := filepath.Join(tmp, "sym-shared")
	symDonor := filepath.Join(tmp, "sym-donor")
	buildSymProj := filepath.Join(tmp, "build-sym-proj")
	for _, d := range []string{
		symProj,
		filepath.Join(extLake, "build", "ir"),
		extGit,
		extSharedLake,
		extDonorLake,
		extBuild,
		symShared,
		symDonor,
		filepath.Join(buildSymProj, ".lake"),
	} {
		if err := os.MkdirAll(d, 0o755); err != nil {
			t.Fatal(err)
		}
	}
	if err := os.Symlink(extLake, filepath.Join(symProj, ".lake")); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(extGit, filepath.Join(symProj, ".git")); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(extSharedLake, filepath.Join(symShared, ".lake")); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(extDonorLake, filepath.Join(symDonor, ".lake")); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(extBuild, filepath.Join(buildSymProj, ".lake", "build")); err != nil {
		t.Fatal(err)
	}
	symCfg := abstract.Config{
		ProjectDir: abstract.DirPath(symProj),
		CacheDir:   abstract.DirPath(cache),
	}
	for name, req := range map[string]abstract.CheckRequest{
		"symlinked_dot_lake_unbuilt_lib": {
			CheckAll:       true,
			ExportOleanDir: abstract.DirPath(filepath.Join(symProj, ".lake", "build", "lib", "lean")),
		},
		"symlinked_dot_lake_build_ir": {
			CheckAll:       true,
			ExportOleanDir: abstract.DirPath(filepath.Join(symProj, ".lake", "build", "ir")),
		},
		"symlinked_dot_lake_external_target": {
			CheckAll:       true,
			ExportOleanDir: abstract.DirPath(filepath.Join(extLake, "out")),
		},
		"symlinked_dot_git_lexical": {
			CheckAll:       true,
			ExportOleanDir: abstract.DirPath(filepath.Join(symProj, ".git", "out")),
		},
		"symlinked_dot_git_external_target": {
			CheckAll:       true,
			ExportOleanDir: abstract.DirPath(filepath.Join(extGit, "out")),
		},
		"symlinked_shared_deps_dot_lake": {
			CheckAll:       true,
			SharedDepsDir:  abstract.DirPath(symShared),
			ExportOleanDir: abstract.DirPath(filepath.Join(extSharedLake, "out")),
		},
	} {
		if _, fail := validateInputs(symCfg, req); fail == nil || fail.Kind != abstract.ErrInvalidInput {
			t.Fatalf("validateInputs(%s) = %+v, want ErrInvalidInput", name, fail)
		}
	}
	if _, fail := validateInputs(abstract.Config{
		ProjectDir: abstract.DirPath(buildSymProj),
		CacheDir:   abstract.DirPath(cache),
	}, abstract.CheckRequest{
		CheckAll:       true,
		ExportOleanDir: abstract.DirPath(filepath.Join(extBuild, "lib", "lean")),
	}); fail == nil || fail.Kind != abstract.ErrInvalidInput {
		t.Fatalf("expected symlinked .lake/build external target to fail with ErrInvalidInput, got %+v", fail)
	}
	canonSymProj, _ := filepath.EvalSymlinks(symProj)
	canonSymDonor, _ := filepath.EvalSymlinks(symDonor)
	canonExtDonorLake, _ := filepath.EvalSymlinks(extDonorLake)
	if f := validateExportOleanDirWithLayout(filepath.Join(canonExtDonorLake, "out"), canonSymProj, &workspace.ProjectLayout{
		ProjectRoot: canonSymProj,
		DonorRoot:   canonSymDonor,
	}); f == nil || f.Kind != abstract.ErrInvalidInput {
		t.Fatalf("expected symlinked donor .lake target to fail with ErrInvalidInput, got %+v", f)
	}

	// Enclosing ancestor .git directory (Lean package in subdirectory of a git repo),
	// git submodules / --separate-git-dir pointer files, and bare-repo worktree commondir.
	monoRepo := filepath.Join(tmp, "monorepo")
	monoPkg := filepath.Join(monoRepo, "packages", "my-lean-pkg")
	for _, d := range []string{filepath.Join(monoRepo, ".git"), monoPkg} {
		if err := os.MkdirAll(d, 0o755); err != nil {
			t.Fatal(err)
		}
	}
	monoCfg := abstract.Config{
		ProjectDir: abstract.DirPath(monoPkg),
		CacheDir:   abstract.DirPath(cache),
	}
	for name, badDir := range map[string]string{
		"enclosing_git_root": filepath.Join(monoRepo, ".git"),
		"enclosing_git_out":  filepath.Join(monoRepo, ".git", "out"),
	} {
		if _, fail := validateInputs(monoCfg, abstract.CheckRequest{
			CheckAll:       true,
			ExportOleanDir: abstract.DirPath(badDir),
		}); fail == nil || fail.Kind != abstract.ErrInvalidInput {
			t.Fatalf("validateInputs(%s=%q) = %+v, want ErrInvalidInput", name, badDir, fail)
		}
	}
	if _, fail := validateInputs(monoCfg, abstract.CheckRequest{
		CheckAll:       true,
		ExportOleanDir: abstract.DirPath(filepath.Join(monoRepo, ".lean-fast-export")),
	}); fail != nil {
		t.Fatalf("expected non-.git dir in enclosing monorepo to pass, got %+v", fail)
	}

	// Separate gitdir (git init --separate-git-dir / submodule) and bare-repo worktree commondir.
	bareGit := filepath.Join(tmp, "bare-repo.git")
	bareWTGitDir := filepath.Join(bareGit, "worktrees", "wt1")
	bareWT := filepath.Join(tmp, "bare-wt1")
	sepGitDir := filepath.Join(tmp, "separate-git-meta")
	sepRepo := filepath.Join(tmp, "separate-git-repo")
	for _, d := range []string{bareWTGitDir, bareWT, sepGitDir, sepRepo} {
		if err := os.MkdirAll(d, 0o755); err != nil {
			t.Fatal(err)
		}
	}
	if err := os.WriteFile(filepath.Join(bareWTGitDir, "commondir"), []byte("../..\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(bareWT, ".git"), []byte("gitdir: "+bareWTGitDir+"\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(sepRepo, ".git"), []byte("gitdir: "+sepGitDir+"\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	for name, tc := range map[string]struct {
		proj string
		bad  string
	}{
		"separate_git_dir": {
			proj: sepRepo,
			bad:  filepath.Join(sepGitDir, "out"),
		},
		"bare_worktree_gitdir": {
			proj: bareWT,
			bad:  filepath.Join(bareWTGitDir, "out"),
		},
		"bare_worktree_commondir": {
			proj: bareWT,
			bad:  filepath.Join(bareGit, "objects", "out"),
		},
	} {
		if _, fail := validateInputs(abstract.Config{
			ProjectDir: abstract.DirPath(tc.proj),
			CacheDir:   abstract.DirPath(cache),
		}, abstract.CheckRequest{
			CheckAll:       true,
			ExportOleanDir: abstract.DirPath(tc.bad),
		}); fail == nil || fail.Kind != abstract.ErrInvalidInput {
			t.Fatalf("validateInputs(%s=%q) = %+v, want ErrInvalidInput", name, tc.bad, fail)
		}
	}
}

// mustValidateExportOleanDir canonicalizes raw the way Check does before it
// calls validateExportOleanDirWithLayout.
func mustValidateExportOleanDir(t *testing.T, raw, canonProj string) string {
	t.Helper()
	canon, f := validateExportOleanDir(raw, canonProj, "", "")
	if f != nil {
		t.Fatalf("validateExportOleanDir(%q) = %+v, want success", raw, f)
	}
	return canon
}

// A symlinked ancestor (like macOS /var -> /private/var) on both exportDir and
// DonorRoot must not hide their overlap.
func TestExportOleanDirLayoutSymlinkAlias(t *testing.T) {
	tmp := t.TempDir()
	realDir := filepath.Join(tmp, "real")
	alias := filepath.Join(tmp, "alias")
	if err := os.MkdirAll(filepath.Join(realDir, "proj"), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(realDir, alias); err != nil {
		t.Fatal(err)
	}
	canonProj, err := filepath.EvalSymlinks(filepath.Join(alias, "proj"))
	if err != nil {
		t.Fatal(err)
	}
	donorDir := filepath.Join(alias, "donor")
	layout := &workspace.ProjectLayout{ProjectRoot: canonProj, DonorRoot: donorDir, SrcDirs: []string{canonProj}}
	badDir := filepath.Join(donorDir, "out")
	if f := validateExportOleanDirWithLayout(mustValidateExportOleanDir(t, badDir, canonProj), canonProj, layout); f == nil || f.Kind != abstract.ErrInvalidInput {
		t.Fatalf("validateExportOleanDirWithLayout(%q) = %+v, want ErrInvalidInput", badDir, f)
	}
}

func TestExportResolvedArtifactsUnit(t *testing.T) {
	ctx := context.Background()
	tmp := t.TempDir()
	srcLib := filepath.Join(tmp, "src-lib")
	if err := os.MkdirAll(filepath.Join(srcLib, "Pkg"), 0o755); err != nil {
		t.Fatal(err)
	}
	writePart := func(rel, body string) string {
		p := filepath.Join(srcLib, filepath.FromSlash(rel))
		if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(p, []byte(body), 0o644); err != nil {
			t.Fatal(err)
		}
		return p
	}

	modOlean := writePart("Pkg/Mod.olean", "olean-v1")
	modServer := writePart("Pkg/Mod.olean.server", "server-v1")
	modPriv := writePart("Pkg/Mod.olean.private", "priv-v1")
	modIR := writePart("Pkg/Mod.ir", "ir-v1")
	modIRSig := writePart("Pkg/Mod.ir.sig", "irsig-v1")

	// 1. Refuse stubbed artifacts before touching exportDir.
	stubOut := filepath.Join(tmp, "stub-out")
	for _, art := range []workspace.ResolvedModuleArtifact{
		{Module: "Pkg.Mod", BaseOleanPath: modOlean, OleanParts: []string{modOlean}, Unstubbed: false, HasStubbedTheorems: false},
		{Module: "Pkg.Mod", BaseOleanPath: modOlean, OleanParts: []string{modOlean}, Unstubbed: true, HasStubbedTheorems: true},
	} {
		f := exportResolvedArtifacts(ctx, stubOut, map[string]workspace.ResolvedModuleArtifact{"Pkg.Mod": art}, true)
		if f == nil || f.Kind != abstract.ErrOther {
			t.Fatalf("expected ErrOther for stubbed artifact, got %+v", f)
		}
		if _, err := os.Stat(stubOut); !os.IsNotExist(err) {
			t.Fatalf("exportDir %q must not be created when pre-validation fails", stubOut)
		}
	}

	// 2. Full export copies all .olean* and .ir* parts and prunes stale artifacts on CheckAll,
	// while keeping unrelated user files and concurrent temp files untouched.
	outDir := filepath.Join(tmp, "export")
	if err := os.MkdirAll(filepath.Join(outDir, "StalePkg"), 0o755); err != nil {
		t.Fatal(err)
	}
	staleFile := filepath.Join(outDir, "StalePkg", "Old.olean")
	if err := os.WriteFile(staleFile, []byte("stale"), 0o644); err != nil {
		t.Fatal(err)
	}
	keepUserFile := filepath.Join(outDir, "notes.txt")
	if err := os.WriteFile(keepUserFile, []byte("keep-me"), 0o644); err != nil {
		t.Fatal(err)
	}
	keepEmptyUserDir := filepath.Join(outDir, "EmptyUserDir")
	if err := os.MkdirAll(keepEmptyUserDir, 0o755); err != nil {
		t.Fatal(err)
	}
	realNoteTarget := filepath.Join(tmp, "external-note.txt")
	if err := os.WriteFile(realNoteTarget, []byte("ok"), 0o644); err != nil {
		t.Fatal(err)
	}
	keepUserFileSymlink := filepath.Join(outDir, "note-link.txt")
	if err := os.Symlink(realNoteTarget, keepUserFileSymlink); err != nil {
		t.Fatal(err)
	}

	resolved := map[string]workspace.ResolvedModuleArtifact{
		"Pkg.Mod": {
			Module:        "Pkg.Mod",
			BaseOleanPath: modOlean,
			OleanParts:    []string{modOlean, modServer, modPriv},
			IRParts:       []string{modIRSig, modIR},
			Unstubbed:     true,
		},
	}
	if f := exportResolvedArtifacts(ctx, outDir, resolved, true); f != nil {
		t.Fatalf("exportResolvedArtifacts failed: %+v", f)
	}
	for rel, want := range map[string]string{
		"Pkg/Mod.olean":         "olean-v1",
		"Pkg/Mod.olean.server":  "server-v1",
		"Pkg/Mod.olean.private": "priv-v1",
		"Pkg/Mod.ir":            "ir-v1",
		"Pkg/Mod.ir.sig":        "irsig-v1",
	} {
		got, err := os.ReadFile(filepath.Join(outDir, filepath.FromSlash(rel)))
		if err != nil {
			t.Fatalf("read exported %s: %v", rel, err)
		}
		if string(got) != want {
			t.Fatalf("exported %s = %q, want %q", rel, string(got), want)
		}
	}
	if _, err := os.Stat(staleFile); !os.IsNotExist(err) {
		t.Fatalf("expected stale artifact %s to be pruned", staleFile)
	}
	if _, err := os.Stat(filepath.Join(outDir, "StalePkg")); !os.IsNotExist(err) {
		t.Fatalf("expected empty stale directory to be removed")
	}
	if got, err := os.ReadFile(keepUserFile); err != nil || string(got) != "keep-me" {
		t.Fatalf("unrelated user file must be preserved: err=%v got=%q", err, string(got))
	}
	if st, err := os.Stat(keepEmptyUserDir); err != nil || !st.IsDir() {
		t.Fatalf("pre-existing unrelated empty user dir must be preserved: err=%v", err)
	}
	if _, err := os.Lstat(keepUserFileSymlink); err != nil {
		t.Fatalf("unrelated regular-file symlink must be preserved: err=%v", err)
	}

	// 3. Re-exporting the same module without .server/.private/.ir removes stale companion suffixes,
	// and pruneStale=false preserves other modules already in exportDir.
	otherMod := filepath.Join(outDir, "Other.olean")
	if err := os.WriteFile(otherMod, []byte("other"), 0o644); err != nil {
		t.Fatal(err)
	}
	modOleanV2 := writePart("Pkg/Mod.olean", "olean-v2")
	resolvedV2 := map[string]workspace.ResolvedModuleArtifact{
		"Pkg.Mod": {
			Module:        "Pkg.Mod",
			BaseOleanPath: modOleanV2,
			OleanParts:    []string{modOleanV2},
			Unstubbed:     true,
		},
	}
	if f := exportResolvedArtifacts(ctx, outDir, resolvedV2, false); f != nil {
		t.Fatalf("re-export failed: %+v", f)
	}
	if got, err := os.ReadFile(filepath.Join(outDir, "Pkg", "Mod.olean")); err != nil || string(got) != "olean-v2" {
		t.Fatalf("re-exported Mod.olean = %q, err=%v", string(got), err)
	}
	for _, removed := range []string{"Pkg/Mod.olean.server", "Pkg/Mod.olean.private", "Pkg/Mod.ir", "Pkg/Mod.ir.sig"} {
		if _, err := os.Stat(filepath.Join(outDir, filepath.FromSlash(removed))); !os.IsNotExist(err) {
			t.Fatalf("expected stale companion %s to be removed", removed)
		}
	}
	if got, err := os.ReadFile(otherMod); err != nil || string(got) != "other" {
		t.Fatalf("targeted export (pruneStale=false) must preserve unrelated module: err=%v got=%q", err, string(got))
	}

	// 4. Refuse symlink traversal inside exportDir.
	symExport := filepath.Join(tmp, "sym-inside")
	if err := os.MkdirAll(symExport, 0o755); err != nil {
		t.Fatal(err)
	}
	victim := filepath.Join(tmp, "victim")
	if err := os.MkdirAll(victim, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(victim, filepath.Join(symExport, "Pkg")); err != nil {
		t.Fatal(err)
	}
	if f := exportResolvedArtifacts(ctx, symExport, resolvedV2, false); f == nil {
		t.Fatalf("expected failure when traversing symlink subdir inside exportDir")
	}
	if _, err := os.Stat(filepath.Join(victim, "Mod.olean")); !os.IsNotExist(err) {
		t.Fatalf("must never write through symlink inside exportDir")
	}

	// 5. Companion symlink/directory and CheckAll symlinked artifacts/dirs must fail closed
	// during up-front destination validation BEFORE writing any earlier modules.
	alphaOlean := writePart("Alpha/First.olean", "alpha-v1")
	twoMods := map[string]workspace.ResolvedModuleArtifact{
		"Alpha.First": {
			Module:        "Alpha.First",
			BaseOleanPath: alphaOlean,
			OleanParts:    []string{alphaOlean},
			Unstubbed:     true,
		},
		"Pkg.Mod": {
			Module:        "Pkg.Mod",
			BaseOleanPath: modOleanV2,
			OleanParts:    []string{modOleanV2},
			Unstubbed:     true,
		},
	}

	t.Run("companion_symlink_fails_before_any_writes", func(t *testing.T) {
		dir := filepath.Join(tmp, "comp-sym")
		if err := os.MkdirAll(filepath.Join(dir, "Pkg"), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.Symlink(modServer, filepath.Join(dir, "Pkg", "Mod.olean.server")); err != nil {
			t.Fatal(err)
		}
		if f := exportResolvedArtifacts(ctx, dir, twoMods, false); f == nil {
			t.Fatalf("expected failure on symlinked companion .olean.server")
		}
		if _, err := os.Stat(filepath.Join(dir, "Alpha", "First.olean")); !os.IsNotExist(err) {
			t.Fatalf("earlier module Alpha.First must not be written when later module fails pre-validation")
		}
	})

	t.Run("companion_dir_fails_before_any_writes", func(t *testing.T) {
		dir := filepath.Join(tmp, "comp-dir")
		if err := os.MkdirAll(filepath.Join(dir, "Pkg", "Mod.ir"), 0o755); err != nil {
			t.Fatal(err)
		}
		if f := exportResolvedArtifacts(ctx, dir, twoMods, false); f == nil {
			t.Fatalf("expected failure when companion path is a directory")
		}
		if _, err := os.Stat(filepath.Join(dir, "Alpha", "First.olean")); !os.IsNotExist(err) {
			t.Fatalf("earlier module Alpha.First must not be written when companion dir fails pre-validation")
		}
	})

	t.Run("prune_rejects_symlinked_stale_olean_and_symlinked_subdir", func(t *testing.T) {
		dir1 := filepath.Join(tmp, "prune-sym-olean")
		if err := os.MkdirAll(dir1, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.Symlink(modOlean, filepath.Join(dir1, "Stale.olean")); err != nil {
			t.Fatal(err)
		}
		if f := exportResolvedArtifacts(ctx, dir1, twoMods, true); f == nil {
			t.Fatalf("expected CheckAll export to reject symlinked stale .olean")
		}
		if _, err := os.Stat(filepath.Join(dir1, "Alpha", "First.olean")); !os.IsNotExist(err) {
			t.Fatalf("must not write any modules when CheckAll pre-validation finds symlinked .olean")
		}

		dir2 := filepath.Join(tmp, "prune-sym-subdir")
		if err := os.MkdirAll(dir2, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.Symlink(victim, filepath.Join(dir2, "OtherSub")); err != nil {
			t.Fatal(err)
		}
		if f := exportResolvedArtifacts(ctx, dir2, twoMods, true); f == nil {
			t.Fatalf("expected CheckAll export to reject symlinked subdirectory")
		}
		if _, err := os.Stat(filepath.Join(dir2, "Alpha", "First.olean")); !os.IsNotExist(err) {
			t.Fatalf("must not write any modules when CheckAll pre-validation finds symlinked subdir")
		}
	})

	t.Run("dangling_ancestor_rejected_by_ensureExportRootDir", func(t *testing.T) {
		dangling := filepath.Join(tmp, "ensure-dangling")
		if err := os.Symlink(filepath.Join(tmp, "missing-target"), dangling); err != nil {
			t.Fatal(err)
		}
		if f := exportResolvedArtifacts(ctx, filepath.Join(dangling, "nested"), resolvedV2, false); f == nil {
			t.Fatalf("expected ensureExportRootDir to reject dangling symlink ancestor")
		}
	})

	// 6. Concurrent exports to the same ExportOleanDir serialize cleanly without ENOENT races.
	t.Run("concurrent_exports_serialize", func(t *testing.T) {
		sharedDir := filepath.Join(tmp, "concurrent-export")
		var wg sync.WaitGroup
		errs := make(chan *abstract.Failure, 16)
		for i := 0; i < 8; i++ {
			wg.Add(1)
			prune := i%2 == 0
			payload := resolvedV2
			if prune {
				payload = twoMods
			}
			go func(p map[string]workspace.ResolvedModuleArtifact, doPrune bool) {
				defer wg.Done()
				for iter := 0; iter < 5; iter++ {
					if f := exportResolvedArtifacts(ctx, sharedDir, p, doPrune); f != nil {
						errs <- f
						return
					}
				}
			}(payload, prune)
		}
		wg.Wait()
		close(errs)
		for f := range errs {
			t.Fatalf("concurrent export failed: %+v", f)
		}
		if got, err := os.ReadFile(filepath.Join(sharedDir, "Pkg", "Mod.olean")); err != nil || string(got) != "olean-v2" {
			t.Fatalf("post-concurrency Pkg/Mod.olean = %q, err=%v", string(got), err)
		}
	})
}

func TestDonorSilentSorryReelaboratesForExport(t *testing.T) {
	// Unit check: donorMustElaborate must reject DonorMayHaveSilentSorry when needUnstubbed is true
	// even if denySorry is false.
	pm := workspace.PlannedModule{
		Module:      "Sample.Dep",
		InitialPlan: workspace.PlanLinkDonor,
		PreResolved: &workspace.ResolvedModuleArtifact{
			Module:                  "Sample.Dep",
			BaseOleanPath:           "/donor/Sample/Dep.olean",
			OleanExportHash:         "hash",
			Unstubbed:               true,
			DonorTraceLoaded:        true,
			DonorMayHaveSilentSorry: true,
		},
	}
	mustElab, _ := donorMustElaborate(&workspace.CheckPlan{}, &pm, map[string]workspace.ResolvedModuleArtifact{}, false, false, true)
	if !mustElab {
		t.Fatalf("expected donorMustElaborate=true when needUnstubbed=true and DonorMayHaveSilentSorry=true")
	}

	// Real-Lean end-to-end check: donor .lake/build/lib/lean/Sample/Dep.olean compiled with
	// -Ddebug.proofAsSorry=true (unexplained sorryAx in .olean) must be re-elaborated cleanly
	// when ExportOleanDir is set even with DenySorry=false.
	_, tc := requireRealLeanToolchain(t)
	ctx, cancel := context.WithTimeout(context.Background(), 3*time.Minute)
	defer cancel()

	proj := makeRealLeanProject(t, "donor-silent-sorry", map[string]string{
		"Sample/Dep.lean":  "theorem depThm (a b : Nat) : a + b = b + a := Nat.add_comm a b\n",
		"Sample/Main.lean": "import Sample.Dep\ntheorem mainThm (a b : Nat) : a + b = b + a := depThm a b\n",
	})
	donorLib := filepath.Join(proj, ".lake", "build", "lib", "lean")
	if err := os.MkdirAll(filepath.Join(donorLib, "Sample"), 0o755); err != nil {
		t.Fatal(err)
	}
	depOlean := filepath.Join(donorLib, "Sample", "Dep.olean")
	sysLib := filepath.Join(string(tc.Sysroot), "lib", "lean")
	cmd := exec.CommandContext(
		ctx,
		tc.Sysroot.BinLean(),
		"-Ddebug.proofAsSorry=true",
		"-o", depOlean,
		filepath.Join(proj, "Sample", "Dep.lean"),
	)
	cmd.Dir = proj
	cmd.Env = append(os.Environ(), "LEAN_PATH="+donorLib+string(os.PathListSeparator)+sysLib)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("compile stubbed donor Dep.olean failed: %v\n%s", err, string(out))
	}
	// Verify the stubbed donor .olean genuinely carries sorryAx before invoking lean-fast.
	stubAx := runLeanPrintAxioms(t, tc, donorLib, "import Sample.Dep\n#print axioms depThm\n")
	if !strings.Contains(stubAx, "sorryAx") {
		t.Fatalf("expected stubbed donor .olean to contain sorryAx, got:\n%s", stubAx)
	}

	cacheDir := filepath.Join(t.TempDir(), "cache")
	exportDir := filepath.Join(t.TempDir(), "clean-export")
	res := Check(ctx, abstract.Config{
		ProjectDir: abstract.DirPath(proj),
		CacheDir:   abstract.DirPath(cacheDir),
	}, abstract.CheckRequest{
		Targets:         []abstract.FilePath{"Sample/Main.lean"},
		SkipReverseDeps: true,
		DenySorry:       false,
		ExportOleanDir:  abstract.DirPath(exportDir),
	})
	if !res.Passed || res.Failure != nil {
		t.Fatalf("export check failed: %+v", res)
	}
	depRes := findModuleResult(t, res, "Sample.Dep")
	if depRes.ModuleCacheHit {
		t.Fatalf("expected stubbed donor Sample.Dep to be re-elaborated, got cache hit: %+v", depRes)
	}
	cleanAx := runLeanPrintAxioms(t, tc, exportDir, "import Sample.Main\n#print axioms depThm\n#print axioms mainThm\n")
	if strings.Contains(cleanAx, "sorryAx") {
		t.Fatalf("exported .oleans must not inherit sorryAx from stubbed donor:\n%s", cleanAx)
	}
}

func runLeanPrintAxioms(t *testing.T, tc toolchain.Toolchain, libDir, snippet string) string {
	t.Helper()
	ctx, cancel := context.WithTimeout(context.Background(), 60*time.Second)
	defer cancel()
	cmd := exec.CommandContext(ctx, tc.Sysroot.BinLean(), "--stdin")
	cmd.Stdin = strings.NewReader(snippet)
	sysLib := filepath.Join(string(tc.Sysroot), "lib", "lean")
	cmd.Env = append(os.Environ(), "LEAN_PATH="+libDir+string(os.PathListSeparator)+sysLib)
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("lean --stdin with LEAN_PATH=%s failed: %v\n%s", libDir, err, string(out))
	}
	return string(out)
}

func TestExportOleanDirRealLean(t *testing.T) {
	_, tc := requireRealLeanToolchain(t)
	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Minute)
	defer cancel()

	proj := makeRealLeanProject(t, "export-proj", map[string]string{
		"Sample/Dep.lean": strings.Join([]string{
			"def helper (n : Nat) : Nat := n + 1",
			"theorem depThm (a b : Nat) : a + b = b + a := Nat.add_comm a b",
			"theorem depThm2 (x : Nat) : x + 0 = x := by simp",
			"",
		}, "\n"),
		"Sample/Main.lean":      "import Sample.Dep\ntheorem mainThm (a b : Nat) : a + b = b + a := depThm a b\n",
		"Sample/AConsumer.lean": "import Sample.Main\ntheorem consumerThm (a b : Nat) : a + b = b + a := mainThm a b\n",
		"Sample/Extra.lean":     "theorem extraThm : True := trivial\n",
	})
	cacheDir := filepath.Join(t.TempDir(), "cache")
	cfg := abstract.Config{
		ProjectDir: abstract.DirPath(proj),
		CacheDir:   abstract.DirPath(cacheDir),
	}

	// Step 1: Populate theorem proof cache, then trigger theorem reuse (stubbed artifacts) on normal check.
	warm := Check(ctx, cfg, abstract.CheckRequest{CheckAll: true})
	if !warm.Passed || warm.Failure != nil {
		t.Fatalf("warm check failed: %+v", warm)
	}
	time.Sleep(15 * time.Millisecond)
	if err := os.WriteFile(
		filepath.Join(proj, "Sample", "Dep.lean"),
		[]byte(strings.Join([]string{
			"def helper (n : Nat) : Nat := n + 1",
			"theorem depThm (a b : Nat) : a + b = b + a := Nat.add_comm a b",
			"theorem depThm2 (x : Nat) : x + 0 = x := by exact Nat.add_zero x",
			"",
		}, "\n")),
		0o644,
	); err != nil {
		t.Fatal(err)
	}
	stubbedRun := Check(ctx, cfg, abstract.CheckRequest{CheckAll: true})
	if !stubbedRun.Passed || stubbedRun.Failure != nil {
		t.Fatalf("stubbed check failed: %+v", stubbedRun)
	}
	depStub := findModuleResult(t, stubbedRun, "Sample.Dep")
	if depStub.TheoremsReused == 0 {
		t.Fatalf("expected normal check to reuse cached theorem in Sample.Dep, got %+v", depStub)
	}

	// Step 2: Export clean unstubbed .oleans; verify real Lean sees zero sorryAx and .lake/build stays untouched.
	exportDir := filepath.Join(t.TempDir(), "exported")
	expRes := Check(ctx, cfg, abstract.CheckRequest{
		CheckAll:       true,
		ExportOleanDir: abstract.DirPath(exportDir),
	})
	if !expRes.Passed || expRes.Failure != nil {
		t.Fatalf("export check failed: %+v", expRes)
	}
	for _, mr := range expRes.Modules {
		if mr.TheoremsReused != 0 {
			t.Fatalf("export check must not stub theorems, got %+v", mr)
		}
	}
	if _, err := os.Stat(filepath.Join(proj, ".lake", "build")); !os.IsNotExist(err) {
		t.Fatalf("export must never create or modify project .lake/build")
	}
	axOut := runLeanPrintAxioms(t, tc, exportDir, "import Sample.Main\n#print axioms depThm\n#print axioms depThm2\n#print axioms mainThm\n")
	if strings.Contains(axOut, "sorryAx") {
		t.Fatalf("exported .oleans leaked sorryAx:\n%s", axOut)
	}
	if !strings.Contains(axOut, "'depThm'") || !strings.Contains(axOut, "'mainThm'") {
		t.Fatalf("unexpected #print axioms output:\n%s", axOut)
	}
	assertMonotonicExportMTimes := func(dir string) {
		t.Helper()
		statMT := func(rel string) time.Time {
			fi, err := os.Stat(filepath.Join(dir, rel))
			if err != nil {
				t.Fatalf("stat %s: %v", rel, err)
			}
			return fi.ModTime()
		}
		tDep := statMT(filepath.Join("Sample", "Dep.olean"))
		tMain := statMT(filepath.Join("Sample", "Main.olean"))
		tCons := statMT(filepath.Join("Sample", "AConsumer.olean"))
		if tDep.After(tMain) {
			t.Fatalf("exported Dep.olean (%v) newer than Main.olean (%v)", tDep, tMain)
		}
		if tMain.After(tCons) {
			t.Fatalf("exported Main.olean (%v) newer than AConsumer.olean (%v)", tMain, tCons)
		}
	}
	assertMonotonicExportMTimes(exportDir)

	// Step 3: Second export run hits the unstubbed module CAS cache with zero re-elaboration.
	exportDir2 := filepath.Join(t.TempDir(), "exported-cached")
	expCached := Check(ctx, cfg, abstract.CheckRequest{
		CheckAll:       true,
		ExportOleanDir: abstract.DirPath(exportDir2),
	})
	if !expCached.Passed || expCached.Failure != nil {
		t.Fatalf("cached export check failed: %+v", expCached)
	}
	for _, mr := range expCached.Modules {
		if !mr.ModuleCacheHit {
			t.Fatalf("expected unstubbed CAS cache hit on second export run, got %+v", mr)
		}
	}
	axOut2 := runLeanPrintAxioms(t, tc, exportDir2, "import Sample.Main\n#print axioms depThm\n#print axioms mainThm\n")
	if strings.Contains(axOut2, "sorryAx") {
		t.Fatalf("cached exported .oleans leaked sorryAx:\n%s", axOut2)
	}
	assertMonotonicExportMTimes(exportDir2)

	// Step 4: Targeted export includes local transitive deps without pruning unrelated modules.
	targetedDir := filepath.Join(t.TempDir(), "targeted-export")
	if err := os.MkdirAll(targetedDir, 0o755); err != nil {
		t.Fatal(err)
	}
	unrelated := filepath.Join(targetedDir, "Unrelated.olean")
	if err := os.WriteFile(unrelated, []byte("keep"), 0o644); err != nil {
		t.Fatal(err)
	}
	tRes := Check(ctx, cfg, abstract.CheckRequest{
		Targets:         []abstract.FilePath{"Sample/Main.lean"},
		SkipReverseDeps: true,
		ExportOleanDir:  abstract.DirPath(targetedDir),
	})
	if !tRes.Passed || tRes.Failure != nil {
		t.Fatalf("targeted export failed: %+v", tRes)
	}
	axTarget := runLeanPrintAxioms(t, tc, targetedDir, "import Sample.Main\n#print axioms mainThm\n")
	if strings.Contains(axTarget, "sorryAx") {
		t.Fatalf("targeted exported .oleans leaked sorryAx:\n%s", axTarget)
	}
	if _, err := os.Stat(unrelated); err != nil {
		t.Fatalf("targeted export must not prune unrelated module: %v", err)
	}

	// Step 5: --no-cache + ExportOleanDir exports cleanly from scratch artifacts before cleanup.
	noCacheDir := filepath.Join(t.TempDir(), "nocache-export")
	ncRes := Check(ctx, cfg, abstract.CheckRequest{
		Targets:         []abstract.FilePath{"Sample/Main.lean"},
		SkipReverseDeps: true,
		BypassCache:     true,
		ExportOleanDir:  abstract.DirPath(noCacheDir),
	})
	if !ncRes.Passed || ncRes.Failure != nil {
		t.Fatalf("no-cache export failed: %+v", ncRes)
	}
	axNC := runLeanPrintAxioms(t, tc, noCacheDir, "import Sample.Main\n#print axioms mainThm\n")
	if strings.Contains(axNC, "sorryAx") {
		t.Fatalf("no-cache exported .oleans leaked sorryAx:\n%s", axNC)
	}

	// Step 6: Deleting Sample/Extra.lean and re-running CheckAll prunes Sample/Extra.olean.
	if err := os.Remove(filepath.Join(proj, "Sample", "Extra.lean")); err != nil {
		t.Fatal(err)
	}
	pruneRes := Check(ctx, cfg, abstract.CheckRequest{
		CheckAll:       true,
		ExportOleanDir: abstract.DirPath(exportDir),
	})
	if !pruneRes.Passed || pruneRes.Failure != nil {
		t.Fatalf("prune export check failed: %+v", pruneRes)
	}
	if _, err := os.Stat(filepath.Join(exportDir, "Sample", "Extra.olean")); !os.IsNotExist(err) {
		t.Fatalf("expected deleted module Sample/Extra.olean to be pruned from exportDir")
	}

	// Step 7: Failing check must never create or modify exportDir.
	if err := os.WriteFile(filepath.Join(proj, "Sample", "Main.lean"), []byte("import Sample.Dep\ntheorem broken : False := trivial\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	failDir := filepath.Join(t.TempDir(), "never-created")
	failRes := Check(ctx, cfg, abstract.CheckRequest{
		CheckAll:       true,
		ExportOleanDir: abstract.DirPath(failDir),
	})
	if failRes.Passed {
		t.Fatalf("expected failing check, got Passed=true")
	}
	if _, err := os.Stat(failDir); !os.IsNotExist(err) {
		t.Fatalf("failing check must not create exportDir %q", failDir)
	}
}

func TestOrderExportModulesTopological(t *testing.T) {
	resolved := map[string]workspace.ResolvedModuleArtifact{
		"Pkg.A_Consumer": {},
		"Pkg.B_Consumer": {},
		"Pkg.M_Mid":      {},
		"Pkg.Z_Prelude":  {},
	}
	deps := map[string][]string{
		"Pkg.A_Consumer": {"Pkg.M_Mid", "External.Ignored"},
		"Pkg.B_Consumer": {"Pkg.Z_Prelude"},
		"Pkg.M_Mid":      {"Pkg.Z_Prelude", "Pkg.Z_Prelude"},
		"Pkg.Z_Prelude":  nil,
	}
	got := orderExportModules(resolved, deps)
	want := []string{"Pkg.Z_Prelude", "Pkg.B_Consumer", "Pkg.M_Mid", "Pkg.A_Consumer"}
	if len(got) != len(want) {
		t.Fatalf("orderExportModules len = %d (%v), want %v", len(got), got, want)
	}
	for i := range want {
		if got[i] != want[i] {
			t.Fatalf("orderExportModules = %v, want %v", got, want)
		}
	}
}

func TestExportOleanDirTopologicalOrderAndMonotonicMTime(t *testing.T) {
	srcRoot := t.TempDir()
	outDir := filepath.Join(t.TempDir(), "exported")

	makeArt := func(mod string) workspace.ResolvedModuleArtifact {
		base := workspace.ModuleArtifactBase(srcRoot, mod)
		if err := os.MkdirAll(filepath.Dir(base), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(base, []byte("olean-"+mod), 0o644); err != nil {
			t.Fatal(err)
		}
		return workspace.ResolvedModuleArtifact{
			Module:        mod,
			BaseOleanPath: base,
			OleanParts:    []string{base},
			Unstubbed:     true,
		}
	}

	// Reverse-alphabetical dependency chain: A_Top imports M_Mid imports Z_Prelude.
	resolved := map[string]workspace.ResolvedModuleArtifact{
		"Pkg.A_Top":     makeArt("Pkg.A_Top"),
		"Pkg.M_Mid":     makeArt("Pkg.M_Mid"),
		"Pkg.Z_Prelude": makeArt("Pkg.Z_Prelude"),
	}
	deps := map[string][]string{
		"Pkg.A_Top":     {"Pkg.M_Mid"},
		"Pkg.M_Mid":     {"Pkg.Z_Prelude"},
		"Pkg.Z_Prelude": nil,
	}

	if f := exportResolvedArtifactsOrdered(context.Background(), outDir, resolved, deps, true); f != nil {
		t.Fatalf("exportResolvedArtifactsOrdered failed: %+v", f)
	}

	statMTime := func(mod string) time.Time {
		fi, err := os.Stat(workspace.ModuleArtifactBase(outDir, mod))
		if err != nil {
			t.Fatalf("stat %s: %v", mod, err)
		}
		return fi.ModTime()
	}
	tPre := statMTime("Pkg.Z_Prelude")
	tMid := statMTime("Pkg.M_Mid")
	tTop := statMTime("Pkg.A_Top")
	if tPre.After(tMid) {
		t.Fatalf("dependency Z_Prelude mtime (%v) is newer than importer M_Mid (%v)", tPre, tMid)
	}
	if tMid.After(tTop) {
		t.Fatalf("dependency M_Mid mtime (%v) is newer than importer A_Top (%v)", tMid, tTop)
	}
}
