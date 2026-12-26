package workspace

import (
	"context"
	"errors"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/orbitingflea/lean-fast/internal/lakefile"
)

func TestFindLakeProjectRootPrefersLeanOverToml(t *testing.T) {
	tcID := mockTestToolchain(t)
	ctx := context.Background()
	cacheRoot := t.TempDir()
	proj := t.TempDir()

	mustWriteFile(t, filepath.Join(proj, "lean-toolchain"), tcID+"\n")
	mustWriteFile(t, filepath.Join(proj, "lakefile.toml"), "name = \"from_toml\"\n[[lean_lib]]\nname = \"TomlOnly\"\n")
	mustWriteFile(t, filepath.Join(proj, "lakefile.lean"), "import Lake\nopen Lake DSL\npackage from_lean\n@[default_target]\nlean_lib LeanPreferred\n")
	mustWriteFile(t, filepath.Join(proj, "LeanPreferred.lean"), "def x : Nat := 1\n")

	layout, err := discoverProject(ctx, cacheRoot, proj, "")
	if err != nil {
		t.Fatalf("DiscoverProject: %v", err)
	}
	if layout.PackageName != "from_lean" {
		t.Fatalf("PackageName = %q, want from_lean (lakefile.lean must take precedence over lakefile.toml)", layout.PackageName)
	}
	var libNames []string
	for _, lib := range layout.Libs {
		libNames = append(libNames, lib.Name)
	}
	if !slices.Contains(libNames, "LeanPreferred") || slices.Contains(libNames, "TomlOnly") {
		t.Fatalf("Libs = %v, want LeanPreferred only", libNames)
	}
}

// mustEvalSymlinks returns the canonical form of an existing path, since
// layout paths are canonical (t.TempDir is under a symlink on macOS).
func mustEvalSymlinks(t *testing.T, p string) string {
	t.Helper()
	c, err := filepath.EvalSymlinks(p)
	if err != nil {
		t.Fatal(err)
	}
	return c
}

func TestManifestPathCopyFalseSubDirAndEmptyRevParity(t *testing.T) {
	tcID := mockTestToolchain(t)
	ctx := context.Background()

	t.Run("path_copy_false_uses_declared_dir_and_rejects_unrelated_donor", func(t *testing.T) {
		cacheRoot := t.TempDir()
		root := t.TempDir()
		wt := filepath.Join(root, "wt")
		donor := filepath.Join(root, "donor")
		wtLocalDep := filepath.Join(root, "wt-dep")
		donorLocalDep := filepath.Join(root, "donor-dep")

		mustWriteFile(t, filepath.Join(wt, "lean-toolchain"), tcID+"\n")
		mustWriteFile(t, filepath.Join(wt, "lakefile.toml"), "name = \"app\"\n[[lean_lib]]\nname = \"App\"\n")
		mustWriteFile(t, filepath.Join(wt, "lake-manifest.json"), `{
			"version": "1.3.0",
			"packagesDir": ".lake/packages",
			"packages": [{
				"name": "localdep",
				"type": "path",
				"dir": "../wt-dep",
				"copy": false,
				"inherited": false,
				"configFile": "lakefile.toml"
			}]
		}`)
		mustWriteFile(t, filepath.Join(wtLocalDep, ".lake", "build", "lib", "lean", "LocalDep.olean"), "wt-dep")

		mustWriteFile(t, filepath.Join(donor, "lean-toolchain"), tcID+"\n")
		mustWriteFile(t, filepath.Join(donor, "lakefile.toml"), "name = \"app\"\n[[lean_lib]]\nname = \"App\"\n")
		mustWriteFile(t, filepath.Join(donor, "lake-manifest.json"), `{
			"version": "1.3.0",
			"packagesDir": ".lake/packages",
			"packages": [{
				"name": "localdep",
				"type": "path",
				"dir": "../donor-dep",
				"copy": false,
				"inherited": false,
				"configFile": "lakefile.toml"
			}]
		}`)
		mustWriteFile(t, filepath.Join(donor, ".lake", "packages", "localdep", ".lake", "build", "lib", "lean", "LocalDep.olean"), "stale-donor")
		mustWriteFile(t, filepath.Join(donorLocalDep, ".lake", "build", "lib", "lean", "LocalDep.olean"), "donor-dep")

		layout, err := discoverProject(ctx, cacheRoot, wt, donor)
		if err != nil {
			t.Fatalf("DiscoverProject: %v", err)
		}
		wantDir := mustEvalSymlinks(t, filepath.Join(wtLocalDep, ".lake", "build", "lib", "lean"))
		if len(layout.PackageSearchDirs) != 1 || string(layout.PackageSearchDirs[0]) != wantDir {
			t.Fatalf("PackageSearchDirs = %v, want [%s]", layout.PackageSearchDirs, wantDir)
		}
		if len(layout.MissingPackages) != 0 {
			t.Fatalf("unexpected MissingPackages = %v", layout.MissingPackages)
		}
	})

	t.Run("git_subdir_used_for_package_search_dir", func(t *testing.T) {
		cacheRoot := t.TempDir()
		wt := t.TempDir()
		donor := t.TempDir()

		manifest := `{
			"version": "1.3.0",
			"packagesDir": ".lake/packages",
			"packages": [{
				"name": "mono",
				"type": "git",
				"url": "https://example.invalid/mono",
				"rev": "deadbeef1234",
				"subDir": "packages/sub",
				"inherited": false,
				"configFile": "lakefile.toml"
			}]
		}`
		for _, dir := range []string{wt, donor} {
			mustWriteFile(t, filepath.Join(dir, "lean-toolchain"), tcID+"\n")
			mustWriteFile(t, filepath.Join(dir, "lakefile.toml"), "name = \"app\"\n[[lean_lib]]\nname = \"App\"\n")
			mustWriteFile(t, filepath.Join(dir, "lake-manifest.json"), manifest)
		}
		subLib := filepath.Join(donor, ".lake", "packages", "mono", "packages", "sub", ".lake", "build", "lib", "lean")
		mustWriteFile(t, filepath.Join(subLib, "SubPkg.olean"), "sub")

		layout, err := discoverProject(ctx, cacheRoot, wt, donor)
		if err != nil {
			t.Fatalf("DiscoverProject: %v", err)
		}
		if wantSub := mustEvalSymlinks(t, subLib); len(layout.PackageSearchDirs) != 1 || string(layout.PackageSearchDirs[0]) != wantSub {
			t.Fatalf("PackageSearchDirs = %v, want [%s]", layout.PackageSearchDirs, wantSub)
		}
		if len(layout.MissingPackages) != 0 {
			t.Fatalf("unexpected MissingPackages = %v", layout.MissingPackages)
		}
	})

	t.Run("empty_rev_never_matches_across_donor", func(t *testing.T) {
		cacheRoot := t.TempDir()
		wt := t.TempDir()
		donor := t.TempDir()

		manifest := `{"version": "1.3.0", "packagesDir": ".lake/packages", "packages": [{"name": "dep", "type": "git", "rev": ""}]}`
		for _, dir := range []string{wt, donor} {
			mustWriteFile(t, filepath.Join(dir, "lean-toolchain"), tcID+"\n")
			mustWriteFile(t, filepath.Join(dir, "lakefile.toml"), "name = \"app\"\n[[lean_lib]]\nname = \"App\"\n")
			mustWriteFile(t, filepath.Join(dir, "lake-manifest.json"), manifest)
		}
		mustWriteFile(t, filepath.Join(donor, ".lake", "packages", "dep", ".lake", "build", "lib", "lean", "Dep.olean"), "x")

		layout, err := discoverProject(ctx, cacheRoot, wt, donor)
		if err != nil {
			t.Fatalf("DiscoverProject: %v", err)
		}
		if !slices.Contains(layout.MissingPackages, "dep") {
			t.Fatalf("expected empty rev git package not to match donor, got MissingPackages=%v PackageSearchDirs=%v", layout.MissingPackages, layout.PackageSearchDirs)
		}
	})
}

func TestDonorMissingToolchainRejectedAndBuildTypeFlags(t *testing.T) {
	tcID := mockTestToolchain(t)
	ctx := context.Background()

	t.Run("explicit_donor_missing_lean_toolchain_rejected", func(t *testing.T) {
		cacheRoot := t.TempDir()
		wt := t.TempDir()
		noTCDonor := t.TempDir()
		mustWriteFile(t, filepath.Join(wt, "lean-toolchain"), tcID+"\n")
		mustWriteFile(t, filepath.Join(wt, "lakefile.toml"), "name = \"app\"\n[[lean_lib]]\nname = \"App\"\n")
		mustWriteFile(t, filepath.Join(noTCDonor, "lakefile.toml"), "name = \"app\"\n")
		mustWriteFile(t, filepath.Join(noTCDonor, ".lake", "build", "lib", "lean", "App.olean"), "x")

		if _, err := discoverProject(ctx, cacheRoot, wt, noTCDonor); err == nil || !strings.Contains(err.Error(), "toolchain") {
			t.Fatalf("expected error mentioning toolchain for donor without lean-toolchain, got %v", err)
		}
	})

	t.Run("buildType_debug_sets_debugAssertions_with_pkg_target_min", func(t *testing.T) {
		cacheRoot := t.TempDir()
		proj := t.TempDir()
		mustWriteFile(t, filepath.Join(proj, "lean-toolchain"), tcID+"\n")
		mustWriteFile(t, filepath.Join(proj, "lakefile.lean"), `import Lake
open Lake DSL

package p where
  buildType := .release

lean_lib DbgLib where
  buildType := .debug

lean_lib RelLib
`)
		mustWriteFile(t, filepath.Join(proj, "DbgLib.lean"), "def a := 1\n")
		mustWriteFile(t, filepath.Join(proj, "RelLib.lean"), "def b := 2\n")

		layout, err := discoverProject(ctx, cacheRoot, proj, "")
		if err != nil {
			t.Fatalf("DiscoverProject: %v", err)
		}
		hasDbg := func(file string) bool {
			for _, o := range layout.SetupSpecForFile(file).SemanticOpts {
				if o.Name == "debugAssertions" && o.Value == true {
					return true
				}
			}
			return false
		}
		if !hasDbg(filepath.Join(layout.ProjectRoot, "DbgLib.lean")) {
			t.Fatalf("expected debugAssertions=true for DbgLib, got %v", layout.SetupSpecForFile(filepath.Join(layout.ProjectRoot, "DbgLib.lean")).SemanticOpts)
		}
		if hasDbg(filepath.Join(layout.ProjectRoot, "RelLib.lean")) {
			t.Fatalf("did not expect debugAssertions=true for RelLib, got %v", layout.SetupSpecForFile(filepath.Join(layout.ProjectRoot, "RelLib.lean")).SemanticOpts)
		}
	})

	t.Run("unknown_non_D_lean_arg_fails_closed", func(t *testing.T) {
		cacheRoot := t.TempDir()
		proj := t.TempDir()
		mustWriteFile(t, filepath.Join(proj, "lean-toolchain"), tcID+"\n")
		mustWriteFile(t, filepath.Join(proj, "lakefile.toml"), "name = \"p\"\nmoreLeanArgs = [\"--unknown-flag\"]\n[[lean_lib]]\nname = \"P\"\n")
		if _, err := discoverProject(ctx, cacheRoot, proj, ""); err == nil {
			t.Fatal("expected unsupported non--D moreLeanArgs flag to fail DiscoverProject")
		}
	})

	t.Run("attribute_default_target_and_unmaterialized_require", func(t *testing.T) {
		cacheRoot := t.TempDir()
		proj := t.TempDir()
		mustWriteFile(t, filepath.Join(proj, "lean-toolchain"), tcID+"\n")
		mustWriteFile(t, filepath.Join(proj, "lakefile.lean"), `import Lake
open Lake DSL

package p

require "org" / "mydep"

@[default_target]
lean_lib Foo
`)
		mustWriteFile(t, filepath.Join(proj, "Foo.lean"), "def a := 1\n")

		layout, err := discoverProject(ctx, cacheRoot, proj, "")
		if err != nil {
			t.Fatalf("DiscoverProject: %v", err)
		}
		if !slices.Contains(layout.DefaultTargets, "Foo") {
			t.Fatalf("DefaultTargets = %v, want Foo from attribute [default_target]", layout.DefaultTargets)
		}
		if !slices.Contains(layout.MissingPackages, "mydep") {
			t.Fatalf("MissingPackages = %v, want mydep from unmaterialized require", layout.MissingPackages)
		}
	})

	t.Run("explicit_donor_without_project_config_skips_dynamic_lakefile_eval", func(t *testing.T) {
		cacheRoot := t.TempDir()
		wt := t.TempDir()
		donor := t.TempDir()
		mustWriteFile(t, filepath.Join(wt, "lean-toolchain"), tcID+"\n")
		mustWriteFile(t, filepath.Join(wt, "lakefile.toml"), "name = \"app\"\n[[lean_lib]]\nname = \"App\"\n")
		mustWriteFile(t, filepath.Join(donor, "lean-toolchain"), tcID+"\n")
		mustWriteFile(t, filepath.Join(donor, "lakefile.lean"), "import Lake\nopen Lake DSL\ndef dyn := 1\npackage app\n")
		mustWriteFile(t, filepath.Join(donor, ".lake", "build", "lib", "lean", "App.olean"), "x")

		evalCalls := 0
		_, err := discoverProjectWithOptions(ctx, cacheRoot, wt, donor, discoverOptions{
			EvalHooks: &lakefile.EvalHooks{
				AcquireSlot: func(context.Context) (func(), error) {
					evalCalls++
					return nil, errors.New("unexpected dynamic lakefile eval for donor without .proof-memory.json")
				},
			},
		})
		if err != nil {
			t.Fatalf("discoverProjectWithOptions: %v", err)
		}
		if evalCalls != 0 {
			t.Fatalf("expected zero donor eval calls when .proof-memory.json is absent, got %d", evalCalls)
		}
	})
}
