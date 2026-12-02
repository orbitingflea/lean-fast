package workspace

import (
	"context"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

func TestFindLakeProjectRootPrefersLeanOverToml(t *testing.T) {
	tcID := installedTestToolchainID(t)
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
	tcID := installedTestToolchainID(t)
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

func TestRecursiveExternalEnvAndToolchainBinStamps(t *testing.T) {
	tcID := installedTestToolchainID(t)
	ctx := context.Background()

	t.Run("nested_external_olean_change_invalidates_digest", func(t *testing.T) {
		cacheRoot := t.TempDir()
		proj := t.TempDir()
		mustWriteFile(t, filepath.Join(proj, "lean-toolchain"), tcID+"\n")
		mustWriteFile(t, filepath.Join(proj, "lakefile.toml"), "name = \"app\"\n[[lean_lib]]\nname = \"App\"\n")
		mustWriteFile(t, filepath.Join(proj, "lake-manifest.json"), `{
			"version": "1.3.0",
			"packagesDir": ".lake/packages",
			"packages": [{"name": "dep", "type": "git", "rev": "abc123"}]
		}`)
		leaf := filepath.Join(proj, ".lake", "packages", "dep", ".lake", "build", "lib", "lean", "Dep", "Sub", "Leaf.olean")
		mustWriteFile(t, leaf, "v1")
		mustWriteFile(t, filepath.Join(proj, "App.lean"), "import Dep.Sub.Leaf\ndef x : Nat := 1\n")

		p1, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{WorktreeDir: proj, Targets: []string{"App.lean"}})
		if err != nil {
			t.Fatalf("PlanCheck 1: %v", err)
		}
		mustWriteFile(t, leaf, "v2-updated-length")
		future := time.Now().Add(2 * time.Second)
		if err := os.Chtimes(leaf, future, future); err != nil {
			t.Fatal(err)
		}
		p2, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{WorktreeDir: proj, Targets: []string{"App.lean"}})
		if err != nil {
			t.Fatalf("PlanCheck 2: %v", err)
		}
		if p1.Levels[0][0].ExternalEnvDigest == p2.Levels[0][0].ExternalEnvDigest {
			t.Fatal("expected per-module ExternalEnvDigest to change when imported nested external .olean changes")
		}
	})

	t.Run("toolchain_binary_and_nested_olean_affect_digest", func(t *testing.T) {
		fakeElan := t.TempDir()
		mockID := "leanprover/lean4:v4.99.0-mock"
		sys := filepath.Join(fakeElan, "toolchains", toolchain.SanitizeToolchainID(mockID))
		mustWriteFile(t, filepath.Join(sys, "bin", "lean"), "lean-v1")
		mustWriteFile(t, filepath.Join(sys, "bin", "leanc"), "leanc-v1")
		mustWriteFile(t, filepath.Join(sys, "bin", "lake"), "lake-v1")
		for _, b := range []string{"lean", "leanc", "lake"} {
			if err := os.Chmod(filepath.Join(sys, "bin", b), 0o755); err != nil {
				t.Fatal(err)
			}
		}
		mustWriteFile(t, filepath.Join(sys, "lib", "lean", "Init.olean"), "init-v1")
		nested := filepath.Join(sys, "lib", "lean", "Lean", "Elab.olean")
		mustWriteFile(t, nested, "elab-v1")

		t.Setenv("ELAN_HOME", fakeElan)
		env := toolchain.SanitizeClientEnv(os.Environ(), nil, nil)
		proj := t.TempDir()
		mustWriteFile(t, filepath.Join(proj, "lean-toolchain"), mockID+"\n")

		tc1, err := toolchain.Resolve(ctx, proj, toolchain.ResolveOptions{ClientEnv: env})
		if err != nil {
			t.Fatalf("ResolveToolchain 1: %v", err)
		}

		mustWriteFile(t, filepath.Join(sys, "bin", "lean"), "lean-v2-changed")
		tc2, err := toolchain.Resolve(ctx, proj, toolchain.ResolveOptions{ClientEnv: env})
		if err != nil {
			t.Fatalf("ResolveToolchain 2: %v", err)
		}
		if tc1.Digest == tc2.Digest {
			t.Fatal("expected Toolchain.Digest to change when bin/lean changes")
		}

		mustWriteFile(t, nested, "elab-v2-changed")
		tc3, err := toolchain.Resolve(ctx, proj, toolchain.ResolveOptions{ClientEnv: env})
		if err != nil {
			t.Fatalf("ResolveToolchain 3: %v", err)
		}
		if tc2.Digest == tc3.Digest {
			t.Fatal("expected Toolchain.Digest to change when nested sysroot .olean changes")
		}
	})
}

func TestDonorMissingToolchainRejectedAndBuildTypeFlags(t *testing.T) {
	tcID := installedTestToolchainID(t)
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
			for _, o := range layout.semanticOptsForFile(file) {
				if o.Name == "debugAssertions" && o.Value == true {
					return true
				}
			}
			return false
		}
		if !hasDbg(filepath.Join(layout.ProjectRoot, "DbgLib.lean")) {
			t.Fatalf("expected debugAssertions=true for DbgLib, got %v", layout.semanticOptsForFile(filepath.Join(layout.ProjectRoot, "DbgLib.lean")))
		}
		if hasDbg(filepath.Join(layout.ProjectRoot, "RelLib.lean")) {
			t.Fatalf("did not expect debugAssertions=true for RelLib, got %v", layout.semanticOptsForFile(filepath.Join(layout.ProjectRoot, "RelLib.lean")))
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
}

func TestEnvSanitizeAllowlistAndNoSecrets(t *testing.T) {
	environ := []string{
		"PATH=/usr/bin:/bin",
		"HOME=/tmp/alice-home",
		"ELAN_HOME=/opt/elan",
		"ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0-rc2",
		"LAKE_NO_CACHE=1",
		"LEAN_NUM_THREADS=4",
		"AWS_SECRET_ACCESS_KEY=topsecret",
		"GITHUB_TOKEN=ghp_deadbeef",
		"API_PASSWORD=pw",
		"UNREFERENCED_VAR=hidden",
		"TRACKED_VAR=yes",
		"TRACKED_TOKEN=stillblocked",
		"EXPLICIT_PASS_TOKEN=explicit_ok",
	}
	got := toolchain.SanitizeClientEnv(environ, []string{"TRACKED_VAR", "TRACKED_TOKEN"}, []string{"EXPLICIT_PASS_TOKEN"})
	for _, want := range []string{"PATH", "HOME", "ELAN_HOME", "ELAN_TOOLCHAIN", "LAKE_NO_CACHE", "LEAN_NUM_THREADS", "TRACKED_VAR", "EXPLICIT_PASS_TOKEN"} {
		if _, ok := got[want]; !ok {
			t.Fatalf("expected sanitized env to contain %q, got %v", want, got)
		}
	}
	for _, forbid := range []string{"AWS_SECRET_ACCESS_KEY", "GITHUB_TOKEN", "API_PASSWORD", "UNREFERENCED_VAR", "TRACKED_TOKEN"} {
		if _, ok := got[forbid]; ok {
			t.Fatalf("expected sanitized env to omit %q, got %v", forbid, got)
		}
	}
}

func TestDynamicLakefileEvalAlwaysEnabled(t *testing.T) {
	if testing.Short() {
		t.Skip("skipping live Lean subprocess test in -short mode")
	}
	tcID := installedTestToolchainID(t)
	ctx := context.Background()
	cacheRoot := t.TempDir()
	proj := t.TempDir()

	mustWriteFile(t, filepath.Join(proj, "lean-toolchain"), tcID+"\n")
	mustWriteFile(t, filepath.Join(proj, "lakefile.lean"), `import Lake
open Lake DSL

def dynBuildType : BuildType := if 2 + 2 == 4 then .debug else .release

package dynpkg where
  buildType := dynBuildType

@[default_target]
lean_lib DynLib where
  roots := #[`+"`DynLib"+`]
`)
	mustWriteFile(t, filepath.Join(proj, "DynLib.lean"), "def ok : Nat := 1\n")

	layout, err := discoverProject(ctx, cacheRoot, proj, "")
	if err != nil {
		t.Fatalf("DiscoverProject on dynamic lakefile.lean: %v", err)
	}
	if layout.PackageName != "dynpkg" {
		t.Fatalf("PackageName = %q, want dynpkg", layout.PackageName)
	}
	var hasDbg bool
	for _, o := range layout.semanticOptsForFile(filepath.Join(layout.ProjectRoot, "DynLib.lean")) {
		if o.Name == "debugAssertions" && o.Value == true {
			hasDbg = true
		}
	}
	if !hasDbg {
		t.Fatalf("expected debugAssertions=true from evaluated dynamic buildType, got %v", layout.semanticOptsForFile(filepath.Join(layout.ProjectRoot, "DynLib.lean")))
	}
	if _, statErr := os.Stat(filepath.Join(proj, ".lake")); !os.IsNotExist(statErr) {
		t.Fatalf("lakefile eval must not create .lake in project root, statErr=%v", statErr)
	}
}
