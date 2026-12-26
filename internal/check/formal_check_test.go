//go:build formal

package check

import (
	"context"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/store"
	"github.com/orbitingflea/lean-fast/internal/tickets"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
	"github.com/orbitingflea/lean-fast/internal/workspace"
)

func clearCheckHostEnv(t *testing.T) {
	t.Helper()
	t.Setenv(tickets.EnvCacheDiskMiB, "")
	t.Setenv(tickets.EnvTotalRamMiB, "")
	t.Setenv(tickets.EnvMaxConcurrent, "")
	t.Setenv(tickets.EnvDynamicRamMultiplier, "")
}

// TestFormalPathAndExportBoundaries exhaustively verifies I6:
//   - validateInputs path/symlink/flag containment
//   - validateExportOleanDir & validateExportOleanDirWithLayout overlap lattice
//   - exportResolvedArtifacts zero-stub, symlink-refusal, atomic rollback, and pruneStale safety
func TestFormalPathAndExportBoundaries(t *testing.T) {
	root := t.TempDir()
	proj := filepath.Join(root, "proj")
	cacheDir := filepath.Join(root, "cache")
	sharedDeps := filepath.Join(root, "donor")
	outside := filepath.Join(root, "outside")
	for _, d := range []string{
		filepath.Join(proj, ".lake", "build", "lib", "lean"),
		filepath.Join(proj, ".lake", "packages"),
		filepath.Join(proj, ".git"),
		filepath.Join(proj, "src"),
		cacheDir,
		filepath.Join(sharedDeps, ".lake", "build", "lib", "lean"),
		filepath.Join(sharedDeps, ".git"),
		outside,
	} {
		if err := os.MkdirAll(d, 0o755); err != nil {
			t.Fatal(err)
		}
	}
	mainLean := filepath.Join(proj, "Main.lean")
	if err := os.WriteFile(mainLean, []byte("theorem t : True := trivial\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	outsideLean := filepath.Join(outside, "Escape.lean")
	if err := os.WriteFile(outsideLean, []byte("theorem e : True := trivial\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(outsideLean, filepath.Join(proj, "EscapeLink.lean")); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(filepath.Join(outside, "missing.lean"), filepath.Join(proj, "BrokenLink.lean")); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(proj, "README.txt"), []byte("hi"), 0o644); err != nil {
		t.Fatal(err)
	}
	regularFile := filepath.Join(root, "not-a-dir")
	if err := os.WriteFile(regularFile, []byte("x"), 0o644); err != nil {
		t.Fatal(err)
	}
	danglingLink := filepath.Join(root, "dangling")
	if err := os.Symlink(filepath.Join(root, "nowhere"), danglingLink); err != nil {
		t.Fatal(err)
	}
	exportSymlink := filepath.Join(root, "export-link")
	exportReal := filepath.Join(root, "export-real")
	if err := os.MkdirAll(exportReal, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(exportReal, exportSymlink); err != nil {
		t.Fatal(err)
	}

	baseCfg := abstract.Config{
		ProjectDir: abstract.DirPath(proj),
		CacheDir:   abstract.DirPath(cacheDir),
	}

	// 1. Exhaustive invalid-input rejection lattice for validateInputs.
	badInputs := []struct {
		name     string
		cfg      abstract.Config
		req      abstract.CheckRequest
		wantKind abstract.ErrorKind
	}{
		{"neg_queue_wait", abstract.Config{ProjectDir: baseCfg.ProjectDir, CacheDir: baseCfg.CacheDir, MaxQueueWait: -time.Second}, abstract.CheckRequest{CheckAll: true}, abstract.ErrInvalidInput},
		{"neg_timeout", baseCfg, abstract.CheckRequest{CheckAll: true, ModuleTimeout: -time.Second}, abstract.ErrInvalidInput},
		{"neg_ram", baseCfg, abstract.CheckRequest{CheckAll: true, MaxRamPerFileMiB: -1}, abstract.ErrInvalidInput},
		{"overflow_ram", baseCfg, abstract.CheckRequest{CheckAll: true, MaxRamPerFileMiB: abstract.MiB(maxAllowedMiB + 1)}, abstract.ErrInvalidInput},
		{"empty_proj", abstract.Config{CacheDir: baseCfg.CacheDir}, abstract.CheckRequest{CheckAll: true}, abstract.ErrInvalidInput},
		{"nul_proj", abstract.Config{ProjectDir: abstract.DirPath(proj + "\x00")}, abstract.CheckRequest{CheckAll: true}, abstract.ErrInvalidInput},
		{"nul_cache", abstract.Config{ProjectDir: baseCfg.ProjectDir, CacheDir: abstract.DirPath(cacheDir + "\x00")}, abstract.CheckRequest{CheckAll: true}, abstract.ErrInvalidInput},
		{"bad_env_empty", baseCfg, abstract.CheckRequest{CheckAll: true, ForwardEnvKeys: []string{" "}}, abstract.ErrInvalidInput},
		{"bad_env_eq", baseCfg, abstract.CheckRequest{CheckAll: true, ForwardEnvKeys: []string{"A=B"}}, abstract.ErrInvalidInput},
		{"bad_env_nul", baseCfg, abstract.CheckRequest{CheckAll: true, ForwardEnvKeys: []string{"A\x00B"}}, abstract.ErrInvalidInput},
		{"no_targets", baseCfg, abstract.CheckRequest{}, abstract.ErrInvalidInput},
		{"stdin_with_all", baseCfg, abstract.CheckRequest{CheckAll: true, StdinFile: "Main.lean"}, abstract.ErrInvalidInput},
		{"stdin_with_export", baseCfg, abstract.CheckRequest{StdinFile: "Main.lean", ExportOleanDir: abstract.DirPath(filepath.Join(root, "out"))}, abstract.ErrInvalidInput},
		{"stdin_content_no_file", baseCfg, abstract.CheckRequest{CheckAll: true, StdinContent: []byte("x")}, abstract.ErrInvalidInput},
		{"stdin_non_lean", baseCfg, abstract.CheckRequest{StdinFile: "README.txt"}, abstract.ErrInvalidInput},
		{"stdin_mismatched_target", baseCfg, abstract.CheckRequest{StdinFile: "Main.lean", Targets: []abstract.FilePath{"Other.lean"}}, abstract.ErrInvalidInput},
		{"target_dotdot_escape", baseCfg, abstract.CheckRequest{Targets: []abstract.FilePath{"../outside/Escape.lean"}}, abstract.ErrInvalidInput},
		{"target_abs_outside", baseCfg, abstract.CheckRequest{Targets: []abstract.FilePath{abstract.FilePath(outsideLean)}}, abstract.ErrInvalidInput},
		{"target_symlink_escape", baseCfg, abstract.CheckRequest{Targets: []abstract.FilePath{"EscapeLink.lean"}}, abstract.ErrInvalidInput},
		{"target_broken_symlink", baseCfg, abstract.CheckRequest{Targets: []abstract.FilePath{"BrokenLink.lean"}}, abstract.ErrInvalidInput},
		{"target_dir_with_escaping_symlink", baseCfg, abstract.CheckRequest{Targets: []abstract.FilePath{"."}}, abstract.ErrInvalidInput},
		{"target_non_lean", baseCfg, abstract.CheckRequest{Targets: []abstract.FilePath{"README.txt"}}, abstract.ErrInvalidInput},
		{"shared_deps_missing", baseCfg, abstract.CheckRequest{CheckAll: true, SharedDepsDir: abstract.DirPath(filepath.Join(root, "missing-donor"))}, abstract.ErrMissingDep},
		{"shared_deps_symlink", baseCfg, abstract.CheckRequest{CheckAll: true, SharedDepsDir: abstract.DirPath(exportSymlink)}, abstract.ErrInvalidInput},
		{"shared_deps_file", baseCfg, abstract.CheckRequest{CheckAll: true, SharedDepsDir: abstract.DirPath(regularFile)}, abstract.ErrInvalidInput},
		{"export_whitespace", baseCfg, abstract.CheckRequest{CheckAll: true, ExportOleanDir: "   "}, abstract.ErrInvalidInput},
	}
	for _, tc := range badInputs {
		if _, f := validateInputs(tc.cfg, tc.req); f == nil || f.Kind != tc.wantKind {
			t.Fatalf("I6 violation: validateInputs(%s) got fail=%+v want kind=%s", tc.name, f, tc.wantKind)
		}
	}

	// 2. Exhaustive ExportOleanDir overlap lattice.
	canonProj, _ := filepath.EvalSymlinks(proj)
	canonCache, _ := filepath.EvalSymlinks(cacheDir)
	canonDonor, _ := filepath.EvalSymlinks(sharedDeps)
	sysroot := filepath.Join(root, "toolchain")
	pkgSearch := filepath.Join(root, "pkg-search")
	donorBuild := filepath.Join(canonDonor, ".lake", "build", "lib", "lean")
	for _, d := range []string{sysroot, pkgSearch} {
		if err := os.MkdirAll(d, 0o755); err != nil {
			t.Fatal(err)
		}
	}

	forbiddenEarlyExports := []struct {
		name string
		path string
	}{
		{"project_dir", canonProj},
		{"project_parent", root},
		{"project_dot_lake", filepath.Join(canonProj, ".lake")},
		{"project_lake_build", filepath.Join(canonProj, ".lake", "build")},
		{"project_lake_lib_lean", filepath.Join(canonProj, ".lake", "build", "lib", "lean")},
		{"project_lake_packages", filepath.Join(canonProj, ".lake", "packages")},
		{"project_dot_git", filepath.Join(canonProj, ".git")},
		{"project_dot_git_child", filepath.Join(canonProj, ".git", "objects")},
		{"cache_dir", canonCache},
		{"cache_child", filepath.Join(canonCache, "sub")},
		{"shared_deps", canonDonor},
		{"shared_deps_child", filepath.Join(canonDonor, "sub")},
		{"shared_deps_lake", filepath.Join(canonDonor, ".lake", "build")},
		{"symlink_export", exportSymlink},
		{"regular_file_export", regularFile},
		{"child_of_regular_file", filepath.Join(regularFile, "child")},
		{"child_of_dangling_symlink", filepath.Join(danglingLink, "child")},
	}
	for _, tc := range forbiddenEarlyExports {
		if _, f := validateExportOleanDir(tc.path, canonProj, canonCache, canonDonor); f == nil || f.Kind != abstract.ErrInvalidInput {
			t.Fatalf("I6 violation: validateExportOleanDir accepted forbidden path %s (%q): %+v", tc.name, tc.path, f)
		}
	}

	// Layout-stage overlap checks: donor root, donor build, toolchain sysroot, package search dir, non-root src dir.
	layout := &workspace.ProjectLayout{
		ProjectRoot:        canonProj,
		DonorRoot:          canonDonor,
		DonorLocalBuildDir: workspace.ReadOnlySearchDir(donorBuild),
		Toolchain:          workspace.Toolchain{Sysroot: toolchain.SysrootDir(sysroot)},
		PackageSearchDirs:  []workspace.ReadOnlySearchDir{workspace.ReadOnlySearchDir(pkgSearch)},
		SrcDirs:            []string{filepath.Join(canonProj, "src")},
	}
	forbiddenLayoutExports := []struct {
		name string
		path string
	}{
		{"donor_root", canonDonor},
		{"donor_build", donorBuild},
		{"toolchain_sysroot", sysroot},
		{"toolchain_child", filepath.Join(sysroot, "lib")},
		{"pkg_search_dir", pkgSearch},
		{"non_root_src_dir", filepath.Join(canonProj, "src")},
		{"non_root_src_child", filepath.Join(canonProj, "src", "out")},
	}
	for _, tc := range forbiddenLayoutExports {
		if f := validateExportOleanDirWithLayout(tc.path, canonProj, layout); f == nil || f.Kind != abstract.ErrInvalidInput {
			t.Fatalf("I6 violation: validateExportOleanDirWithLayout accepted forbidden path %s (%q): %+v", tc.name, tc.path, f)
		}
	}

	// Safe clean export dir inside project (outside .lake/.git/src) must be accepted.
	safeExport := filepath.Join(canonProj, "dist-olean")
	if _, f := validateExportOleanDir(safeExport, canonProj, canonCache, canonDonor); f != nil {
		t.Fatalf("I6 violation: validateExportOleanDir rejected clean export path %q: %+v", safeExport, f)
	}
	if f := validateExportOleanDirWithLayout(safeExport, canonProj, layout); f != nil {
		t.Fatalf("I6 violation: validateExportOleanDirWithLayout rejected clean export path %q: %+v", safeExport, f)
	}

	// 3. exportResolvedArtifacts: zero-stub guarantee, symlink refusal, and pruneStale isolation.
	srcLib := filepath.Join(root, "src-lib")
	if err := os.MkdirAll(filepath.Join(srcLib, "Pkg"), 0o755); err != nil {
		t.Fatal(err)
	}
	srcBase := filepath.Join(srcLib, "Pkg", "Mod.olean")
	srcIR := filepath.Join(srcLib, "Pkg", "Mod.ir")
	if err := os.WriteFile(srcBase, []byte("CLEAN-OLEAN"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(srcIR, []byte("CLEAN-IR"), 0o644); err != nil {
		t.Fatal(err)
	}

	// Exhaustive (Unstubbed, HasStubbedTheorems) 2x2 matrix: ONLY (true, false) may export.
	for _, unstubbed := range []bool{false, true} {
		for _, hasStubs := range []bool{false, true} {
			expDir := filepath.Join(t.TempDir(), "exp")
			resolved := map[string]workspace.ResolvedModuleArtifact{
				"Pkg.Mod": {
					Module:             "Pkg.Mod",
					BaseOleanPath:      srcBase,
					OleanParts:         []string{srcBase},
					IRParts:            []string{srcIR},
					Unstubbed:          unstubbed,
					HasStubbedTheorems: hasStubs,
				},
			}
			f := exportResolvedArtifacts(context.Background(), expDir, resolved, true)
			wantOK := unstubbed && !hasStubs
			if wantOK {
				if f != nil {
					t.Fatalf("I6 violation: clean unstubbed export failed: %+v", f)
				}
				if _, err := os.Stat(filepath.Join(expDir, "Pkg", "Mod.olean")); err != nil {
					t.Fatalf("I6 violation: expected exported .olean missing: %v", err)
				}
			} else {
				if f == nil {
					t.Fatalf("I6 violation: stubbed artifact exported (unstubbed=%v hasStubs=%v)", unstubbed, hasStubs)
				}
				if _, err := os.Stat(expDir); err == nil {
					t.Fatalf("I6 violation: failed stubbed export created exportDir %q", expDir)
				}
			}
		}
	}

	// Symlinked destination subdir must abort BEFORE modifying any pre-existing artifact.
	symExpDir := filepath.Join(t.TempDir(), "sym-exp")
	if err := os.MkdirAll(symExpDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(outside, filepath.Join(symExpDir, "Pkg")); err != nil {
		t.Fatal(err)
	}
	if f := exportResolvedArtifacts(context.Background(), symExpDir, map[string]workspace.ResolvedModuleArtifact{
		"Pkg.Mod": {Module: "Pkg.Mod", BaseOleanPath: srcBase, OleanParts: []string{srcBase}, Unstubbed: true},
	}, false); f == nil {
		t.Fatalf("I6 violation: exportResolvedArtifacts traversed symlinked destination subdir")
	}
	if _, err := os.Stat(filepath.Join(outside, "Mod.olean")); err == nil {
		t.Fatalf("I6 violation: exportResolvedArtifacts wrote outside exportDir via symlink")
	}

	// pruneStale=true removes stale exported .olean while preserving unrelated non-artifact files;
	// pruneStale=false preserves other modules' .olean files.
	for _, pruneStale := range []bool{false, true} {
		expDir := filepath.Join(t.TempDir(), "prune-exp")
		if err := os.MkdirAll(filepath.Join(expDir, "Old"), 0o755); err != nil {
			t.Fatal(err)
		}
		staleOlean := filepath.Join(expDir, "Old", "Deleted.olean")
		keepNote := filepath.Join(expDir, "README.md")
		if err := os.WriteFile(staleOlean, []byte("old"), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(keepNote, []byte("keep"), 0o644); err != nil {
			t.Fatal(err)
		}
		f := exportResolvedArtifacts(context.Background(), expDir, map[string]workspace.ResolvedModuleArtifact{
			"Pkg.Mod": {Module: "Pkg.Mod", BaseOleanPath: srcBase, OleanParts: []string{srcBase}, Unstubbed: true},
		}, pruneStale)
		if f != nil {
			t.Fatalf("I6 violation: exportResolvedArtifacts(pruneStale=%v) failed: %+v", pruneStale, f)
		}
		if _, err := os.Stat(keepNote); err != nil {
			t.Fatalf("I6 violation: export deleted unrelated file %q", keepNote)
		}
		_, staleErr := os.Stat(staleOlean)
		if pruneStale && staleErr == nil {
			t.Fatalf("I6 violation: pruneStale=true left stale artifact %q", staleOlean)
		}
		if !pruneStale && staleErr != nil {
			t.Fatalf("I6 violation: pruneStale=false removed unrelated module artifact %q", staleOlean)
		}
	}

	t.Logf("I6 verified %d invalid-input cases, %d forbidden export overlaps, and export safety matrix",
		len(badInputs), len(forbiddenEarlyExports)+len(forbiddenLayoutExports))
}

// TestFormalEnvIsolation exhaustively verifies I6 environment secret filtering
// and unsafe toolchain override stripping.
func TestFormalEnvIsolation(t *testing.T) {
	secretFrags := []string{
		"ACCESS_KEY", "API_KEY", "AUTH", "BEARER", "COOKIE", "CREDENTIAL",
		"NETRC", "PASSWD", "PASSWORD", "PGPASS", "PRIVATE_KEY", "SECRET",
		"SESSION", "SIGNING", "TOKEN",
	}
	unsafeKeys := []string{
		"LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE", "LAKE_CONFIG",
		"LEAN_FAST_DONOR", "LEAN_FAST_TOTAL_RAM_MIB", "LEAN_FAST_CUSTOM",
	}

	baseEnv := []string{
		"PATH=/usr/bin",
		"HOME=/nonexistent",
		"LAKE_CACHE_DIR=/should-be-cleared",
		"APP_BUILD_MODE=ok",
	}
	for _, frag := range secretFrags {
		baseEnv = append(baseEnv, "MY_"+frag+"_VAL=s3cr3t")
		baseEnv = append(baseEnv, "my_"+strings.ToLower(frag)+"_val=s3cr3t")
	}
	for _, uk := range unsafeKeys {
		baseEnv = append(baseEnv, uk+"=/bad")
	}

	// 1. Default and statically referenced secret keys must NEVER pass SanitizeClientEnv.
	allRefs := []string{"APP_BUILD_MODE"}
	for _, frag := range secretFrags {
		allRefs = append(allRefs, "MY_"+frag+"_VAL", "my_"+strings.ToLower(frag)+"_val")
	}
	san := toolchain.SanitizeClientEnv(baseEnv, allRefs, nil)
	if san["APP_BUILD_MODE"] != "ok" {
		t.Fatalf("I6 violation: non-secret referenced key dropped")
	}
	for _, frag := range secretFrags {
		for _, k := range []string{"MY_" + frag + "_VAL", "my_" + strings.ToLower(frag) + "_val"} {
			if _, leaked := san[k]; leaked {
				t.Fatalf("I6 violation: secret env key %q leaked without explicit opt-in", k)
			}
		}
	}

	// 2. Explicit ForwardEnvKeys may opt in a secret key, while buildWorkerEnv MUST
	// always strip every unsafe toolchain key and force LAKE_CACHE_DIR="".
	clientEnv := buildClientEnv(baseEnv, append([]string{"MY_TOKEN_VAL"}, unsafeKeys...))
	if clientEnv["MY_TOKEN_VAL"] != "s3cr3t" {
		t.Fatalf("I6 violation: explicit ForwardEnvKeys opt-in was dropped")
	}
	if clientEnv["LAKE_CACHE_DIR"] != "" {
		t.Fatalf("I6 violation: buildClientEnv failed to force LAKE_CACHE_DIR=\"\"")
	}
	workerEnv := buildWorkerEnv(baseEnv, clientEnv)
	envMap := make(map[string]string, len(workerEnv))
	for _, kv := range workerEnv {
		k, v, _ := strings.Cut(kv, "=")
		envMap[k] = v
	}
	for _, uk := range unsafeKeys {
		if _, present := envMap[uk]; present {
			t.Fatalf("I6 violation: buildWorkerEnv leaked unsafe toolchain key %q", uk)
		}
	}
	if v, ok := envMap["LAKE_CACHE_DIR"]; !ok || v != "" {
		t.Fatalf("I6 violation: buildWorkerEnv must force LAKE_CACHE_DIR=\"\", got (%q, %v)", v, ok)
	}
	if !slices.IsSorted(workerEnv) {
		t.Fatalf("I6 violation: buildWorkerEnv output is not canonically sorted")
	}

	t.Logf("I6 verified %d secret key fragments and %d unsafe toolchain overrides", len(secretFrags)*2, len(unsafeKeys))
}

// TestFormalFailureGateAndDonorEligibility exhaustively verifies I7:
//   - All 512 tuples of `hasFailureGate`
//   - Full eligibility & transitive-dependency equivalence between
//     `donorMustElaborateWithTracker` and reference `donorMustElaborate`
func TestFormalFailureGateAndDonorEligibility(t *testing.T) {
	// 1. Exhaustive 2^9 = 512 truth table for hasFailureGate.
	for mask := 0; mask < 512; mask++ {
		failedWorker := mask&(1<<0) != 0
		hasErrDiag := mask&(1<<1) != 0
		hasWarnDiag := mask&(1<<2) != 0
		hasSorryDiag := mask&(1<<3) != 0
		warnCountPos := mask&(1<<4) != 0
		sorryCountPos := mask&(1<<5) != 0
		sorryDeclsPos := mask&(1<<6) != 0
		failOnWarn := mask&(1<<7) != 0
		denySorry := mask&(1<<8) != 0

		var diags []abstract.Diagnostic
		if hasErrDiag {
			diags = append(diags, abstract.Diagnostic{Severity: abstract.SeverityError, Message: "err"})
		}
		if hasWarnDiag {
			diags = append(diags, abstract.Diagnostic{Severity: abstract.SeverityWarning, Message: "warn"})
		}
		if hasSorryDiag {
			diags = append(diags, abstract.Diagnostic{Severity: abstract.SeverityInfo, IsSorry: true, Message: "sorry"})
		}
		warnCount := 0
		if warnCountPos {
			warnCount = 1
		}
		sorryCount := 0
		if sorryCountPos {
			sorryCount = 1
		}
		var sorryDecls []string
		if sorryDeclsPos {
			sorryDecls = []string{"foo"}
		}

		got := hasFailureGate(failedWorker, diags, warnCount, sorryCount, sorryDecls, failOnWarn, denySorry)
		want := failedWorker || hasErrDiag ||
			(failOnWarn && (warnCountPos || hasWarnDiag)) ||
			(denySorry && (sorryCountPos || sorryDeclsPos || hasSorryDiag))
		if got != want {
			t.Fatalf("I7 violation: hasFailureGate(mask=%09b)=%v want=%v", mask, got, want)
		}
	}

	// 2. Exhaustive donor eligibility & tracker equivalence lattice.
	// 2^11 = 2048 combinations across module/artifact/policy flags + transitive dep states.
	donorBuildDir := "/donor/.lake/build/lib/lean"
	depBase := workspace.ModuleArtifactBase(donorBuildDir, "Dep")
	modBase := workspace.ModuleArtifactBase(donorBuildDir, "Main")

	eligibilityCases := 0
	for mask := 0; mask < (1 << 11); mask++ {
		noCache := mask&(1<<0) != 0
		traceLoaded := mask&(1<<1) != 0
		remoteLoaded := mask&(1<<2) != 0
		isTarget := mask&(1<<3) != 0
		maySilentSorry := mask&(1<<4) != 0
		unstubbed := mask&(1<<5) != 0
		hasStubs := mask&(1<<6) != 0
		backendCompiled := mask&(1<<7) != 0
		failOnWarn := mask&(1<<8) != 0
		denySorry := mask&(1<<9) != 0
		needUnstubbed := mask&(1<<10) != 0

		for depMode := 0; depMode < 4; depMode++ {
			// depMode: 0=clean donor dep, 1=dep stubbed, 2=dep wrong path, 3=dep export hash mismatch.
			eligibilityCases++
			depPre := &workspace.ResolvedModuleArtifact{
				Module:          "Dep",
				BaseOleanPath:   depBase,
				OleanExportHash: "dep-exp-1",
				Unstubbed:       true,
			}
			depRes := *depPre
			switch depMode {
			case 1:
				depRes.Unstubbed = false
				depRes.HasStubbedTheorems = true
			case 2:
				depRes.BaseOleanPath = "/other/Dep.olean"
			case 3:
				depRes.OleanExportHash = "dep-exp-changed"
			}

			mainPre := &workspace.ResolvedModuleArtifact{
				Module:                  "Main",
				BaseOleanPath:           modBase,
				OleanExportHash:         "main-exp-1",
				Unstubbed:               unstubbed,
				HasStubbedTheorems:      hasStubs,
				BackendCompiled:         backendCompiled,
				DonorTraceLoaded:        traceLoaded,
				DonorRemoteCacheLoaded:  remoteLoaded,
				DonorMayHaveSilentSorry: maySilentSorry,
			}
			depPM := workspace.PlannedModule{
				Module:      "Dep",
				InitialPlan: workspace.PlanLinkDonor,
				PreResolved: depPre,
			}
			mainPM := workspace.PlannedModule{
				Module:              "Main",
				IsTarget:            isTarget,
				LocalDeps:           []string{"Dep"},
				TransitiveDeps:      []string{"Dep"},
				NeedsBackendCompile: true,
				InitialPlan:         workspace.PlanLinkDonor,
				PreResolved:         mainPre,
			}
			plan := &workspace.CheckPlan{
				NoCache: noCache,
				Layout:  &workspace.ProjectLayout{DonorLocalBuildDir: workspace.ReadOnlySearchDir(donorBuildDir)},
				Levels:  [][]workspace.PlannedModule{{depPM}, {mainPM}},
			}
			resolved := map[string]workspace.ResolvedModuleArtifact{"Dep": depRes}
			tracker := newDonorTracker(plan, 2)
			tracker.record(&depPM, depRes)

			gotTrack, artTrack := donorMustElaborateWithTracker(plan, &mainPM, resolved, tracker, failOnWarn, denySorry, needUnstubbed)
			gotRef, artRef := donorMustElaborate(plan, &mainPM, resolved, failOnWarn, denySorry, needUnstubbed)
			if gotTrack != gotRef || (artTrack == nil) != (artRef == nil) {
				t.Fatalf("I7 violation: donorTracker diverged from reference (mask=%011b depMode=%d): tracker=(%v,%v) ref=(%v,%v)",
					mask, depMode, gotTrack, artTrack != nil, gotRef, artRef != nil)
			}

			// Soundness invariants: must elaborate (cannot reuse donor) whenever any required guard fails.
			mustElab := noCache ||
				depMode != 0 ||
				!backendCompiled ||
				(!traceLoaded && (isTarget || ((failOnWarn || denySorry) && !remoteLoaded))) ||
				((denySorry || needUnstubbed) && maySilentSorry) ||
				(needUnstubbed && (!unstubbed || hasStubs))
			if gotTrack != mustElab {
				t.Fatalf("I7 violation: donor eligibility mismatch (mask=%011b depMode=%d): got=%v want=%v",
					mask, depMode, gotTrack, mustElab)
			}
		}
	}

	t.Logf("I7 verified 512 hasFailureGate tuples and %d donor-eligibility cases", eligibilityCases)
}

// TestFormalRamBudgetAndDynamicSizing exhaustively verifies I7 RAM precedence,
// fail-fast host ceiling enforcement (no silent clamping), dynamic claim floor/cap,
// and asymmetric peak RAM estimate decay / RAM-kill non-decay.
func TestFormalRamBudgetAndDynamicSizing(t *testing.T) {
	clearCheckHostEnv(t)

	// 1. Exhaustive RAM precedence and fail-fast ceiling grid.
	reqVals := []abstract.MiB{0, 128, 512, 1024}
	projVals := []int64{0, 256, 768}
	hostVals := []abstract.MiB{0, 512}
	budgetCases := 0

	for _, reqMiB := range reqVals {
		for _, projMB := range projVals {
			for _, hostMiB := range hostVals {
				budgetCases++
				root := t.TempDir()
				proj := filepath.Join(root, "proj")
				cacheDir := filepath.Join(root, "cache")
				if err := os.MkdirAll(proj, 0o755); err != nil {
					t.Fatal(err)
				}
				if err := os.MkdirAll(cacheDir, 0o755); err != nil {
					t.Fatal(err)
				}
				if projMB > 0 {
					body := []byte(`{"max_private_mb":` + itoa64(projMB) + `}`)
					if err := os.WriteFile(filepath.Join(proj, workspace.ProjectConfigFileName), body, 0o600); err != nil {
						t.Fatal(err)
					}
				}
				if hostMiB > 0 {
					body := []byte(`{"max_total_ram_mib":` + itoa64(int64(hostMiB)) + `}`)
					if err := os.WriteFile(filepath.Join(cacheDir, tickets.HostLimitsFile), body, 0o600); err != nil {
						t.Fatal(err)
					}
				}

				got, f := resolveRamBudget(cacheDir, proj, "", reqMiB, false)
				var wantClaim abstract.MiB
				switch {
				case reqMiB > 0:
					wantClaim = reqMiB
				case projMB > 0:
					wantClaim = abstract.MiB(projMB)
				case hostMiB > 0:
					wantClaim = hostMiB
				}
				wantExceed := hostMiB > 0 && wantClaim > hostMiB
				if wantExceed {
					if f == nil || f.Kind != abstract.ErrTotalRamExceeded || f.Retryable {
						t.Fatalf("I7 violation: claim %d > host %d must fail fast with non-retryable ErrTotalRamExceeded, got %+v",
							wantClaim, hostMiB, f)
					}
				} else {
					if f != nil || got.claimMiB != wantClaim {
						t.Fatalf("I7 violation: resolveRamBudget(req=%d proj=%d host=%d) got=(%d, %+v) want=%d",
							reqMiB, projMB, hostMiB, got.claimMiB, f, wantClaim)
					}
				}
			}
		}
	}

	// 2. Exhaustive computeDynamicClaimMiB grid: never exceeds fixedCap, respects floor, disabled/unsupported fallback.
	caps := []abstract.MiB{0, 128, 256, 512, 2048}
	ests := []abstract.MiB{0, 1, 64, 128, 300, 1500, 4096}
	mults := []float64{0, 1.0, 1.5, 2.0, 10.0}
	dynCases := 0
	for _, capMiB := range caps {
		for _, estMiB := range ests {
			for _, mult := range mults {
				for _, sup := range []bool{false, true} {
					dynCases++
					claim, shrunk := computeDynamicClaimMiB(capMiB, estMiB, mult, sup)
					if claim > capMiB {
						t.Fatalf("I7 violation: dynamic claim %d exceeded fixedCap %d (est=%d mult=%v sup=%v)",
							claim, capMiB, estMiB, mult, sup)
					}
					if (!sup || mult <= 0 || capMiB <= 0 || estMiB <= 0) && (claim != capMiB || shrunk) {
						t.Fatalf("I7 violation: disabled/unestimated dynamic sizing returned (%d, %v) want (%d, false)",
							claim, shrunk, capMiB)
					}
					if shrunk && (claim >= capMiB || claim < dynamicRamFloorMiB) {
						t.Fatalf("I7 violation: shrunk dynamic claim %d violated [%d, %d)", claim, dynamicRamFloorMiB, capMiB)
					}
				}
			}
		}
	}

	// 3. Asymmetric decay and RAM-kill non-decay persistence in store.
	for prev := abstract.MiB(1); prev <= 512; prev += 17 {
		for _, sample := range []abstract.MiB{1, prev / 2, prev, prev + 100} {
			next := nextRamEstimate(prev, sample)
			if sample > prev && next != sample {
				t.Fatalf("I7 violation: nextRamEstimate(%d, %d)=%d must rise immediately to sample", prev, sample, next)
			}
			if sample < prev && prev > 1 && (next >= prev || next < sample) {
				t.Fatalf("I7 violation: nextRamEstimate(%d, %d)=%d must decay strictly below prev and >= sample", prev, sample, next)
			}
		}
	}

	st, err := store.Open(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	defer st.Close()
	ctx := context.Background()
	key := ramHistoryKeyPrefix + "repo/Main.lean"
	if !recordModuleRamEstimate(ctx, st, key, 1000, true) {
		t.Fatalf("I7 violation: initial recordModuleRamEstimate failed")
	}
	// RAM-killed incomplete run (allowDecay=false) with lower peak MUST NOT lower prior 1000 MiB estimate.
	if recordModuleRamEstimate(ctx, st, key, 400, false) {
		t.Fatalf("I7 violation: RAM-killed lower peak unexpectedly updated higher estimate")
	}
	if est, ok := loadModuleRamEstimate(ctx, st, key); !ok || est != 1000 {
		t.Fatalf("I7 violation: RAM-killed lower peak decayed estimate to (%d, %v)", est, ok)
	}
	// RAM-killed higher peak MUST raise the estimate.
	if !recordModuleRamEstimate(ctx, st, key, 1400, false) {
		t.Fatalf("I7 violation: RAM-killed higher peak failed to raise estimate")
	}
	if est, ok := loadModuleRamEstimate(ctx, st, key); !ok || est != 1400 {
		t.Fatalf("I7 violation: expected raised estimate 1400, got (%d, %v)", est, ok)
	}

	t.Logf("I7 verified %d RAM budget combinations and %d dynamic-sizing grid points", budgetCases, dynCases)
}

func itoa64(v int64) string {
	if v == 0 {
		return "0"
	}
	var buf [24]byte
	i := len(buf)
	neg := v < 0
	u := uint64(v)
	if neg {
		u = uint64(-v)
	}
	for u > 0 {
		i--
		buf[i] = byte('0' + u%10)
		u /= 10
	}
	if neg {
		i--
		buf[i] = '-'
	}
	return string(buf[i:])
}
