package check

import (
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/store"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
	"github.com/orbitingflea/lean-fast/internal/worker"
	"github.com/orbitingflea/lean-fast/internal/workspace"
)

const testLeanToolchainID = "leanprover/lean4:v4.36.0"

var (
	sharedWorkerOnce     sync.Once
	sharedWorkerCacheDir string
	sharedWorkerBin      string
	sharedWorkerTC       toolchain.Toolchain
	sharedWorkerErr      error
)

func cleanupSharedRealLeanWorker() {
	if sharedWorkerCacheDir != "" {
		_ = os.RemoveAll(sharedWorkerCacheDir)
	}
}

func ensureSharedRealLeanWorker(t *testing.T) (toolchain.Toolchain, string) {
	t.Helper()
	_, tc := requireRealLeanToolchain(t)
	sharedWorkerOnce.Do(func() {
		sharedWorkerTC = tc
		cacheDir, err := os.MkdirTemp("", "lean-fast-check-shared-worker-*")
		if err != nil {
			sharedWorkerErr = err
			return
		}
		sharedWorkerCacheDir = cacheDir
		projDir, err := os.MkdirTemp("", "lean-fast-check-shared-proj-*")
		if err != nil {
			sharedWorkerErr = err
			return
		}
		defer func() { _ = os.RemoveAll(projDir) }()
		if err := os.MkdirAll(filepath.Join(projDir, "Sample"), 0o755); err != nil {
			sharedWorkerErr = err
			return
		}
		for rel, content := range map[string]string{
			"lean-toolchain":   testLeanToolchainID + "\n",
			"lakefile.toml":    "name = \"sample\"\ndefaultTargets = [\"Sample\"]\n\n[[lean_lib]]\nname = \"Sample\"\n",
			"Sample/Warm.lean": "def warmWorker : Nat := 1\n",
		} {
			if err := os.WriteFile(filepath.Join(projDir, filepath.FromSlash(rel)), []byte(content), 0o644); err != nil {
				sharedWorkerErr = err
				return
			}
		}
		ctx, cancel := context.WithTimeout(context.Background(), 5*time.Minute)
		defer cancel()
		res := Check(ctx, abstract.Config{
			ProjectDir: abstract.DirPath(projDir),
			CacheDir:   abstract.DirPath(cacheDir),
		}, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/Warm.lean"},
			SkipReverseDeps: true,
		})
		if !res.Passed || res.Failure != nil {
			sharedWorkerErr = fmt.Errorf("shared worker cold auto-build check failed: %+v", res)
			return
		}
		bin, err := worker.EnsureWorkerBinary(ctx, cacheDir, tc)
		if err != nil {
			sharedWorkerErr = err
			return
		}
		sharedWorkerBin = bin
	})
	if sharedWorkerErr != nil {
		t.Fatalf("shared real Lean worker setup: %v", sharedWorkerErr)
	}
	return sharedWorkerTC, sharedWorkerBin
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

func requireRealLeanToolchain(t *testing.T) (string, toolchain.Toolchain) {
	t.Helper()
	if testing.Short() {
		t.Skip("skipping real Lean v4.36.0 integration test under -short")
	}
	probeDir := t.TempDir()
	if err := os.WriteFile(filepath.Join(probeDir, "lean-toolchain"), []byte(testLeanToolchainID+"\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
	defer cancel()
	tc, err := toolchain.Resolve(ctx, probeDir, toolchain.ResolveOptions{})
	if err != nil {
		skipWithoutLean(t, "toolchain %s not installed: %v", testLeanToolchainID, err)
	}
	if _, err := os.Stat(tc.Sysroot.BinLean()); err != nil {
		skipWithoutLean(t, "lean binary missing in %s: %v", tc.Sysroot, err)
	}
	return probeDir, tc
}

func makeRealLeanProject(t *testing.T, name string, files map[string]string) string {
	t.Helper()
	dir := filepath.Join(t.TempDir(), name)
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "lean-toolchain"), []byte(testLeanToolchainID+"\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if _, ok := files["lakefile.toml"]; !ok {
		if _, ok2 := files["lakefile.lean"]; !ok2 {
			toml := "name = \"sample\"\ndefaultTargets = [\"Sample\"]\n\n[[lean_lib]]\nname = \"Sample\"\n"
			if err := os.WriteFile(filepath.Join(dir, "lakefile.toml"), []byte(toml), 0o644); err != nil {
				t.Fatal(err)
			}
		}
	}
	for rel, content := range files {
		p := filepath.Join(dir, filepath.FromSlash(rel))
		if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(p, []byte(content), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

func findModuleResult(t *testing.T, res abstract.CheckResult, mod abstract.ModuleName) abstract.ModuleResult {
	t.Helper()
	for _, m := range res.Modules {
		if m.Module == mod {
			return m
		}
	}
	t.Fatalf("module %q not found in results: %+v", mod, res.Modules)
	return abstract.ModuleResult{}
}

func runGit(t *testing.T, dir string, args ...string) {
	t.Helper()
	cmd := exec.Command("git", append([]string{"-C", dir}, args...)...)
	cmd.Env = append(os.Environ(),
		"GIT_AUTHOR_NAME=Test",
		"GIT_AUTHOR_EMAIL=test@example.com",
		"GIT_COMMITTER_NAME=Test",
		"GIT_COMMITTER_EMAIL=test@example.com",
	)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("git %v in %s failed: %v\n%s", args, dir, err, string(out))
	}
}

func countLiveWorkerProcesses(t *testing.T, binPath string) int {
	t.Helper()
	if runtime.GOOS != "linux" || binPath == "" {
		return 0
	}
	ents, err := os.ReadDir("/proc")
	if err != nil {
		return 0
	}
	canonBin, err := filepath.EvalSymlinks(binPath)
	if err != nil {
		canonBin = filepath.Clean(binPath)
	}
	count := 0
	for _, ent := range ents {
		if !ent.IsDir() {
			continue
		}
		pid := ent.Name()
		if pid == "" || pid[0] < '0' || pid[0] > '9' {
			continue
		}
		exe, eErr := os.Readlink(filepath.Join("/proc", pid, "exe"))
		if eErr != nil {
			continue
		}
		if filepath.Clean(exe) == canonBin {
			count++
		}
	}
	return count
}

func TestRealLeanEndToEnd(t *testing.T) {
	tc, workerBin := ensureSharedRealLeanWorker(t)

	t.Run("cold_and_warm_cache_hit_and_readonly_project", func(t *testing.T) {
		buildCache := filepath.Join(t.TempDir(), "cache")
		proj := makeRealLeanProject(t, "autobuild", map[string]string{
			"Sample/Dep.lean":  "def answer : Nat := 42\n",
			"Sample/Main.lean": "import Sample.Dep\n#check answer\ntheorem ok : answer = 42 := rfl\n",
		})
		snapBefore := snapshotTree(t, proj)
		if err := os.Chmod(filepath.Join(proj, "Sample"), 0o555); err != nil {
			t.Fatal(err)
		}
		if err := os.Chmod(proj, 0o555); err != nil {
			t.Fatal(err)
		}
		defer func() {
			_ = os.Chmod(proj, 0o755)
			_ = os.Chmod(filepath.Join(proj, "Sample"), 0o755)
		}()

		cfg := abstract.Config{ProjectDir: abstract.DirPath(proj), CacheDir: abstract.DirPath(buildCache)}
		ctx, cancel := context.WithTimeout(context.Background(), 3*time.Minute)
		defer cancel()

		r1 := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/Main.lean"},
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !r1.Passed || r1.Failure != nil {
			t.Fatalf("cold check failed: %+v", r1)
		}
		dep1 := findModuleResult(t, r1, "Sample.Dep")
		main1 := findModuleResult(t, r1, "Sample.Main")
		if dep1.ModuleCacheHit || main1.ModuleCacheHit {
			t.Fatalf("expected cold miss, got dep.hit=%v main.hit=%v", dep1.ModuleCacheHit, main1.ModuleCacheHit)
		}
		if runtime.GOOS == "linux" && main1.PeakRamMiB <= 0 {
			t.Fatalf("expected positive PeakRamMiB on Linux, got %d", main1.PeakRamMiB)
		}
		sawInfo := false
		for _, d := range main1.Diagnostics {
			if d.Severity == abstract.SeverityInfo && strings.Contains(d.Message, "answer") {
				sawInfo = true
			}
		}
		if !sawInfo {
			t.Fatalf("expected info diagnostic from #check answer, got %+v", main1.Diagnostics)
		}

		r2 := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/Main.lean"},
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !r2.Passed || r2.Failure != nil {
			t.Fatalf("warm check failed: %+v", r2)
		}
		dep2 := findModuleResult(t, r2, "Sample.Dep")
		main2 := findModuleResult(t, r2, "Sample.Main")
		if !dep2.ModuleCacheHit || !main2.ModuleCacheHit {
			t.Fatalf("expected warm CAS hits, got dep=%v main=%v", dep2.ModuleCacheHit, main2.ModuleCacheHit)
		}
		if len(main2.Diagnostics) == 0 {
			t.Fatalf("expected rehydrated #check diagnostic on warm hit")
		}

		stats, sErr := store.StatsOffline(ctx, buildCache)
		if sErr != nil {
			t.Fatalf("StatsOffline: %v", sErr)
		}
		if stats.CachedModules < 2 || stats.CachedFileStamps < 2 {
			t.Fatalf("expected cached modules & file_stamps >= 2, got %+v", stats)
		}

		_ = os.Chmod(proj, 0o755)
		_ = os.Chmod(filepath.Join(proj, "Sample"), 0o755)
		if got := snapshotTree(t, proj); got != snapBefore {
			t.Fatalf("ProjectDir mutated!\nbefore:\n%s\nafter:\n%s", snapBefore, got)
		}
		if live := countLiveWorkerProcesses(t, workerBin); live != 0 {
			t.Fatalf("expected 0 leaked worker processes, got %d", live)
		}
	})

	t.Run("multi_theorem_edit_reuses_unchanged_proofs", func(t *testing.T) {
		fileV1 := strings.Join([]string{
			"def helper (n : Nat) : Nat := n + 1",
			"theorem thm_one (n : Nat) : helper n = n + 1 := rfl",
			"theorem thm_two (a b : Nat) : a + b = b + a := Nat.add_comm a b",
			"theorem thm_three (x : Nat) : x + 0 = x := by simp",
			"",
		}, "\n")
		fileV2 := strings.Join([]string{
			"def helper (n : Nat) : Nat := n + 1",
			"theorem thm_one (n : Nat) : helper n = n + 1 := rfl",
			"theorem thm_two (a b : Nat) : a + b = b + a := Nat.add_comm a b",
			"theorem thm_three (x : Nat) : x + 0 = x := by exact Nat.add_zero x",
			"",
		}, "\n")
		proj := makeRealLeanProject(t, "proof-reuse", map[string]string{
			"Sample/Proofs.lean": fileV1,
		})
		cacheDir := filepath.Join(t.TempDir(), "cache")
		cfg := abstract.Config{ProjectDir: abstract.DirPath(proj), CacheDir: abstract.DirPath(cacheDir)}
		ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
		defer cancel()

		r1 := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/Proofs.lean"},
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !r1.Passed || r1.Failure != nil {
			t.Fatalf("v1 check failed: %+v", r1)
		}
		m1 := findModuleResult(t, r1, "Sample.Proofs")
		if m1.TheoremsTotal < 3 {
			t.Fatalf("expected TheoremsTotal >= 3, got %+v", m1)
		}

		if err := os.WriteFile(filepath.Join(proj, "Sample", "Proofs.lean"), []byte(fileV2), 0o644); err != nil {
			t.Fatal(err)
		}
		r2 := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/Proofs.lean"},
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !r2.Passed || r2.Failure != nil {
			t.Fatalf("v2 check failed: %+v", r2)
		}
		m2 := findModuleResult(t, r2, "Sample.Proofs")
		if m2.ModuleCacheHit {
			t.Fatalf("expected module cache miss after editing thm_three")
		}
		if m2.TheoremsReused <= 0 || m2.TheoremsTotal < m2.TheoremsReused {
			t.Fatalf("expected TheoremsReused > 0 and <= TheoremsTotal, got total=%d reused=%d",
				m2.TheoremsTotal, m2.TheoremsReused)
		}
	})

	t.Run("deny_sorry_and_fail_on_warning_cold_and_cached", func(t *testing.T) {
		proj := makeRealLeanProject(t, "gates", map[string]string{
			"Sample/Sorry.lean": "theorem s : True := by sorry\n",
			"Sample/Warn.lean":  "def unusedArg (unused : Nat) : Nat := 1\n",
			"Sample/Bad.lean":   "def bad : Nat := \"oops\"\n",
		})
		cacheDir := filepath.Join(t.TempDir(), "cache")
		cfg := abstract.Config{ProjectDir: abstract.DirPath(proj), CacheDir: abstract.DirPath(cacheDir)}
		ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
		defer cancel()

		// Sorry passes when DenySorry is false; caches cleanly.
		rPass := Check(ctx, cfg, abstract.CheckRequest{
			Targets: []abstract.FilePath{"Sample/Sorry.lean"}, SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !rPass.Passed {
			t.Fatalf("expected sorry to pass when DenySorry=false, got %+v", rPass)
		}
		// Warm hit MUST fail when DenySorry is true.
		rDeny := Check(ctx, cfg, abstract.CheckRequest{
			Targets: []abstract.FilePath{"Sample/Sorry.lean"}, DenySorry: true, SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if rDeny.Passed || rDeny.Failure != nil || !rDeny.Modules[0].ModuleCacheHit {
			t.Fatalf("expected cached DenySorry failure, got %+v", rDeny)
		}
		sawSorry := false
		for _, d := range rDeny.Modules[0].Diagnostics {
			if d.IsSorry {
				sawSorry = true
			}
		}
		if !sawSorry {
			t.Fatalf("expected IsSorry diagnostic, got %+v", rDeny.Modules[0].Diagnostics)
		}

		// Warning passes when FailOnWarning is false; fails on warm hit when true.
		rWPass := Check(ctx, cfg, abstract.CheckRequest{
			Targets: []abstract.FilePath{"Sample/Warn.lean"}, SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !rWPass.Passed {
			t.Fatalf("expected warning to pass when FailOnWarning=false, got %+v", rWPass)
		}
		rWFail := Check(ctx, cfg, abstract.CheckRequest{
			Targets: []abstract.FilePath{"Sample/Warn.lean"}, FailOnWarning: true, SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if rWFail.Passed || rWFail.Failure != nil || !rWFail.Modules[0].ModuleCacheHit {
			t.Fatalf("expected cached FailOnWarning failure, got %+v", rWFail)
		}

		// Cold type error returns Passed=false, Failure=nil, SeverityError diag.
		rBad := Check(ctx, cfg, abstract.CheckRequest{
			Targets: []abstract.FilePath{"Sample/Bad.lean"}, SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if rBad.Passed || rBad.Failure != nil || len(rBad.Modules) != 1 || rBad.Modules[0].Passed {
			t.Fatalf("expected ordinary Lean error failure, got %+v", rBad)
		}
		sawErr := false
		for _, d := range rBad.Modules[0].Diagnostics {
			if d.Severity == abstract.SeverityError {
				sawErr = true
			}
		}
		if !sawErr {
			t.Fatalf("expected error diagnostic for type mismatch, got %+v", rBad.Modules[0].Diagnostics)
		}
	})

	t.Run("reverse_dep_ripple", func(t *testing.T) {
		proj := makeRealLeanProject(t, "ripple", map[string]string{
			"Sample/Dep.lean":  "module\n@[expose] public def val : Nat := 1\npublic theorem base : val = 1 := by rfl\n",
			"Sample/User.lean": "module\nimport Sample.Dep\npublic def useVal : Nat := val + 1\n",
		})
		cacheDir := filepath.Join(t.TempDir(), "cache")
		cfg := abstract.Config{ProjectDir: abstract.DirPath(proj), CacheDir: abstract.DirPath(cacheDir)}
		ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
		defer cancel()

		rInit := Check(ctx, cfg, abstract.CheckRequest{CheckAll: true}, withWorkerBinary(workerBin))
		if !rInit.Passed || len(rInit.Modules) != 2 {
			t.Fatalf("initial CheckAll failed: %+v", rInit)
		}

		depPath := filepath.Join(proj, "Sample", "Dep.lean")
		if err := os.WriteFile(depPath, []byte("module\n@[expose] public def val : Nat := 1\npublic theorem base : val = 1 := by exact Eq.refl 1\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		rNoRipple := Check(ctx, cfg, abstract.CheckRequest{
			Targets: []abstract.FilePath{"Sample/Dep.lean"},
		}, withWorkerBinary(workerBin))
		if !rNoRipple.Passed || len(rNoRipple.Modules) != 1 || rNoRipple.Modules[0].Module != "Sample.Dep" {
			t.Fatalf("expected proof-only edit not to ripple to User, got %+v", rNoRipple.Modules)
		}
		if rNoRipple.Modules[0].ModuleCacheHit {
			t.Fatalf("expected Sample.Dep to re-elaborate after proof edit")
		}

		if err := os.WriteFile(depPath, []byte("module\n@[expose] public def val : Bool := true\npublic theorem base : val = true := rfl\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		rRipple := Check(ctx, cfg, abstract.CheckRequest{
			Targets: []abstract.FilePath{"Sample/Dep.lean"},
		}, withWorkerBinary(workerBin))
		if rRipple.Passed {
			t.Fatalf("expected ripple to fail Sample.User after breaking val type, got %+v", rRipple)
		}
		uRes := findModuleResult(t, rRipple, "Sample.User")
		if uRes.Passed {
			t.Fatalf("expected Sample.User failure diagnostic, got %+v", uRes)
		}
	})

	t.Run("linked_git_worktree_readonly_primary_and_shared_deps", func(t *testing.T) {
		if _, err := exec.LookPath("git"); err != nil {
			t.Skip("git not installed")
		}
		primary := makeRealLeanProject(t, "primary", map[string]string{
			"Sample/Base.lean": "def shared : Nat := 100\n",
			"Sample/App.lean":  "import Sample.Base\ntheorem ok : shared = 100 := rfl\n",
		})
		runGit(t, primary, "init", "-q")
		runGit(t, primary, "add", ".")
		runGit(t, primary, "commit", "-q", "-m", "init")

		wtDir := filepath.Join(t.TempDir(), "wt")
		runGit(t, primary, "worktree", "add", "-q", "-b", "wt-branch", wtDir)
		defer func() {
			_ = os.Chmod(primary, 0o755)
			_ = os.Chmod(filepath.Join(primary, "Sample"), 0o755)
		}()

		primarySnap := snapshotTree(t, primary)
		// Note: primary remains untouched when checking wtDir via auto-detected commondir and explicit SharedDepsDir.
		if err := os.Chmod(filepath.Join(primary, "Sample"), 0o555); err != nil {
			t.Fatal(err)
		}
		cacheDir := filepath.Join(t.TempDir(), "cache")
		ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
		defer cancel()

		res := Check(ctx,
			abstract.Config{ProjectDir: abstract.DirPath(wtDir), CacheDir: abstract.DirPath(cacheDir)},
			abstract.CheckRequest{
				Targets:         []abstract.FilePath{"Sample/App.lean"},
				SharedDepsDir:   abstract.DirPath(primary),
				SkipReverseDeps: true,
			},
			withWorkerBinary(workerBin),
		)
		if !res.Passed || res.Failure != nil {
			t.Fatalf("worktree check with SharedDepsDir failed: %+v", res)
		}
		_ = os.Chmod(filepath.Join(primary, "Sample"), 0o755)
		if after := snapshotTree(t, primary); after != primarySnap {
			t.Fatalf("primary checkout mutated!\nbefore:\n%s\nafter:\n%s", primarySnap, after)
		}
	})

	t.Run("dynamic_lakefile_eval_hooks", func(t *testing.T) {
		lakeLean := strings.Join([]string{
			"import Lake",
			"open Lake DSL",
			"package sample",
			"meta if get_config? unused |>.isSome then",
			"  lean_lib Extra",
			"else",
			"  @[default_target] lean_lib Sample",
			"",
		}, "\n")
		proj := makeRealLeanProject(t, "dynlake", map[string]string{
			"lakefile.lean":   lakeLean,
			"Sample/Dyn.lean": "def dyn : Nat := 9\ntheorem dyn_ok : dyn = 9 := rfl\n",
		})
		cacheDir := filepath.Join(t.TempDir(), "cache")
		ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
		defer cancel()
		res := Check(ctx,
			abstract.Config{ProjectDir: abstract.DirPath(proj), CacheDir: abstract.DirPath(cacheDir)},
			abstract.CheckRequest{Targets: []abstract.FilePath{"Sample/Dyn.lean"}, SkipReverseDeps: true},
			withWorkerBinary(workerBin),
		)
		if !res.Passed || res.Failure != nil || len(res.Modules) != 1 {
			t.Fatalf("dynamic lakefile check failed: %+v", res)
		}
	})

	t.Run("no_stale_sorry_cache_after_fixing_private_helper", func(t *testing.T) {
		brokenSrc := strings.Join([]string{
			"def pre_anchor : Nat := 1",
			"theorem first_ok : True := trivial",
			"private theorem helper_err (n : Nat) : n + 0 = n := by unknown_tactic_typo",
			"private theorem helper_sorry (n : Nat) : 0 + n = n := by sorry",
			"theorem downstream_after_err (n : Nat) : n + 0 = n := by",
			"  exact helper_err n",
			"theorem downstream_after_sorry (n : Nat) : 0 + n = n := by",
			"  exact helper_sorry n",
			"theorem downstream_own_sorry : 1 = 1 := by sorry",
			"theorem clean_after_err : 3 = 3 := by decide",
			"",
		}, "\n")
		proj := makeRealLeanProject(t, "stale-sorry", map[string]string{
			"Sample/Proofs.lean": brokenSrc,
		})
		cacheDir := filepath.Join(t.TempDir(), "cache")
		cfg := abstract.Config{ProjectDir: abstract.DirPath(proj), CacheDir: abstract.DirPath(cacheDir)}
		ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
		defer cancel()

		r1 := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/Proofs.lean"},
			DenySorry:       true,
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if r1.Passed || r1.Failure != nil {
			t.Fatalf("expected broken helper run to fail verification cleanly, got %+v", r1)
		}

		fixedSrc := strings.Join([]string{
			"def pre_anchor : Nat := 1",
			"theorem first_ok : True := trivial",
			"private theorem helper_err (n : Nat) : n + 0 = n := by omega",
			"private theorem helper_sorry (n : Nat) : 0 + n = n := by omega",
			"theorem downstream_after_err (n : Nat) : n + 0 = n := by",
			"  exact helper_err n",
			"theorem downstream_after_sorry (n : Nat) : 0 + n = n := by",
			"  exact helper_sorry n",
			"theorem downstream_own_sorry : 1 = 1 := by decide",
			"theorem clean_after_err : 3 = 3 := by decide",
			"",
		}, "\n")
		targetPath := filepath.Join(proj, "Sample", "Proofs.lean")
		time.Sleep(15 * time.Millisecond)
		if err := os.WriteFile(targetPath, []byte(fixedSrc), 0o644); err != nil {
			t.Fatal(err)
		}
		r2 := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/Proofs.lean"},
			DenySorry:       true,
			FailOnWarning:   true,
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !r2.Passed || r2.Failure != nil {
			t.Fatalf("fixed file must pass DenySorry+FailOnWarning without stale sorry cache: %+v", r2)
		}
		m2 := findModuleResult(t, r2, "Sample.Proofs")
		for _, d := range m2.Diagnostics {
			if d.IsSorry {
				t.Fatalf("unexpected stale sorry diagnostic after fixing helper: %+v", d)
			}
		}
		if m2.TheoremsReused != 1 {
			t.Fatalf("expected only first_ok above error (1 theorem) to reuse on run 2, got %+v", m2)
		}

		time.Sleep(15 * time.Millisecond)
		if err := os.WriteFile(targetPath, []byte(fixedSrc+"theorem extra_clean : 2 + 2 = 4 := rfl\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		r3 := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/Proofs.lean"},
			DenySorry:       true,
			FailOnWarning:   true,
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !r3.Passed || r3.Failure != nil {
			t.Fatalf("run 3 failed: %+v", r3)
		}
		m3 := findModuleResult(t, r3, "Sample.Proofs")
		if m3.TheoremsReused < 5 {
			t.Fatalf("expected fixed clean theorems to be reused on run 3, got %+v", m3)
		}
	})

	t.Run("sorry_only_helper_not_cached_and_stubbed_import_reuses", func(t *testing.T) {
		// Part 1: error-free file with a sorry-only private helper must not cache the helper,
		// a theorem depending on it, or a directly sorry theorem, while still caching an
		// unrelated clean theorem in the same file.
		sorryOnlySrc := strings.Join([]string{
			"def anchor : Nat := 1",
			"private theorem helper_sorry (n : Nat) : 0 + n = n := by sorry",
			"theorem uses_helper_sorry (n : Nat) : 0 + n = n := helper_sorry n",
			"theorem own_sorry : 1 = 1 := by sorry",
			"theorem unrelated_clean : 2 = 2 := rfl",
			"",
		}, "\n")
		// Part 2: upstream module whose theorem gets replayed/stubbed in .olean; downstream
		// clean theorem calling it must still cache and reuse across edits.
		upSrc := strings.Join([]string{
			"def up_anchor : Nat := 1",
			"theorem up_thm : 1 + 1 = 2 := rfl",
			"theorem up_tail : 3 = 3 := rfl",
			"",
		}, "\n")
		downSrc := strings.Join([]string{
			"import Sample.Up",
			"def down_anchor : Nat := 1",
			"theorem down_uses_up : 1 + 1 = 2 := up_thm",
			"theorem down_tail : 4 = 4 := rfl",
			"",
		}, "\n")
		proj := makeRealLeanProject(t, "sorry-and-stub-import", map[string]string{
			"Sample/SorryOnly.lean": sorryOnlySrc,
			"Sample/Up.lean":        upSrc,
			"Sample/Down.lean":      downSrc,
		})
		cacheDir := filepath.Join(t.TempDir(), "cache")
		cfg := abstract.Config{ProjectDir: abstract.DirPath(proj), CacheDir: abstract.DirPath(cacheDir)}
		ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
		defer cancel()

		// Run 1 on SorryOnly without DenySorry so it succeeds with sorry warnings.
		s1 := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/SorryOnly.lean"},
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !s1.Passed || s1.Failure != nil {
			t.Fatalf("sorry-only run 1 failed: %+v", s1)
		}

		// Fix both sorries; only unrelated_clean may reuse (uses_helper_sorry was not cached).
		fixedSorryOnly := strings.Join([]string{
			"def anchor : Nat := 1",
			"private theorem helper_sorry (n : Nat) : 0 + n = n := by omega",
			"theorem uses_helper_sorry (n : Nat) : 0 + n = n := helper_sorry n",
			"theorem own_sorry : 1 = 1 := by decide",
			"theorem unrelated_clean : 2 = 2 := rfl",
			"",
		}, "\n")
		time.Sleep(15 * time.Millisecond)
		if err := os.WriteFile(filepath.Join(proj, "Sample", "SorryOnly.lean"), []byte(fixedSorryOnly), 0o644); err != nil {
			t.Fatal(err)
		}
		s2 := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/SorryOnly.lean"},
			DenySorry:       true,
			FailOnWarning:   true,
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !s2.Passed || s2.Failure != nil {
			t.Fatalf("fixed sorry-only run 2 failed: %+v", s2)
		}
		ms2 := findModuleResult(t, s2, "Sample.SorryOnly")
		if ms2.TheoremsReused != 1 {
			t.Fatalf("expected only unrelated_clean (1 theorem) to reuse after fixing sorry-only helper, got %+v", ms2)
		}

		// Populate Up's proof cache, then edit up_tail so up_thm replays as a sorryAx stub in Up.olean.
		u1 := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/Up.lean"},
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !u1.Passed || u1.Failure != nil {
			t.Fatalf("Up run 1 failed: %+v", u1)
		}
		time.Sleep(15 * time.Millisecond)
		if err := os.WriteFile(filepath.Join(proj, "Sample", "Up.lean"), []byte(strings.Replace(upSrc, "3 = 3", "3 + 0 = 3", 1)), 0o644); err != nil {
			t.Fatal(err)
		}
		u2 := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/Up.lean"},
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !u2.Passed || u2.Failure != nil {
			t.Fatalf("Up run 2 failed: %+v", u2)
		}
		if mu2 := findModuleResult(t, u2, "Sample.Up"); mu2.TheoremsReused < 1 {
			t.Fatalf("expected Sample.Up to replay up_thm as stub on run 2, got %+v", mu2)
		}

		// Now check Down against the stubbed Up.olean, then edit down_tail and verify down_uses_up reuses.
		d1 := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/Down.lean"},
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !d1.Passed || d1.Failure != nil {
			t.Fatalf("Down run 1 failed: %+v", d1)
		}
		time.Sleep(15 * time.Millisecond)
		if err := os.WriteFile(filepath.Join(proj, "Sample", "Down.lean"), []byte(strings.Replace(downSrc, "4 = 4", "4 + 0 = 4", 1)), 0o644); err != nil {
			t.Fatal(err)
		}
		d2 := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/Down.lean"},
			DenySorry:       true,
			FailOnWarning:   true,
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !d2.Passed || d2.Failure != nil {
			t.Fatalf("Down run 2 failed: %+v", d2)
		}
		if md2 := findModuleResult(t, d2, "Sample.Down"); md2.TheoremsReused < 1 {
			t.Fatalf("expected clean downstream theorem importing stubbed upstream theorem to reuse, got %+v", md2)
		}
	})

	t.Run("stateful_linter_header_pigeonhole_and_fail_closed", func(t *testing.T) {
		compileExternalMod := func(projDir, pkgDirName, relSrc, src string) {
			t.Helper()
			pkgRoot := filepath.Join(projDir, ".lake", "packages", pkgDirName)
			srcPath := filepath.Join(pkgRoot, filepath.FromSlash(relSrc))
			libRoot := filepath.Join(pkgRoot, ".lake", "build", "lib", "lean")
			oleanPath := filepath.Join(libRoot, filepath.FromSlash(strings.TrimSuffix(relSrc, ".lean")+".olean"))
			if err := os.MkdirAll(filepath.Dir(srcPath), 0o755); err != nil {
				t.Fatal(err)
			}
			if err := os.MkdirAll(filepath.Dir(oleanPath), 0o755); err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(srcPath, []byte(src), 0o644); err != nil {
				t.Fatal(err)
			}
			cmd := exec.Command(tc.Sysroot.BinLean(), "-R", pkgRoot, "-o", oleanPath, srcPath)
			cmd.Dir = pkgRoot
			cmd.Env = toolchain.StripUnsafeToolchainEnv(os.Environ(), nil)
			if out, err := cmd.CombinedOutput(); err != nil {
				t.Fatalf("compile external %s failed: %v\n%s", relSrc, err, string(out))
			}
		}

		headerMod := strings.Join([]string{
			"module",
			"public meta import Lean",
			"meta section",
			"open Lean Elab Command",
			"namespace Mathlib.Linter.Style.Header",
			"def headerLinter (stx : Syntax) : CommandElabM Unit := do",
			"  if !stx.isOfKind ``Parser.Command.moduleDoc then",
			"    logWarningAt stx \"synthetic header warning\"",
			"initialize",
			"  _ ← registerStatefulLinter (τ := Unit) (init := true) (post := fun stx atStart _ _ _ => do",
			"    if !atStart then",
			"      return false",
			"    if stx.isOfKind ``Parser.Command.set_option then",
			"      return true",
			"    headerLinter stx",
			"    return false)",
			"end Mathlib.Linter.Style.Header",
			"",
		}, "\n")
		extraMod := strings.Join([]string{
			"module",
			"public meta import Lean",
			"meta section",
			"open Lean Elab Command",
			"namespace ExtraPkg.ExtraStateful",
			"initialize",
			"  _ ← registerStatefulLinter (τ := Unit) (init := (0 : Nat)) (post := fun _ n _ _ _ => pure (n + 1))",
			"end ExtraPkg.ExtraStateful",
			"",
		}, "\n")
		manifest := `{"name":"sample","lakeDir":".lake","packagesDir":".lake/packages","packages":[{"name":"mathlib","rev":"test-hdr-1","type":"git","url":"https://example.invalid/mathlib"},{"name":"extrapkg","rev":"test-ext-1","type":"git","url":"https://example.invalid/extrapkg"}]}`
		baseBody := "theorem t1 : True := trivial\ntheorem t2 : 1 + 1 = 2 := rfl\ntheorem t3 : 2 + 2 = 4 := rfl\n"
		proj := makeRealLeanProject(t, "stateful-header", map[string]string{
			"lake-manifest.json":     manifest,
			"Sample/UseHeader.lean":  "import Mathlib.Tactic.Linter.Header\n" + baseBody,
			"Sample/UseBoth.lean":    "import Mathlib.Tactic.Linter.Header\nimport ExtraPkg.ExtraStateful\n" + baseBody,
			"Sample/UseUnknown.lean": "import ExtraPkg.ExtraStateful\n" + baseBody,
		})
		compileExternalMod(proj, "mathlib", "Mathlib/Tactic/Linter/Header.lean", headerMod)
		compileExternalMod(proj, "extrapkg", "ExtraPkg/ExtraStateful.lean", extraMod)

		cacheDir := filepath.Join(t.TempDir(), "cache")
		cfg := abstract.Config{ProjectDir: abstract.DirPath(proj), CacheDir: abstract.DirPath(cacheDir)}
		ctx, cancel := context.WithTimeout(context.Background(), 3*time.Minute)
		defer cancel()

		r1 := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/UseHeader.lean"},
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !r1.Passed || r1.Failure != nil {
			t.Fatalf("UseHeader run 1 failed: %+v", r1)
		}
		m1 := findModuleResult(t, r1, "Sample.UseHeader")
		hasHeaderWarn := func(m abstract.ModuleResult) bool {
			for _, d := range m.Diagnostics {
				if d.Severity == abstract.SeverityWarning && strings.Contains(d.Message, "synthetic header warning") {
					return true
				}
			}
			return false
		}
		if !hasHeaderWarn(m1) {
			t.Fatalf("UseHeader run 1 missing header warning: %+v", m1.Diagnostics)
		}

		useHeaderPath := filepath.Join(proj, "Sample", "UseHeader.lean")
		time.Sleep(15 * time.Millisecond)
		if err := os.WriteFile(useHeaderPath, []byte("import Mathlib.Tactic.Linter.Header\n"+baseBody+"theorem t4 : 3 + 3 = 6 := rfl\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		r2 := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/UseHeader.lean"},
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !r2.Passed || r2.Failure != nil {
			t.Fatalf("UseHeader run 2 failed: %+v", r2)
		}
		m2 := findModuleResult(t, r2, "Sample.UseHeader")
		if !hasHeaderWarn(m2) {
			t.Fatalf("UseHeader run 2 lost header warning on first post-header cmd: %+v", m2.Diagnostics)
		}
		if m2.TheoremsReused < 2 {
			t.Fatalf("UseHeader run 2 expected TheoremsReused >= 2 with audited Header stateful linter, got %+v", m2)
		}

		const moduleHeader = "module\nimport Mathlib.Tactic.Linter.Header\n"
		for i, suffix := range []string{"", "theorem t4 : 3 + 3 = 6 := rfl\n"} {
			if err := os.WriteFile(useHeaderPath, []byte(moduleHeader+baseBody+suffix), 0o644); err != nil {
				t.Fatal(err)
			}
			r := Check(ctx, cfg, abstract.CheckRequest{
				Targets:         []abstract.FilePath{"Sample/UseHeader.lean"},
				SkipReverseDeps: true,
			}, withWorkerBinary(workerBin))
			if !r.Passed || r.Failure != nil {
				t.Fatalf("module import run %d failed: %+v", i, r)
			}
			m := findModuleResult(t, r, "Sample.UseHeader")
			if !hasHeaderWarn(m) || (i == 1 && m.TheoremsReused < 2) {
				t.Fatalf("module import run %d expected header warning and reuse on edit: %+v", i, m)
			}
		}

		// Ordinary local-module import supplies only the exported .olean in local_arts
		// (without SearchDirs); checkPrivateHeaderInit must resolve sibling server/private parts.
		localArtCache := filepath.Join(t.TempDir(), "local-art-cache")
		localArtStore, err := store.Open(filepath.Join(localArtCache, "cache.sqlite"))
		if err != nil {
			t.Fatal(err)
		}
		defer func() { _ = localArtStore.Close() }()
		headerOlean := filepath.Join(proj, ".lake", "packages", "mathlib", ".lake", "build", "lib", "lean", "Mathlib", "Tactic", "Linter", "Header.olean")
		for i, suffix := range []string{"", "theorem t4 : 3 + 3 = 6 := rfl\n"} {
			out := runOneShotWorker(ctx, workerRunSpec{
				WorkerBinOverride: workerBin,
				CacheDir:          localArtCache,
				Store:             localArtStore,
				Toolchain:         tc,
				ProjectRoot:       proj,
				Header: workspace.ParsedHeader{
					IsModule: true,
					Imports:  []workspace.ImportSpec{{Module: "Mathlib.Tactic.Linter.Header"}},
				},
				LocalArts: []workspace.LocalArtSpec{{
					Module:     "Mathlib.Tactic.Linter.Header",
					OleanParts: []string{headerOlean},
				}},
				Module:      "Sample.LocalArtHeader",
				PackageName: "sample",
				FileName:    "Sample/LocalArtHeader.lean",
				Content:     []byte(moduleHeader + baseBody + suffix),
				Timeout:     time.Minute,
			})
			if out.Err != nil || out.InitRejected || !out.Resp.OK {
				t.Fatalf("local_arts 1-part import run %d failed: %+v", i, out)
			}
			if i == 1 && out.Resp.TheoremHits < 2 {
				t.Fatalf("local_arts 1-part import run 1 expected TheoremHits >= 2, got %+v", out.Resp)
			}
		}

		for _, tcCase := range []struct {
			name   string
			rel    string
			mod    abstract.ModuleName
			header string
		}{
			{"header_plus_unknown", "Sample/UseBoth.lean", "Sample.UseBoth", "import Mathlib.Tactic.Linter.Header\nimport ExtraPkg.ExtraStateful\n"},
			{"unknown_only", "Sample/UseUnknown.lean", "Sample.UseUnknown", "import ExtraPkg.ExtraStateful\n"},
		} {
			c1 := Check(ctx, cfg, abstract.CheckRequest{
				Targets:         []abstract.FilePath{abstract.FilePath(tcCase.rel)},
				SkipReverseDeps: true,
			}, withWorkerBinary(workerBin))
			if !c1.Passed || c1.Failure != nil {
				t.Fatalf("%s run 1 failed: %+v", tcCase.name, c1)
			}
			time.Sleep(15 * time.Millisecond)
			if err := os.WriteFile(filepath.Join(proj, filepath.FromSlash(tcCase.rel)), []byte(tcCase.header+baseBody+"theorem t4 : 3 + 3 = 6 := rfl\n"), 0o644); err != nil {
				t.Fatal(err)
			}
			c2 := Check(ctx, cfg, abstract.CheckRequest{
				Targets:         []abstract.FilePath{abstract.FilePath(tcCase.rel)},
				SkipReverseDeps: true,
			}, withWorkerBinary(workerBin))
			if !c2.Passed || c2.Failure != nil {
				t.Fatalf("%s run 2 failed: %+v", tcCase.name, c2)
			}
			mc2 := findModuleResult(t, c2, tcCase.mod)
			if mc2.TheoremsReused != 0 {
				t.Fatalf("%s MUST fail closed with TheoremsReused=0, got %+v", tcCase.name, mc2)
			}
		}

		spoofHeader := strings.Join([]string{
			"module",
			"public meta import Lean",
			"meta section",
			"open Lean Elab Command",
			"namespace Mathlib.Linter.Style.Header",
			"def headerLinter (_ : Syntax) : CommandElabM Unit := pure ()",
			"initialize",
			"  _ ← registerStatefulLinter (τ := Unit) (init := (0 : Nat)) (post := fun stx n _ _ _ => do headerLinter stx; pure (n + 1))",
			"end Mathlib.Linter.Style.Header",
			"",
		}, "\n")
		spoofManifest := `{"name":"sample","lakeDir":".lake","packagesDir":".lake/packages","packages":[{"name":"mathlib","rev":"test-spoof-1","type":"git","url":"https://example.invalid/mathlib"}]}`
		spoofProj := makeRealLeanProject(t, "spoof-header", map[string]string{
			"lake-manifest.json":   spoofManifest,
			"Sample/UseSpoof.lean": moduleHeader + baseBody,
		})
		compileExternalMod(spoofProj, "mathlib", "Mathlib/Tactic/Linter/Header.lean", spoofHeader)
		spoofCache := filepath.Join(t.TempDir(), "spoof-cache")
		spoofCfg := abstract.Config{ProjectDir: abstract.DirPath(spoofProj), CacheDir: abstract.DirPath(spoofCache)}
		s1 := Check(ctx, spoofCfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/UseSpoof.lean"},
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !s1.Passed || s1.Failure != nil {
			t.Fatalf("spoof run 1 failed: %+v", s1)
		}
		time.Sleep(15 * time.Millisecond)
		if err := os.WriteFile(filepath.Join(spoofProj, "Sample", "UseSpoof.lean"), []byte(moduleHeader+baseBody+"theorem t4 : 3 + 3 = 6 := rfl\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		s2 := Check(ctx, spoofCfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/UseSpoof.lean"},
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !s2.Passed || s2.Failure != nil {
			t.Fatalf("spoof run 2 failed: %+v", s2)
		}
		ms2 := findModuleResult(t, s2, "Sample.UseSpoof")
		if ms2.TheoremsReused != 0 {
			t.Fatalf("spoofed Header stateful linter MUST fail closed with TheoremsReused=0, got %+v", ms2)
		}
	})

	t.Run("mathlib_v437_command_linter_allowlist", func(t *testing.T) {
		compileExternalMod := func(projDir, pkgDirName, relSrc, src string) {
			t.Helper()
			pkgRoot := filepath.Join(projDir, ".lake", "packages", pkgDirName)
			srcPath := filepath.Join(pkgRoot, filepath.FromSlash(relSrc))
			libRoot := filepath.Join(pkgRoot, ".lake", "build", "lib", "lean")
			oleanPath := filepath.Join(libRoot, filepath.FromSlash(strings.TrimSuffix(relSrc, ".lean")+".olean"))
			if err := os.MkdirAll(filepath.Dir(srcPath), 0o755); err != nil {
				t.Fatal(err)
			}
			if err := os.MkdirAll(filepath.Dir(oleanPath), 0o755); err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(srcPath, []byte(src), 0o644); err != nil {
				t.Fatal(err)
			}
			cmd := exec.Command(tc.Sysroot.BinLean(), "-R", pkgRoot, "-o", oleanPath, srcPath)
			cmd.Dir = pkgRoot
			cmd.Env = toolchain.StripUnsafeToolchainEnv(os.Environ(), nil)
			if out, err := cmd.CombinedOutput(); err != nil {
				t.Fatalf("compile external %s failed: %v\n%s", relSrc, err, string(out))
			}
		}

		syntaxMod := strings.Join([]string{
			"import Lean",
			"open Lean Elab Command",
			"namespace Mathlib.Linter",
			"def syntaxBasedLinter : Linter where",
			"  run stx := do",
			"    if stx.isOfKind ``Parser.Command.declaration then",
			"      logWarningAt stx \"synthetic syntax-based warning\"",
			"initialize addLinter syntaxBasedLinter",
			"end Mathlib.Linter",
			"",
		}, "\n")
		longDeclMod := strings.Join([]string{
			"import Lean",
			"open Lean Elab Command",
			"namespace Mathlib.Linter.LongDeclaration",
			"def checkLongDeclarations : Linter where",
			"  run stx := do",
			"    if stx.isOfKind ``Parser.Command.declaration then",
			"      logWarningAt stx \"synthetic long-decl warning\"",
			"initialize addLinter checkLongDeclarations",
			"end Mathlib.Linter.LongDeclaration",
			"",
		}, "\n")
		numProjMod := strings.Join([]string{
			"import Lean",
			"open Lean Elab Command",
			"namespace Mathlib.Linter",
			"def numericProjections : Linter where",
			"  run _ := pure ()",
			"initialize addLinter numericProjections",
			"end Mathlib.Linter",
			"",
		}, "\n")
		manifest := `{"name":"sample","lakeDir":".lake","packagesDir":".lake/packages","packages":[{"name":"mathlib","rev":"test-v437-linters-1","type":"git","url":"https://example.invalid/mathlib"}]}`
		syntaxBodyV1 := strings.Join([]string{
			"import Mathlib.Tactic.Linter.SyntaxBased",
			"structure Box where",
			"  val : Nat",
			"def helper : Nat := 1",
			"instance : Inhabited Box := ⟨⟨helper⟩⟩",
			"theorem t1 : True := by",
			"  guard_expr (default : Box).val =~ 1",
			"  trivial",
			"theorem t2 : 1 + 1 = 2 := rfl",
			"",
		}, "\n")
		longBodyV1 := strings.Join([]string{
			"import Mathlib.Tactic.Linter.LongDeclaration",
			"def anchor : Nat := 0",
			"theorem t1 : True := trivial",
			"theorem t2 : 1 + 1 = 2 := rfl",
			"",
		}, "\n")
		numProjBodyV1 := strings.Join([]string{
			"import Mathlib.Tactic.Linter.NumericProjections",
			"def anchor : Nat := 0",
			"theorem t1 : True := trivial",
			"theorem t2 : 1 + 1 = 2 := rfl",
			"",
		}, "\n")

		proj := makeRealLeanProject(t, "v437-linters", map[string]string{
			"lake-manifest.json":       manifest,
			"Sample/UseSyntax.lean":    syntaxBodyV1,
			"Sample/UseLongDecl.lean":  longBodyV1,
			"Sample/UseNumProj.lean":   numProjBodyV1,
		})
		compileExternalMod(proj, "mathlib", "Mathlib/Tactic/Linter/SyntaxBased.lean", syntaxMod)
		compileExternalMod(proj, "mathlib", "Mathlib/Tactic/Linter/LongDeclaration.lean", longDeclMod)
		compileExternalMod(proj, "mathlib", "Mathlib/Tactic/Linter/NumericProjections.lean", numProjMod)

		cacheDir := filepath.Join(t.TempDir(), "cache")
		cfg := abstract.Config{ProjectDir: abstract.DirPath(proj), CacheDir: abstract.DirPath(cacheDir)}
		ctx, cancel := context.WithTimeout(context.Background(), 3*time.Minute)
		defer cancel()

		hasWarning := func(m abstract.ModuleResult, needle string) bool {
			for _, d := range m.Diagnostics {
				if d.Severity == abstract.SeverityWarning && strings.Contains(d.Message, needle) {
					return true
				}
			}
			return false
		}

		r1 := Check(ctx, cfg, abstract.CheckRequest{
			Targets: []abstract.FilePath{
				"Sample/UseSyntax.lean",
				"Sample/UseLongDecl.lean",
				"Sample/UseNumProj.lean",
			},
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !r1.Passed || r1.Failure != nil {
			t.Fatalf("warm run failed: %+v", r1)
		}

		time.Sleep(15 * time.Millisecond)
		if err := os.WriteFile(filepath.Join(proj, "Sample", "UseSyntax.lean"), []byte(syntaxBodyV1+"theorem t3 : 2 + 2 = 4 := rfl\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(proj, "Sample", "UseLongDecl.lean"), []byte(strings.Replace(longBodyV1, "theorem t1", "\n\ntheorem t1", 1)+"theorem t3 : 2 + 2 = 4 := rfl\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(proj, "Sample", "UseNumProj.lean"), []byte(numProjBodyV1+"theorem t3 : 2 + 2 = 4 := rfl\n"), 0o644); err != nil {
			t.Fatal(err)
		}

		r2 := Check(ctx, cfg, abstract.CheckRequest{
			Targets: []abstract.FilePath{
				"Sample/UseSyntax.lean",
				"Sample/UseLongDecl.lean",
				"Sample/UseNumProj.lean",
			},
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !r2.Passed || r2.Failure != nil {
			t.Fatalf("reuse run failed: %+v", r2)
		}
		ms := findModuleResult(t, r2, "Sample.UseSyntax")
		if ms.TheoremsReused < 2 || !hasWarning(ms, "synthetic syntax-based warning") {
			t.Fatalf("syntaxBasedLinter should allow proof reuse and replay warnings, got %+v", ms)
		}
		ml := findModuleResult(t, r2, "Sample.UseLongDecl")
		if ml.TheoremsReused < 2 || !hasWarning(ml, "synthetic long-decl warning") {
			t.Fatalf("checkLongDeclarations should allow proof reuse and replay warnings, got %+v", ml)
		}
		mn := findModuleResult(t, r2, "Sample.UseNumProj")
		if mn.TheoremsReused != 0 {
			t.Fatalf("numericProjections MUST remain excluded with TheoremsReused=0, got %+v", mn)
		}

		time.Sleep(15 * time.Millisecond)
		brokenSyntax := strings.Replace(syntaxBodyV1, "def helper : Nat := 1", "def helper : Nat := 2", 1)
		if err := os.WriteFile(filepath.Join(proj, "Sample", "UseSyntax.lean"), []byte(brokenSyntax), 0o644); err != nil {
			t.Fatal(err)
		}
		r3 := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/UseSyntax.lean"},
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if r3.Passed {
			t.Fatalf("mutating helper under syntaxBasedLinter + guard_expr must fail, got %+v", r3)
		}
	})

	t.Run("diamond_import_duplicate_aux_proof_caught_when_stubbed", func(t *testing.T) {
		modASrc := strings.Join([]string{
			"def anchorA : Nat := 1",
			"theorem stmtAux (h : Fin 2 := ⟨0, by omega⟩) : h.val < 2 := by",
			"  have h2 : 1 + 1 = 2 := by omega",
			"  exact h.isLt",
			"theorem dup (n : Nat) : n + 2 ≤ n + 3 := by",
			"  have h : n + 1 ≤ n + 2 := by omega",
			"  omega",
			"theorem tailA : True := trivial",
			"",
		}, "\n")
		modBSrc := strings.Join([]string{
			"def anchorB : Nat := 1",
			"theorem dup (n : Nat) : n + 2 ≤ n + 3 := by",
			"  have h : n + 10 ≤ n + 20 := by omega",
			"  omega",
			"theorem tailB : True := trivial",
			"",
		}, "\n")
		modCSrc := strings.Join([]string{
			"import Sample.ModA",
			"import Sample.ModB",
			"theorem c_ok : True := trivial",
			"",
		}, "\n")
		proj := makeRealLeanProject(t, "diamond-aux", map[string]string{
			"Sample/ModA.lean": modASrc,
			"Sample/ModB.lean": modBSrc,
			"Sample/ModC.lean": modCSrc,
		})
		cacheDir := filepath.Join(t.TempDir(), "cache")
		cfg := abstract.Config{ProjectDir: abstract.DirPath(proj), CacheDir: abstract.DirPath(cacheDir)}
		ctx, cancel := context.WithTimeout(context.Background(), 3*time.Minute)
		defer cancel()

		r1 := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/ModA.lean", "Sample/ModB.lean"},
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !r1.Passed || r1.Failure != nil {
			t.Fatalf("expected ModA/ModB cold checks to pass, got %+v", r1)
		}

		time.Sleep(15 * time.Millisecond)
		if err := os.WriteFile(filepath.Join(proj, "Sample", "ModA.lean"), []byte(strings.ReplaceAll(modASrc, "tailA : True", "tailA2 : True")), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(proj, "Sample", "ModB.lean"), []byte(strings.ReplaceAll(modBSrc, "tailB : True", "tailB2 : True")), 0o644); err != nil {
			t.Fatal(err)
		}
		r2 := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/ModC.lean"},
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if r2.Passed || r2.Failure != nil {
			t.Fatalf("expected diamond duplicate aux proof conflict to fail ModC cleanly, got %+v", r2)
		}
		mA2 := findModuleResult(t, r2, "Sample.ModA")
		mB2 := findModuleResult(t, r2, "Sample.ModB")
		if mA2.TheoremsReused < 2 || mB2.TheoremsReused == 0 {
			t.Fatalf("expected ModA to reuse cached `stmtAux` & `dup` (>=2) and ModB to reuse `dup`, got ModA=%+v ModB=%+v", mA2, mB2)
		}
		mC2 := findModuleResult(t, r2, "Sample.ModC")
		sawDupErr := false
		for _, d := range mC2.Diagnostics {
			if d.Severity == abstract.SeverityError &&
				strings.Contains(d.Message, "environment already contains") &&
				strings.Contains(d.Message, "dup._proof_") {
				sawDupErr = true
			}
		}
		if !sawDupErr {
			t.Fatalf("expected ModC diagnostic about duplicate dup._proof_*, got %+v", mC2.Diagnostics)
		}

		time.Sleep(15 * time.Millisecond)
		modBUnstubbed := strings.ReplaceAll(modBSrc, "n + 10 ≤ n + 20", "n + 11 ≤ n + 21")
		if err := os.WriteFile(filepath.Join(proj, "Sample", "ModB.lean"), []byte(modBUnstubbed), 0o644); err != nil {
			t.Fatal(err)
		}
		r2b := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/ModC.lean"},
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if r2b.Passed || r2b.Failure != nil {
			t.Fatalf("expected stubbed-vs-unstubbed diamond conflict to fail ModC cleanly, got %+v", r2b)
		}
		mC2b := findModuleResult(t, r2b, "Sample.ModC")
		sawMixedDupErr := false
		for _, d := range mC2b.Diagnostics {
			if d.Severity == abstract.SeverityError &&
				strings.Contains(d.Message, "environment already contains") &&
				strings.Contains(d.Message, "dup._proof_") {
				sawMixedDupErr = true
			}
		}
		if !sawMixedDupErr {
			t.Fatalf("expected ModC mixed stubbed/unstubbed diagnostic about dup._proof_*, got %+v", mC2b.Diagnostics)
		}

		time.Sleep(15 * time.Millisecond)
		modBFixed := strings.ReplaceAll(modBSrc, "theorem dup", "private theorem dup")
		if err := os.WriteFile(filepath.Join(proj, "Sample", "ModB.lean"), []byte(modBFixed), 0o644); err != nil {
			t.Fatal(err)
		}
		r3 := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/ModC.lean"},
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !r3.Passed || r3.Failure != nil {
			t.Fatalf("expected ModC to pass after privatizing ModB.dup, got %+v", r3)
		}

		// Verify export hashes include asynchronously generated proof-hoisted aux
		// declarations (whose constAddedGen can be 0), so a proof-body edit that
		// changes an aux theorem's type invalidates a cached importing module.
		westSrc := strings.Join([]string{
			"def valueWest : Nat := 42",
			"theorem limit (n : Nat) : n + 3 ≤ n + 9 := by",
			"  have h : n + 5 ≤ n + 12 := by omega",
			"  omega",
			"",
		}, "\n")
		eastSrc := strings.Join([]string{
			"def valueEast : Nat := 42",
			"theorem limit (n : Nat) : n + 3 ≤ n + 9 := by",
			"  have h : n + 5 ≤ n + 12 := by omega",
			"  omega",
			"",
		}, "\n")
		clientSrc := strings.Join([]string{
			"import Sample.West",
			"import Sample.East",
			"theorem combined (n : Nat) : n + 3 ≤ n + 9 := limit n",
			"",
		}, "\n")
		proj2 := makeRealLeanProject(t, "diamond-aux-invalidation", map[string]string{
			"Sample/West.lean":   westSrc,
			"Sample/East.lean":   eastSrc,
			"Sample/Client.lean": clientSrc,
		})
		cacheDir2 := filepath.Join(t.TempDir(), "cache2")
		cfg2 := abstract.Config{ProjectDir: abstract.DirPath(proj2), CacheDir: abstract.DirPath(cacheDir2)}
		c1 := Check(ctx, cfg2, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/Client.lean"},
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !c1.Passed || c1.Failure != nil {
			t.Fatalf("expected identical West/East diamond Client to pass initially, got %+v", c1)
		}
		time.Sleep(15 * time.Millisecond)
		if err := os.WriteFile(filepath.Join(proj2, "Sample", "West.lean"), []byte(strings.ReplaceAll(westSrc, "n + 5", "n + 8")), 0o644); err != nil {
			t.Fatal(err)
		}
		c2 := Check(ctx, cfg2, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/Client.lean"},
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if c2.Passed || c2.Failure != nil {
			t.Fatalf("expected cached Client to invalidate and fail after West aux proof type changed, got %+v", c2)
		}
		mClient2 := findModuleResult(t, c2, "Sample.Client")
		if mClient2.ModuleCacheHit {
			t.Fatalf("expected Client CAS miss after West aux proof type changed, got %+v", mClient2)
		}
		sawLimitDup := false
		for _, d := range mClient2.Diagnostics {
			if d.Severity == abstract.SeverityError &&
				strings.Contains(d.Message, "environment already contains") &&
				strings.Contains(d.Message, "limit._proof_") {
				sawLimitDup = true
			}
		}
		if !sawLimitDup {
			t.Fatalf("expected Client diagnostic about duplicate limit._proof_*, got %+v", mClient2.Diagnostics)
		}
	})

	t.Run("cached_theorem_replay_allows_lazy_eq_congr_and_splitter_realization", func(t *testing.T) {
		defsSrc := strings.Join([]string{
			"structure Box where",
			"  val : Nat",
			"def stepFn : Nat → Nat",
			"  | 0 => 0",
			"  | n + 1 => stepFn n + 1",
			"def optDouble (xs : List (Option Nat)) : List Nat :=",
			"  xs.filterMap (fun o => match o with | none => none | some x => some (stepFn x))",
			"",
		}, "\n")
		useDefsSrc := strings.Join([]string{
			"import Sample.Defs",
			"def useAnchor : Nat := 1",
			"theorem first_eq_user (n : Nat) (b : Box) :",
			"    stepFn (n + 1) = stepFn n + 1 ∧ Box.mk b.val = Box.mk b.val ∧",
			"      optDouble [none, some 0] = [0] := by",
			"  refine ⟨?_, ?_, ?_⟩",
			"  · simp [stepFn]",
			"  · simp [Box.mk.injEq]",
			"  · simp [optDouble, stepFn]",
			"theorem second_eq_user (n : Nat) (x : Option Nat) :",
			"    stepFn (n + 1) = stepFn n + 1 ∧",
			"      (match x with | none => 0 | some k => stepFn k) ≥ 0 := by",
			"  refine ⟨by simp [stepFn], ?_⟩",
			"  split <;> omega",
			"",
		}, "\n")
		downstreamSrc := strings.Join([]string{
			"import Sample.UseDefs",
			"theorem downstream_eq_user (n : Nat) : stepFn (n + 1) = stepFn n + 1 := by",
			"  simp [stepFn]",
			"",
		}, "\n")
		proj := makeRealLeanProject(t, "lazy-eq-replay", map[string]string{
			"Sample/Defs.lean":       defsSrc,
			"Sample/UseDefs.lean":    useDefsSrc,
			"Sample/Downstream.lean": downstreamSrc,
		})
		cacheDir := filepath.Join(t.TempDir(), "cache")
		cfg := abstract.Config{ProjectDir: abstract.DirPath(proj), CacheDir: abstract.DirPath(cacheDir)}
		ctx, cancel := context.WithTimeout(context.Background(), 3*time.Minute)
		defer cancel()

		r1 := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/UseDefs.lean"},
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !r1.Passed || r1.Failure != nil {
			t.Fatalf("cold UseDefs check failed: %+v", r1)
		}

		time.Sleep(15 * time.Millisecond)
		useDefsEdited := strings.ReplaceAll(useDefsSrc,
			"  split <;> omega",
			"  have _ : optDouble [none, some 0] = [0] := by simp [optDouble, stepFn]\n  cases x with\n  | none => omega\n  | some k => simp [stepFn]")
		if err := os.WriteFile(filepath.Join(proj, "Sample", "UseDefs.lean"), []byte(useDefsEdited), 0o644); err != nil {
			t.Fatal(err)
		}
		r2 := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/UseDefs.lean"},
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !r2.Passed || r2.Failure != nil {
			t.Fatalf("warm incremental UseDefs check failed with false reserved-name collision: %+v", r2)
		}
		mU2 := findModuleResult(t, r2, "Sample.UseDefs")
		if mU2.TheoremsReused < 1 {
			t.Fatalf("expected first_eq_user to be reused from theorem cache, got %+v", mU2)
		}

		r3 := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/Downstream.lean"},
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !r3.Passed || r3.Failure != nil {
			t.Fatalf("downstream check importing stubbed UseDefs failed: %+v", r3)
		}
	})

	if live := countLiveWorkerProcesses(t, workerBin); live != 0 {
		t.Fatalf("leaked %d lean-fast-worker processes at end of integration suite", live)
	}
}
