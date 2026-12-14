package check

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/store"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
	"github.com/orbitingflea/lean-fast/internal/worker"
)

const testLeanToolchainID = "leanprover/lean4:v4.36.0"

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
	_, tc := requireRealLeanToolchain(t)

	// Exercise Check()'s real worker-binary compilation path (no withWorkerBinary)
	// on the initial cold project, then reuse the compiled lean-fast-worker binary
	// for independent per-subtest cache directories to avoid repeating C link steps.
	buildCache := filepath.Join(t.TempDir(), "worker-build-cache")
	var workerBin string

	t.Run("auto_build_worker_cold_and_warm_cache_hit", func(t *testing.T) {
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

		// Cold run WITHOUT withWorkerBinary: compiles embedded worker and checks modules.
		r1 := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/Main.lean"},
			SkipReverseDeps: true,
		})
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
		// `#check answer` must map `"information"` to `abstract.SeverityInfo`.
		sawInfo := false
		for _, d := range main1.Diagnostics {
			if d.Severity == abstract.SeverityInfo && strings.Contains(d.Message, "answer") {
				sawInfo = true
			}
		}
		if !sawInfo {
			t.Fatalf("expected info diagnostic from #check answer, got %+v", main1.Diagnostics)
		}

		// Record the already-built worker path (should be a fast cache hit inside worker.EnsureWorkerBinary).
		wb, wErr := worker.EnsureWorkerBinary(ctx, buildCache, tc)
		if wErr != nil {
			t.Fatalf("EnsureWorkerBinary hit: %v", wErr)
		}
		workerBin = wb

		// Warm run in a fresh Check() call: both modules must be CAS cache hits.
		r2 := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/Main.lean"},
			SkipReverseDeps: true,
		})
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

		// BypassCache forces fresh elaboration without hitting CAS.
		r3 := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/Main.lean"},
			BypassCache:     true,
			SkipReverseDeps: true,
		})
		if !r3.Passed || findModuleResult(t, r3, "Sample.Main").ModuleCacheHit {
			t.Fatalf("expected BypassCache fresh run, got %+v", r3)
		}

		// SQLite store must record the cached modules and file_stamps cleanly.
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
	if workerBin == "" {
		t.Fatal("worker binary was not built in initial subtest")
	}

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

		// Edit only thm_three body so CAS misses and worker checks the file via proof RPC.
		time.Sleep(15 * time.Millisecond)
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

	t.Run("stdin_buffer_with_local_import_preserves_disk", func(t *testing.T) {
		proj := makeRealLeanProject(t, "stdin", map[string]string{
			"Sample/Base.lean": "def baseVal : Nat := 7\n",
			"Sample/Use.lean":  "import Sample.Base\ndef bad : Nat := \"disk_error\"\n",
		})
		cacheDir := filepath.Join(t.TempDir(), "cache")
		cfg := abstract.Config{ProjectDir: abstract.DirPath(proj), CacheDir: abstract.DirPath(cacheDir)}
		ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
		defer cancel()

		// Pass valid in-memory buffer overriding the broken disk file without modifying disk.
		goodBuf := []byte("import Sample.Base\ntheorem good : baseVal = 7 := rfl\n")
		r := Check(ctx, cfg, abstract.CheckRequest{
			StdinFile:    "Sample/Use.lean",
			StdinContent: goodBuf,
		}, withWorkerBinary(workerBin))
		if !r.Passed || r.Failure != nil {
			t.Fatalf("expected stdin check to pass, got %+v", r)
		}
		rawDisk, err := os.ReadFile(filepath.Join(proj, "Sample", "Use.lean"))
		if err != nil || !strings.Contains(string(rawDisk), "disk_error") {
			t.Fatalf("expected disk file untouched, got %q err=%v", string(rawDisk), err)
		}
	})

	t.Run("reverse_dep_ripple_and_skip_reverse_deps", func(t *testing.T) {
		proj := makeRealLeanProject(t, "ripple", map[string]string{
			"Sample/Dep.lean":  "module\n@[expose] public def val : Nat := 1\npublic theorem base : val = 1 := by rfl\n",
			"Sample/User.lean": "module\nimport Sample.Dep\npublic def useVal : Nat := val + 1\n",
		})
		cacheDir := filepath.Join(t.TempDir(), "cache")
		cfg := abstract.Config{ProjectDir: abstract.DirPath(proj), CacheDir: abstract.DirPath(cacheDir)}
		ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
		defer cancel()

		// Initial CheckAll builds baseline for both Dep and User.
		rInit := Check(ctx, cfg, abstract.CheckRequest{CheckAll: true}, withWorkerBinary(workerBin))
		if !rInit.Passed || len(rInit.Modules) != 2 {
			t.Fatalf("initial CheckAll failed: %+v", rInit)
		}

		// Edit proof body of `base` (keeping `:= by ...` form so implicit `@[defeq]` is unchanged)
		// -> public export hash is unchanged, so no downstream ripple to Sample.User!
		time.Sleep(15 * time.Millisecond)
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

		// Change `def val : Nat` to `def val : String` -> breaks Sample.User!
		time.Sleep(15 * time.Millisecond)
		if err := os.WriteFile(depPath, []byte("module\n@[expose] public def val : String := \"hi\"\npublic theorem base : val = \"hi\" := rfl\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		// With SkipReverseDeps=true: checks ONLY Dep -> passes!
		rSkip := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/Dep.lean"},
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !rSkip.Passed || len(rSkip.Modules) != 1 {
			t.Fatalf("expected SkipReverseDeps to skip User, got %+v", rSkip)
		}

		// Next breaking change WITHOUT SkipReverseDeps: MUST ripple and catch User failure!
		time.Sleep(15 * time.Millisecond)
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

	t.Run("diamond_import_duplicate_aux_proof_caught_when_stubbed", func(t *testing.T) {
		modASrc := strings.Join([]string{
			"def anchorA : Nat := 1",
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

		// Run 1: check ModA and ModB cold to populate theorem proof cache.
		r1 := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/ModA.lean", "Sample/ModB.lean"},
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !r1.Passed || r1.Failure != nil {
			t.Fatalf("expected ModA/ModB cold checks to pass, got %+v", r1)
		}

		// Run 2: edit tailA/tailB so ModA & ModB replay `dup` from theorem cache (stubbed),
		// then check ModC — MUST catch the diamond duplicate `dup._proof_1_*` collision.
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
		if mA2.TheoremsReused == 0 || mB2.TheoremsReused == 0 {
			t.Fatalf("expected ModA & ModB to still reuse cached `dup` theorem, got ModA=%+v ModB=%+v", mA2, mB2)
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

		// Run 2b: stubbed-vs-unstubbed diamond — edit ModB's dup proof so ModB elaborates
		// unstubbed (cache miss) while ModA remains stubbed; ModC MUST still catch the collision.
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

		// Run 3: make ModB's `dup` private -> ModC MUST now pass cleanly while ModA still reuses `dup`.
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

		// Run 1: cold check populates theorem proof cache for first_eq_user (which lazily realizes
		// stepFn.eq_1/eq_2, Box.mk.congr_simp, and List.filterMap.match_1.eq_*/splitter).
		r1 := Check(ctx, cfg, abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Sample/UseDefs.lean"},
			SkipReverseDeps: true,
		}, withWorkerBinary(workerBin))
		if !r1.Passed || r1.Failure != nil {
			t.Fatalf("cold UseDefs check failed: %+v", r1)
		}

		// Run 2: edit second_eq_user so first_eq_user replays stubbed from theorem proof cache while
		// second_eq_user elaborates uncached and lazily realizes stepFn.eq_*/congr_simp/splitter.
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

		// Run 3: check Downstream importing stubbed UseDefs while lazily realizing stepFn.eq_2.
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
