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

		// 1. Audited Mathlib.Tactic.Linter.Header alone: preserves headerLinter warning on cmd 1
		//    and reuses cached proofs for theorems t2 & t3 after appending t4.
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

		// Under the module system, ordinary imports hide the private initializer.
		// Preserve the warning on the first command and reuse later proofs.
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

		// 2. Audited Header + a second unknown stateful linter (count == 2), or unknown alone:
		//    MUST fail closed (0 reused).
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

		// 3. Spoofed Mathlib.Tactic.Linter.Header with non-Bool state: MUST fail closed (0 reused).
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

	if live := countLiveWorkerProcesses(t, workerBin); live != 0 {
		t.Fatalf("leaked %d lean-fast-worker processes at end of integration suite", live)
	}
}
