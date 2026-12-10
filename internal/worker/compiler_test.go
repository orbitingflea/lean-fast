package worker

import (
	"bytes"
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

func TestEmbeddedWorkerSourcesAndKey(t *testing.T) {
	if len(embeddedWorkerCSupport) == 0 {
		t.Fatal("embedded worker_io.c is empty")
	}
	for _, mod := range workerModuleOrder {
		b, err := embeddedWorkerFS.ReadFile("src/Worker/" + mod + ".lean")
		if err != nil {
			t.Fatalf("missing embedded Worker/%s.lean: %v", mod, err)
		}
		if len(b) == 0 {
			t.Fatalf("embedded Worker/%s.lean is empty", mod)
		}
	}

	elabSrc, err := embeddedWorkerFS.ReadFile("src/Worker/Elab.lean")
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(string(elabSrc), "snap? := none") {
		t.Fatal("Worker/Elab.lean must keep snap? := none to avoid retaining LSP snapshot trees")
	}

	mainSrc, err := embeddedWorkerFS.ReadFile("src/Worker/Main.lean")
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(string(mainSrc), "audit-sorry-modules") || strings.Contains(string(mainSrc), "runAuditSorryModules") {
		t.Fatal("Worker/Main.lean must not contain removed audit-sorry-modules path")
	}
	if !strings.Contains(string(mainSrc), "--proof-cache-rpc") {
		t.Fatal("Worker/Main.lean must support --proof-cache-rpc")
	}

	auditSrc, err := embeddedWorkerFS.ReadFile("src/Worker/LinterAudit.lean")
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"Mathlib.Linter.syntaxBasedLinter",
		"Mathlib.Linter.numericProjections",
		"Mathlib.Linter.LongDeclaration.checkLongDeclarations",
	} {
		if !strings.Contains(string(auditSrc), want) {
			t.Fatalf("Worker/LinterAudit.lean must include pure Mathlib command linter %s", want)
		}
	}

	tcA := toolchain.Toolchain{
		RawID:     "leanprover/lean4:v4.36.0-rc2",
		Sanitized: "leanprover--lean4---v4.36.0-rc2",
		Digest:    fsutil.Hash256{1, 2, 3},
	}
	tcB := tcA
	tcB.Digest = fsutil.Hash256{1, 2, 4}

	kA1, err := workerBuildKey(tcA)
	if err != nil {
		t.Fatalf("workerBuildKey(tcA): %v", err)
	}
	kA2, err := workerBuildKey(tcA)
	if err != nil {
		t.Fatalf("workerBuildKey(tcA) repeat: %v", err)
	}
	if kA1 != kA2 {
		t.Fatalf("workerBuildKey not deterministic: %q != %q", kA1, kA2)
	}
	if !strings.HasPrefix(kA1, tcA.Sanitized+"-") {
		t.Fatalf("workerBuildKey %q missing sanitized prefix", kA1)
	}
	kB, err := workerBuildKey(tcB)
	if err != nil {
		t.Fatalf("workerBuildKey(tcB): %v", err)
	}
	if kA1 == kB {
		t.Fatalf("workerBuildKey ignored toolchain digest change: %q", kA1)
	}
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

func TestWorkerCompilesCleanlyWithLean(t *testing.T) {
	if testing.Short() {
		t.Skip("skipping live Lean worker compilation in -short mode")
	}
	projDir := t.TempDir()
	const tcID = "leanprover/lean4:v4.36.0"
	if err := os.WriteFile(filepath.Join(projDir, "lean-toolchain"), []byte(tcID+"\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	ctx := context.Background()
	tc, err := toolchain.Resolve(ctx, projDir, toolchain.ResolveOptions{})
	if err != nil {
		skipWithoutLean(t, "skipping live Lean worker compile: %s not available: %v", tcID, err)
	}

	// Verify every Worker/*.lean module compiles with zero warnings and zero errors.
	checkDir := t.TempDir()
	pkgDir := filepath.Join(checkDir, "Worker")
	if err := os.MkdirAll(pkgDir, 0o700); err != nil {
		t.Fatal(err)
	}
	for _, mod := range workerModuleOrder {
		src, rErr := embeddedWorkerFS.ReadFile("src/Worker/" + mod + ".lean")
		if rErr != nil {
			t.Fatal(rErr)
		}
		if wErr := os.WriteFile(filepath.Join(pkgDir, mod+".lean"), src, 0o600); wErr != nil {
			t.Fatal(wErr)
		}
	}
	cleanEnv := append(toolchain.StripUnsafeToolchainEnv(os.Environ(), nil), "LEAN_PATH="+checkDir)
	for _, mod := range workerModuleOrder {
		cmd := exec.CommandContext(
			ctx,
			tc.Sysroot.BinLean(),
			"-R", checkDir,
			"-Dweak.compiler.postponeCompile=false",
			"-DwarningAsError=true",
			"-o", filepath.Join(pkgDir, mod+".olean"),
			"-c", filepath.Join(pkgDir, mod+".c"),
			filepath.Join(pkgDir, mod+".lean"),
		)
		cmd.Dir = checkDir
		cmd.Env = cleanEnv
		var out bytes.Buffer
		cmd.Stdout = &out
		cmd.Stderr = &out
		if runErr := cmd.Run(); runErr != nil {
			t.Fatalf("Worker/%s.lean compile failed: %v\n%s", mod, runErr, out.String())
		}
		if got := strings.TrimSpace(out.String()); got != "" {
			t.Fatalf("Worker/%s.lean emitted unexpected compiler output/warnings:\n%s", mod, got)
		}
	}

	// Verify EnsureWorkerBinary builds and caches an executable in an isolated temp dir.
	cacheDir := t.TempDir()
	bin1, err := EnsureWorkerBinary(ctx, cacheDir, tc)
	if err != nil {
		t.Fatalf("EnsureWorkerBinary (miss): %v", err)
	}
	if !fsutil.IsExecutableFile(bin1) {
		t.Fatalf("built worker binary is not executable: %s", bin1)
	}
	bin2, err := EnsureWorkerBinary(ctx, cacheDir, tc)
	if err != nil {
		t.Fatalf("EnsureWorkerBinary (hit): %v", err)
	}
	if bin1 != bin2 {
		t.Fatalf("cache hit path mismatch: %q != %q", bin1, bin2)
	}

	// Quick smoke check that the compiled native binary parses flags and rejects removed ones.
	bad := exec.CommandContext(ctx, bin1, "--audit-sorry-modules", "Foo")
	var badOut bytes.Buffer
	bad.Stdout = &badOut
	bad.Stderr = &badOut
	if runErr := bad.Run(); runErr == nil {
		t.Fatalf("expected removed --audit-sorry-modules flag to be rejected")
	}
	if !strings.Contains(badOut.String(), "unknown or incomplete argument: --audit-sorry-modules") {
		t.Fatalf("unexpected worker error output: %q", badOut.String())
	}

	// Verify --proof-cache-rpc is accepted by the CLI parser (stops at missing --sysroot).
	rpcFlag := exec.CommandContext(ctx, bin1, "--proof-cache-rpc")
	var rpcOut bytes.Buffer
	rpcFlag.Stdout = &rpcOut
	rpcFlag.Stderr = &rpcOut
	if runErr := rpcFlag.Run(); runErr == nil {
		t.Fatalf("expected missing --sysroot to exit non-zero")
	}
	if !strings.Contains(rpcOut.String(), "--sysroot is required") {
		t.Fatalf("unexpected --proof-cache-rpc error output: %q", rpcOut.String())
	}

	// Verify the one-shot worker serves init -> check and rejects a second check frame cleanly.
	outFile := filepath.Join(t.TempDir(), "worker-out.jsonl")
	oneShot := exec.CommandContext(ctx, bin1, "--sysroot", tc.Sysroot.String(), "--out-file", outFile)
	oneShot.Env = toolchain.StripUnsafeToolchainEnv(os.Environ(), nil)
	oneShot.Stdin = strings.NewReader(strings.Join([]string{
		`{"op":"init","is_module":false,"prelude":true,"imports":[],"local_arts":[],"semantic_opts":[]}`,
		`{"op":"check","req_id":1,"module":"Test","file_name":"Test.lean","content":"prelude\n","local_modules":[]}`,
		`{"op":"check","req_id":2,"module":"Test","file_name":"Test.lean","content":"prelude\n","local_modules":[]}`,
		`{"op":"shutdown"}`,
	}, "\n") + "\n")
	if out, runErr := oneShot.CombinedOutput(); runErr != nil {
		t.Fatalf("one-shot worker smoke run failed: %v\n%s", runErr, string(out))
	}
	framesRaw, err := os.ReadFile(outFile)
	if err != nil {
		t.Fatalf("read worker out file: %v", err)
	}
	framesStr := string(framesRaw)
	if !strings.Contains(framesStr, `"check already executed in this worker process"`) {
		t.Fatalf("expected second check rejection frame, got:\n%s", framesStr)
	}
	if strings.Contains(framesStr, `"retry_exclusive"`) {
		t.Fatalf("unexpected dead retry_exclusive key in worker response:\n%s", framesStr)
	}
}
