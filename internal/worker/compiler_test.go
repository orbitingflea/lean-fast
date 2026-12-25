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
	elabSrc, err := embeddedWorkerFS.ReadFile("src/Worker/Elab.lean")
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(string(elabSrc), "snap? := none") {
		t.Fatal("Worker/Elab.lean must keep snap? := none to avoid retaining LSP snapshot trees")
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

	cacheDir := t.TempDir()
	bin1, err := ensureWorkerBinary(ctx, cacheDir, tc, []string{"-DwarningAsError=true"}, true)
	if err != nil {
		t.Fatalf("ensureWorkerBinary (miss, warningAsError): %v", err)
	}
	if !fsutil.IsExecutableFile(bin1) {
		t.Fatalf("built worker binary is not executable: %s", bin1)
	}
	bin2, err := ensureWorkerBinary(ctx, cacheDir, tc, []string{"-DwarningAsError=true"}, true)
	if err != nil {
		t.Fatalf("ensureWorkerBinary (hit): %v", err)
	}
	if bin1 != bin2 {
		t.Fatalf("cache hit path mismatch: %q != %q", bin1, bin2)
	}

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
	if !strings.Contains(string(framesRaw), `"check already executed in this worker process"`) {
		t.Fatalf("expected second check rejection frame, got:\n%s", string(framesRaw))
	}
}
