package worker

import (
	"bytes"
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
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
	strictTC, countFile := strictLeanToolchain(t, tc)
	bin1, err := EnsureWorkerBinary(ctx, cacheDir, strictTC)
	if err != nil {
		t.Fatalf("EnsureWorkerBinary (miss): %v", err)
	}
	if !fsutil.IsExecutableFile(bin1) {
		t.Fatalf("built worker binary is not executable: %s", bin1)
	}
	bin2, err := EnsureWorkerBinary(ctx, cacheDir, strictTC)
	if err != nil {
		t.Fatalf("EnsureWorkerBinary (hit): %v", err)
	}
	if bin1 != bin2 {
		t.Fatalf("cache hit path mismatch: %q != %q", bin1, bin2)
	}
	if countFile != "" {
		rawCount, err := os.ReadFile(countFile)
		if err != nil {
			t.Fatalf("read lean invocation log: %v", err)
		}
		if got := len(strings.Fields(string(rawCount))); got != len(workerModuleOrder) {
			t.Fatalf("expected %d lean invocations across miss+hit, got %d", len(workerModuleOrder), got)
		}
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

func strictLeanToolchain(t *testing.T, tc toolchain.Toolchain) (toolchain.Toolchain, string) {
	t.Helper()
	if runtime.GOOS == "windows" {
		return tc, ""
	}
	wrapSysroot := t.TempDir()
	binDir := filepath.Join(wrapSysroot, "bin")
	if err := os.MkdirAll(binDir, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(filepath.Join(tc.Sysroot.String(), "lib"), filepath.Join(wrapSysroot, "lib")); err != nil {
		t.Fatal(err)
	}
	countFile := filepath.Join(wrapSysroot, "lean-invocations.log")
	leanWrapper := fmt.Sprintf(`#!/bin/sh
printf '1\n' >> %s
out=$(%s -DwarningAsError=true "$@" 2>&1)
status=$?
if [ -n "$out" ]; then
  printf '%%s\n' "$out" >&2
  if [ "$status" -eq 0 ]; then
    exit 1
  fi
fi
exit "$status"
`, shSingleQuote(countFile), shSingleQuote(tc.Sysroot.BinLean()))
	if err := os.WriteFile(filepath.Join(binDir, "lean"), []byte(leanWrapper), 0o700); err != nil {
		t.Fatal(err)
	}
	leancWrapper := fmt.Sprintf("#!/bin/sh\nexec %s \"$@\"\n", shSingleQuote(tc.Sysroot.BinLeanc()))
	if err := os.WriteFile(filepath.Join(binDir, "leanc"), []byte(leancWrapper), 0o700); err != nil {
		t.Fatal(err)
	}
	wrapped := tc
	wrapped.Sysroot = toolchain.SysrootDir(wrapSysroot)
	return wrapped, countFile
}

func shSingleQuote(s string) string {
	return "'" + strings.ReplaceAll(s, "'", `'\''`) + "'"
}

func TestWorkerBuildEnvScrubsHostVarsAndForcesEmptyLakeCacheDir(t *testing.T) {
	environ := []string{
		"PATH=/usr/bin:/bin",
		"HOME=/tmp/host-home",
		"LAKE_CACHE_DIR=/tmp/host-lake-cache",
		"LEAN_PATH=/evil/lean-path",
		"LEAN_SRC_PATH=/evil/src-path",
		"LEAN_SYSROOT=/evil/sysroot",
		"LAKE=/evil/lake",
		"LAKE_CONFIG=/evil/lakefile",
		"LEAN_FAST_DONOR=/tmp/donor",
		"LEAN_FAST_CACHE_DIR=/tmp/cache",
		"CFLAGS=-O0 -DPOISON",
		"LD_PRELOAD=/evil/preload.so",
		"UNRELATED_HOST_VAR=leak",
		"MY_SECRET_TOKEN=topsecret",
	}
	got := workerBuildEnv(environ, "/tmp/worker-build")
	envMap := make(map[string]string, len(got))
	for _, kv := range got {
		k, v, ok := strings.Cut(kv, "=")
		if ok {
			envMap[k] = v
		}
	}
	if envMap["PATH"] != "/usr/bin:/bin" || envMap["HOME"] != "/tmp/host-home" {
		t.Fatalf("expected allowlisted env vars preserved, got %v", envMap)
	}
	if val, ok := envMap["LAKE_CACHE_DIR"]; !ok || val != "" {
		t.Fatalf("expected LAKE_CACHE_DIR=\"\", got ok=%v val=%q", ok, val)
	}
	if envMap["LEAN_PATH"] != "/tmp/worker-build" {
		t.Fatalf("expected LEAN_PATH=/tmp/worker-build, got %q", envMap["LEAN_PATH"])
	}
	for _, forbidden := range []string{
		"LEAN_SRC_PATH",
		"LEAN_SYSROOT",
		"LAKE",
		"LAKE_CONFIG",
		"LEAN_FAST_DONOR",
		"LEAN_FAST_CACHE_DIR",
		"CFLAGS",
		"LD_PRELOAD",
		"UNRELATED_HOST_VAR",
		"MY_SECRET_TOKEN",
	} {
		if _, exists := envMap[forbidden]; exists {
			t.Fatalf("expected %q stripped from workerBuildEnv, got %v", forbidden, envMap)
		}
	}
}

func TestEnsureWorkerBinaryScrubsChildEnv(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("POSIX shell wrapper test")
	}
	fakeSysroot := t.TempDir()
	binDir := filepath.Join(fakeSysroot, "bin")
	libDir := filepath.Join(fakeSysroot, "lib", "lean")
	if err := os.MkdirAll(binDir, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(libDir, 0o700); err != nil {
		t.Fatal(err)
	}
	envDump := filepath.Join(t.TempDir(), "lean-env.txt")
	fakeLean := fmt.Sprintf(`#!/bin/sh
env > %s
while [ $# -gt 0 ]; do
  case "$1" in
    -o|-c)
      : > "$2"
      shift 2
      ;;
    *)
      shift
      ;;
  esac
done
`, shSingleQuote(envDump))
	fakeLeanc := `#!/bin/sh
out=""
while [ $# -gt 0 ]; do
  case "$1" in
    -o)
      out="$2"
      shift 2
      ;;
    *)
      shift
      ;;
  esac
done
printf '#!/bin/sh\nexit 0\n' > "$out"
chmod +x "$out"
`
	if err := os.WriteFile(filepath.Join(binDir, "lean"), []byte(fakeLean), 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(binDir, "leanc"), []byte(fakeLeanc), 0o700); err != nil {
		t.Fatal(err)
	}

	t.Setenv("LAKE_CACHE_DIR", "/tmp/poison-lake-cache")
	t.Setenv("CFLAGS", "-DPOISON_HOST_FLAG")
	t.Setenv("UNRELATED_HOST_VAR", "should-not-leak")
	t.Setenv("MY_SECRET_TOKEN", "secret-val")
	t.Setenv("LEAN_FAST_DONOR", "/tmp/donor")

	tc := toolchain.Toolchain{
		RawID:     "fake/lean4:env-test",
		Sanitized: "fake--lean4---env-test",
		Digest:    fsutil.Hash256{9, 8, 7},
		Sysroot:   toolchain.SysrootDir(fakeSysroot),
	}
	if _, err := EnsureWorkerBinary(context.Background(), t.TempDir(), tc); err != nil {
		t.Fatalf("EnsureWorkerBinary: %v", err)
	}
	raw, err := os.ReadFile(envDump)
	if err != nil {
		t.Fatalf("read env dump: %v", err)
	}
	gotEnv := make(map[string]string)
	for _, line := range strings.Split(string(raw), "\n") {
		if k, v, ok := strings.Cut(line, "="); ok {
			gotEnv[k] = v
		}
	}
	if v, ok := gotEnv["LAKE_CACHE_DIR"]; !ok || v != "" {
		t.Fatalf("expected LAKE_CACHE_DIR=\"\", got ok=%v v=%q", ok, v)
	}
	for _, forbidden := range []string{"CFLAGS", "UNRELATED_HOST_VAR", "MY_SECRET_TOKEN", "LEAN_FAST_DONOR"} {
		if _, exists := gotEnv[forbidden]; exists {
			t.Fatalf("expected host var %q scrubbed from EnsureWorkerBinary child env", forbidden)
		}
	}
}
