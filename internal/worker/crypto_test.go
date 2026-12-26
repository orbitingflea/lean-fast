package worker

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

func TestWorkerSHA256BindingContract(t *testing.T) {
	cryptoSrc, err := embeddedWorkerFS.ReadFile("src/Worker/Crypto.lean")
	if err != nil {
		t.Fatal(err)
	}
	src := string(cryptoSrc)
	if !strings.Contains(src, `@[extern "lean_fast_sha256"]`) {
		t.Fatal("Worker/Crypto.lean must expose sha256 via @[extern \"lean_fast_sha256\"]")
	}
	if !strings.Contains(src, "opaque sha256 (msg : @& ByteArray) : ByteArray") {
		t.Fatal("Worker/Crypto.lean sha256 must borrow its ByteArray input via @&")
	}
}

func TestWorkerSHA256KnownAnswersAndRandom(t *testing.T) {
	if testing.Short() {
		t.Skip("skipping live Lean sha256 test in -short mode")
	}
	projDir := t.TempDir()
	const tcID = "leanprover/lean4:v4.36.0"
	if err := os.WriteFile(filepath.Join(projDir, "lean-toolchain"), []byte(tcID+"\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	ctx := context.Background()
	tc, err := toolchain.Resolve(ctx, projDir, toolchain.ResolveOptions{})
	if err != nil {
		skipWithoutLean(t, "skipping live Lean sha256 test: %s not available: %v", tcID, err)
	}

	strictTC, _ := strictLeanToolchain(t, tc)
	buildDir := t.TempDir()
	pkgDir := filepath.Join(buildDir, "Worker")
	if err := os.MkdirAll(pkgDir, 0o700); err != nil {
		t.Fatal(err)
	}
	cryptoSrc, err := embeddedWorkerFS.ReadFile("src/Worker/Crypto.lean")
	if err != nil {
		t.Fatal(err)
	}
	cryptoLean := filepath.Join(pkgDir, "Crypto.lean")
	if err := os.WriteFile(cryptoLean, cryptoSrc, 0o600); err != nil {
		t.Fatal(err)
	}
	cSupportFile := filepath.Join(buildDir, "worker_io.c")
	if err := os.WriteFile(cSupportFile, embeddedWorkerCSupport, 0o600); err != nil {
		t.Fatal(err)
	}

	driverLean := filepath.Join(buildDir, "Main.lean")
	const driverSrc = `import Worker.Crypto

open LeanFastWorker

private def readU32BE (b : ByteArray) (off : Nat) : Nat :=
  (b[off]!.toNat <<< 24) |||
  (b[off + 1]!.toNat <<< 16) |||
  (b[off + 2]!.toNat <<< 8) |||
  b[off + 3]!.toNat

def main (args : List String) : IO Unit := do
  let some path := args.head? | throw <| IO.userError "missing input path"
  let raw ← IO.FS.readBinFile path
  let mut off := 0
  while off + 4 <= raw.size do
    let n := readU32BE raw off
    off := off + 4
    let msg := raw.extract off (off + n)
    off := off + n
    let d1 := sha256 msg
    let d2 := sha256 msg
    if d1.size != 32 || d1 != d2 || msg.size != n then
      throw <| IO.userError s!"sha256 contract violated for len={n}"
    IO.println (bytesToHex d1)
`
	if err := os.WriteFile(driverLean, []byte(driverSrc), 0o600); err != nil {
		t.Fatal(err)
	}

	cleanEnv := append(toolchain.StripUnsafeToolchainEnv(os.Environ(), nil), "LEAN_PATH="+buildDir)
	compileLean := func(srcFile, oleanFile, cFile string) {
		t.Helper()
		cmd := exec.CommandContext(
			ctx,
			strictTC.Sysroot.BinLean(),
			"-R", buildDir,
			"-Dweak.compiler.postponeCompile=false",
			"-o", oleanFile,
			"-c", cFile,
			srcFile,
		)
		cmd.Dir = buildDir
		cmd.Env = cleanEnv
		if out, runErr := cmd.CombinedOutput(); runErr != nil {
			t.Fatalf("compile %s: %v\n%s", filepath.Base(srcFile), runErr, string(out))
		}
	}

	cryptoC := filepath.Join(pkgDir, "Crypto.c")
	driverC := filepath.Join(buildDir, "Main.c")
	compileLean(cryptoLean, filepath.Join(pkgDir, "Crypto.olean"), cryptoC)
	compileLean(driverLean, filepath.Join(buildDir, "Main.olean"), driverC)

	binPath := filepath.Join(buildDir, "sha256-driver")
	if runtime.GOOS == "windows" {
		binPath += ".exe"
	}
	libDir := string(strictTC.Sysroot.LibLeanDir())
	leancArgs := []string{
		"-O3",
		cSupportFile,
		cryptoC,
		driverC,
		"-L" + libDir,
		"-lleanshared",
		"-Wl,-rpath," + libDir,
	}
	switch runtime.GOOS {
	case "darwin":
		leancArgs = append(leancArgs, "-Wl,-export_dynamic")
	case "windows":
	default:
		leancArgs = append(leancArgs, "-Wl,--export-dynamic")
	}
	leancArgs = append(leancArgs, "-o", binPath)

	linkCmd := exec.CommandContext(ctx, strictTC.Sysroot.BinLeanc(), leancArgs...)
	linkCmd.Dir = buildDir
	linkCmd.Env = cleanEnv
	if out, runErr := linkCmd.CombinedOutput(); runErr != nil {
		t.Fatalf("link sha256-driver: %v\n%s", runErr, string(out))
	}

	type testCase struct {
		name     string
		input    []byte
		expected string
	}
	cases := []testCase{
		{
			name:     "len0",
			input:    []byte{},
			expected: "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
		},
		{
			name:     "abc",
			input:    []byte("abc"),
			expected: "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
		},
		{
			name:     "len55",
			input:    bytes.Repeat([]byte{'a'}, 55),
			expected: "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318",
		},
		{
			name:     "len56",
			input:    []byte("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
			expected: "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
		},
		{
			name:     "len63",
			input:    bytes.Repeat([]byte{'a'}, 63),
			expected: "7d3e74a05d7db15bce4ad9ec0658ea98e3f06eeecf16b4c6fff2da457ddc2f34",
		},
		{
			name:     "len64",
			input:    bytes.Repeat([]byte{'a'}, 64),
			expected: "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb",
		},
		{
			name:     "len119",
			input:    bytes.Repeat([]byte{'a'}, 119),
			expected: "31eba51c313a5c08226adf18d4a359cfdfd8d2e816b13f4af952f7ea6584dcfb",
		},
		{
			name:     "len120",
			input:    bytes.Repeat([]byte{'a'}, 120),
			expected: "2f3d335432c70b580af0e8e1b3674a7c020d683aa5f73aaaedfdc55af904c21c",
		},
		{
			name:     "large1M",
			input:    bytes.Repeat([]byte{'a'}, 1_000_000),
			expected: "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0",
		},
	}

	rng := rand.New(rand.NewSource(20261226))
	for length := 0; length <= 136; length++ {
		buf := make([]byte, length)
		_, _ = rng.Read(buf)
		sum := sha256.Sum256(buf)
		cases = append(cases, testCase{
			name:     "rand-boundary",
			input:    buf,
			expected: hex.EncodeToString(sum[:]),
		})
	}
	for i := 0; i < 64; i++ {
		length := rng.Intn(8193)
		buf := make([]byte, length)
		_, _ = rng.Read(buf)
		sum := sha256.Sum256(buf)
		cases = append(cases, testCase{
			name:     "rand-medium",
			input:    buf,
			expected: hex.EncodeToString(sum[:]),
		})
	}

	var payload bytes.Buffer
	var lenBuf [4]byte
	for _, tcCase := range cases {
		sum := sha256.Sum256(tcCase.input)
		if got := hex.EncodeToString(sum[:]); got != tcCase.expected {
			t.Fatalf("test vector %s expected mismatch with Go crypto/sha256: %s != %s", tcCase.name, tcCase.expected, got)
		}
		binary.BigEndian.PutUint32(lenBuf[:], uint32(len(tcCase.input)))
		payload.Write(lenBuf[:])
		payload.Write(tcCase.input)
	}

	inputPath := filepath.Join(buildDir, "inputs.bin")
	if err := os.WriteFile(inputPath, payload.Bytes(), 0o600); err != nil {
		t.Fatal(err)
	}

	runCmd := exec.CommandContext(ctx, binPath, inputPath)
	runCmd.Env = cleanEnv
	out, err := runCmd.CombinedOutput()
	if err != nil {
		t.Fatalf("run sha256-driver: %v\n%s", err, string(out))
	}
	lines := strings.Split(strings.TrimSpace(string(out)), "\n")
	if len(lines) != len(cases) {
		t.Fatalf("expected %d digests, got %d", len(cases), len(lines))
	}
	for i, tcCase := range cases {
		got := strings.TrimSpace(lines[i])
		if got != tcCase.expected {
			t.Fatalf("case %d (%s, len=%d): got %s, want %s", i, tcCase.name, len(tcCase.input), got, tcCase.expected)
		}
	}
}
