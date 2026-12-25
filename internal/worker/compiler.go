package worker

import (
	"bytes"
	"context"
	"crypto/sha256"
	"embed"
	"encoding/hex"
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"sort"
	"strings"
	"time"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

//go:embed src/worker_io.c
var embeddedWorkerCSupport []byte

//go:embed src/Worker/*.lean
var embeddedWorkerFS embed.FS

var workerModuleOrder = []string{
	"Crypto",
	"Hashing",
	"ProofCache",
	"LinterAudit",
	"Elab",
	"Main",
}

// EnsureWorkerBinary returns the compiled path to the cached `lean-fast-worker` native binary
// for tc, compiling the modular `Worker/*.lean` sources on cache miss under a file lock.
func EnsureWorkerBinary(ctx context.Context, cacheRoot string, tc toolchain.Toolchain) (string, error) {
	return ensureWorkerBinary(ctx, cacheRoot, tc, nil, false)
}

func ensureWorkerBinary(ctx context.Context, cacheRoot string, tc toolchain.Toolchain, extraLeanFlags []string, rejectOutput bool) (string, error) {
	resolvedCache, err := fsutil.ResolveCacheDir(cacheRoot)
	if err != nil {
		return "", fmt.Errorf("resolve cache root: %w", err)
	}
	key, err := workerBuildKey(tc, extraLeanFlags...)
	if err != nil {
		return "", err
	}
	tcDir := filepath.Join(resolvedCache, "toolchains", key)
	if err := os.MkdirAll(tcDir, 0o700); err != nil {
		return "", fmt.Errorf("create toolchain cache dir: %w", err)
	}
	binPath := filepath.Join(tcDir, workerExeName())
	if fsutil.IsExecutableFile(binPath) {
		return binPath, nil
	}

	unlock, err := fsutil.AcquireFileLock(ctx, filepath.Join(tcDir, "build.lock"))
	if err != nil {
		return "", fmt.Errorf("lock worker build: %w", err)
	}
	defer unlock()

	if fsutil.IsExecutableFile(binPath) {
		return binPath, nil
	}

	tmpBuildDir, err := os.MkdirTemp(tcDir, ".build-worker-*")
	if err != nil {
		return "", fmt.Errorf("create temp worker build dir: %w", err)
	}
	defer func() { _ = os.RemoveAll(tmpBuildDir) }()

	pkgDir := filepath.Join(tmpBuildDir, "Worker")
	if err := os.MkdirAll(pkgDir, 0o700); err != nil {
		return "", fmt.Errorf("create worker package dir: %w", err)
	}
	for _, mod := range workerModuleOrder {
		srcBytes, err := embeddedWorkerFS.ReadFile("src/Worker/" + mod + ".lean")
		if err != nil {
			return "", fmt.Errorf("read embedded Worker/%s.lean: %w", mod, err)
		}
		if err := os.WriteFile(filepath.Join(pkgDir, mod+".lean"), srcBytes, 0o600); err != nil {
			return "", fmt.Errorf("write Worker/%s.lean: %w", mod, err)
		}
	}

	cSupportFile := filepath.Join(tmpBuildDir, "worker_io.c")
	if err := os.WriteFile(cSupportFile, embeddedWorkerCSupport, 0o600); err != nil {
		return "", fmt.Errorf("write worker_io.c: %w", err)
	}

	cleanEnv := append(toolchain.StripUnsafeToolchainEnv(os.Environ(), nil), "LEAN_PATH="+tmpBuildDir)
	cFiles := make([]string, 0, len(workerModuleOrder)+1)
	cFiles = append(cFiles, cSupportFile)

	for _, mod := range workerModuleOrder {
		srcFile := filepath.Join(pkgDir, mod+".lean")
		oleanFile := filepath.Join(pkgDir, mod+".olean")
		cFile := filepath.Join(pkgDir, mod+".c")
		leanArgs := make([]string, 0, 8+len(extraLeanFlags))
		leanArgs = append(leanArgs, "-R", tmpBuildDir, "-Dweak.compiler.postponeCompile=false")
		leanArgs = append(leanArgs, extraLeanFlags...)
		leanArgs = append(leanArgs, "-o", oleanFile, "-c", cFile, srcFile)
		cmd := exec.CommandContext(ctx, tc.Sysroot.BinLean(), leanArgs...)
		cmd.Dir = tmpBuildDir
		cmd.Env = cleanEnv
		var out bytes.Buffer
		cmd.Stdout = &out
		cmd.Stderr = &out
		if err := cmd.Run(); err != nil {
			return "", fmt.Errorf("compile Worker/%s.lean for %s: %w: %s", mod, tc.RawID, err, strings.TrimSpace(out.String()))
		}
		if rejectOutput && strings.TrimSpace(out.String()) != "" {
			return "", fmt.Errorf("Worker/%s.lean emitted unexpected compiler output/warnings:\n%s", mod, strings.TrimSpace(out.String()))
		}
		cFiles = append(cFiles, cFile)
	}

	tmpBin := filepath.Join(tcDir, fmt.Sprintf(".%s.tmp.%d.%d", workerExeName(), os.Getpid(), time.Now().UnixNano()))
	defer func() { _ = os.Remove(tmpBin) }()

	libDir := string(tc.Sysroot.LibLeanDir())
	leancArgs := append([]string{"-O3"}, cFiles...)
	leancArgs = append(leancArgs,
		"-L"+libDir,
		"-lleanshared",
		"-Wl,-rpath,"+libDir,
	)
	switch runtime.GOOS {
	case "darwin":
		leancArgs = append(leancArgs, "-Wl,-export_dynamic")
	case "windows":
	default:
		leancArgs = append(leancArgs, "-Wl,--export-dynamic")
	}
	leancArgs = append(leancArgs, "-o", tmpBin)

	leancCmd := exec.CommandContext(ctx, tc.Sysroot.BinLeanc(), leancArgs...)
	leancCmd.Dir = tmpBuildDir
	leancCmd.Env = cleanEnv
	var leancOut bytes.Buffer
	leancCmd.Stdout = &leancOut
	leancCmd.Stderr = &leancOut
	if err := leancCmd.Run(); err != nil {
		return "", fmt.Errorf("link lean-fast-worker for %s: %w: %s", tc.RawID, err, strings.TrimSpace(leancOut.String()))
	}

	if err := os.Chmod(tmpBin, 0o755); err != nil {
		return "", fmt.Errorf("chmod worker binary: %w", err)
	}
	if err := os.Rename(tmpBin, binPath); err != nil {
		return "", fmt.Errorf("publish worker binary: %w", err)
	}
	return binPath, nil
}

func workerBuildKey(tc toolchain.Toolchain, extraLeanFlags ...string) (string, error) {
	h := sha256.New()
	fsutil.WriteFramed(h, []byte("LFWBIN2"))
	fsutil.WriteFramed(h, tc.Digest[:])
	fsutil.WriteFramed(h, []byte(runtime.GOOS+"/"+runtime.GOARCH))
	fsutil.WriteFramed(h, embeddedWorkerCSupport)
	for _, flag := range extraLeanFlags {
		fsutil.WriteFramed(h, []byte("FLAG:"+flag))
	}

	var paths []string
	err := fs.WalkDir(embeddedWorkerFS, "src/Worker", func(p string, d fs.DirEntry, wErr error) error {
		if wErr != nil {
			return wErr
		}
		if !d.IsDir() {
			paths = append(paths, p)
		}
		return nil
	})
	if err != nil {
		return "", fmt.Errorf("walk embedded worker sources: %w", err)
	}
	sort.Strings(paths)
	for _, p := range paths {
		b, rErr := embeddedWorkerFS.ReadFile(p)
		if rErr != nil {
			return "", fmt.Errorf("read embedded %s: %w", p, rErr)
		}
		fsutil.WriteFramed(h, []byte(p))
		fsutil.WriteFramed(h, b)
	}
	sum := hex.EncodeToString(h.Sum(nil))
	return fmt.Sprintf("%s-%s", tc.Sanitized, sum[:16]), nil
}

func workerExeName() string {
	if runtime.GOOS == "windows" {
		return "lean-fast-worker.exe"
	}
	return "lean-fast-worker"
}
