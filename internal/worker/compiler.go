package worker

import (
	"bytes"
	"context"
	"crypto/sha256"
	"embed"
	"encoding/hex"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"sort"
	"strings"
	"sync"
	"syscall"
	"time"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/procutil"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

//go:embed src/worker_io.c
var embeddedWorkerCSupport []byte

//go:embed src/Worker/*.lean
var embeddedWorkerFS embed.FS

const maxParallelCJobs = 4

var workerModuleOrder = []string{
	"Crypto",
	"Compat",
	"SyntaxHash",
	"EnvHash",
	"LinterAudit",
	"ElabDeps",
	"Elab",
	"ProofCache",
	"Check",
	"Main",
}

// EnsureWorkerBinary returns the compiled path to the cached `lean-fast-worker` native binary
// for tc, compiling the modular `Worker/*.lean` sources on cache miss under a file lock.
func EnsureWorkerBinary(ctx context.Context, cacheRoot string, tc toolchain.Toolchain) (string, error) {
	resolvedCache, err := fsutil.ResolveCacheDir(cacheRoot)
	if err != nil {
		return "", fmt.Errorf("resolve cache root: %w", err)
	}
	key, err := workerBuildKey(tc)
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

	cleanEnv := workerBuildEnv(os.Environ(), tmpBuildDir)
	cFiles := make([]string, 0, len(workerModuleOrder)+1)
	cFiles = append(cFiles, cSupportFile)

	for _, mod := range workerModuleOrder {
		srcFile := filepath.Join(pkgDir, mod+".lean")
		oleanFile := filepath.Join(pkgDir, mod+".olean")
		cFile := filepath.Join(pkgDir, mod+".c")
		var out bytes.Buffer
		err := runWorkerCmd(
			ctx,
			tc.Sysroot.BinLean(),
			[]string{
				"-R", tmpBuildDir,
				"-Dweak.compiler.postponeCompile=false",
				"-o", oleanFile,
				"-c", cFile,
				srcFile,
			},
			tmpBuildDir,
			cleanEnv,
			&out,
		)
		if err != nil {
			return "", fmt.Errorf("compile Worker/%s.lean for %s: %w: %s", mod, tc.RawID, err, strings.TrimSpace(out.String()))
		}
		cFiles = append(cFiles, cFile)
	}

	objFiles, err := compileWorkerCFiles(ctx, tc, tmpBuildDir, cleanEnv, cFiles, workerCCompileJobs(len(cFiles)), runWorkerCmd)
	if err != nil {
		return "", err
	}

	tmpBin := filepath.Join(tcDir, fmt.Sprintf(".%s.tmp.%d.%d", workerExeName(), os.Getpid(), time.Now().UnixNano()))
	defer func() { _ = os.Remove(tmpBin) }()

	libDir := string(tc.Sysroot.LibLeanDir())
	leancArgs := append([]string(nil), objFiles...)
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

	var leancOut bytes.Buffer
	if err := runWorkerCmd(ctx, tc.Sysroot.BinLeanc(), leancArgs, tmpBuildDir, cleanEnv, &leancOut); err != nil {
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

func workerCCompileJobs(n int) int {
	if n <= 1 {
		return 1
	}
	return min(runtime.GOMAXPROCS(0), maxParallelCJobs, n)
}

func runWorkerCmd(ctx context.Context, bin string, args []string, workDir string, env []string, out io.Writer) error {
	mk := func(useProcGroup bool) *exec.Cmd {
		c := exec.CommandContext(ctx, bin, args...)
		c.Dir = workDir
		c.Env = env
		c.Stdout = out
		c.Stderr = out
		c.WaitDelay = 2 * time.Second
		if useProcGroup {
			procutil.ConfigureChildProc(c)
			if c.SysProcAttr != nil {
				c.Cancel = func() error {
					if err := procutil.KillGroup(c.Process); !errors.Is(err, os.ErrProcessDone) {
						return err
					}
					return nil
				}
			}
		}
		return c
	}
	cmd := mk(true)
	if cmd.SysProcAttr == nil {
		return cmd.Run()
	}
	if err := cmd.Start(); err != nil {
		var errno syscall.Errno
		if errors.As(err, &errno) && (errno == syscall.EPERM || errno == syscall.ENOSYS) {
			return mk(false).Run()
		}
		return err
	}
	pid := cmd.Process.Pid
	return procutil.WaitAndSweep(cmd, pid, procutil.ChildPGID(pid), nil)
}

func isCancelKillErr(err error) bool {
	if errors.Is(err, context.Canceled) || errors.Is(err, context.DeadlineExceeded) {
		return true
	}
	var exitErr *exec.ExitError
	return errors.As(err, &exitErr) && exitErr.ExitCode() < 0
}

type workerCmdRunner func(ctx context.Context, bin string, args []string, workDir string, env []string, out io.Writer) error

func compileWorkerCFiles(
	ctx context.Context,
	tc toolchain.Toolchain,
	tmpBuildDir string,
	cleanEnv []string,
	cFiles []string,
	maxJobs int,
	runCmd workerCmdRunner,
) ([]string, error) {
	objFiles := make([]string, len(cFiles))
	for i, cFile := range cFiles {
		objFiles[i] = strings.TrimSuffix(cFile, ".c") + ".o"
	}
	if len(cFiles) == 0 {
		return objFiles, nil
	}
	if maxJobs < 1 {
		maxJobs = 1
	}
	if maxJobs > len(cFiles) {
		maxJobs = len(cFiles)
	}

	compileCtx, cancel := context.WithCancel(ctx)
	defer cancel()

	jobs := make(chan int, len(cFiles))
	for i := len(cFiles) - 1; i >= 0; i-- {
		jobs <- i
	}
	close(jobs)

	realErrs := make([]error, len(cFiles))
	anyErrs := make([]error, len(cFiles))

	var wg sync.WaitGroup
	for range maxJobs {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for idx := range jobs {
				if compileCtx.Err() != nil {
					return
				}
				cFile := cFiles[idx]
				objFile := objFiles[idx]
				var out bytes.Buffer
				err := runCmd(
					compileCtx,
					tc.Sysroot.BinLeanc(),
					[]string{"-O3", "-c", cFile, "-o", objFile},
					tmpBuildDir,
					cleanEnv,
					&out,
				)
				if err == nil {
					continue
				}
				wasCanceled := compileCtx.Err() != nil
				relPath, relErr := filepath.Rel(tmpBuildDir, cFile)
				if relErr != nil {
					relPath = filepath.Base(cFile)
				}
				formatted := fmt.Errorf(
					"compile %s for %s: %w: %s",
					filepath.ToSlash(relPath),
					tc.RawID,
					err,
					strings.TrimSpace(out.String()),
				)
				anyErrs[idx] = formatted
				if !wasCanceled || (ctx.Err() == nil && runtime.GOOS != "windows" && !isCancelKillErr(err)) {
					realErrs[idx] = formatted
					cancel()
				}
			}
		}()
	}
	wg.Wait()

	for _, err := range realErrs {
		if err != nil {
			return nil, err
		}
	}
	if err := ctx.Err(); err != nil {
		return nil, fmt.Errorf("compile worker C sources for %s: %w", tc.RawID, err)
	}
	for _, err := range anyErrs {
		if err != nil {
			return nil, err
		}
	}
	return objFiles, nil
}

func workerBuildKey(tc toolchain.Toolchain) (string, error) {
	h := sha256.New()
	fsutil.WriteFramed(h, []byte("LFWBIN2"))
	fsutil.WriteFramed(h, tc.Digest[:])
	fsutil.WriteFramed(h, []byte(runtime.GOOS+"/"+runtime.GOARCH))
	fsutil.WriteFramed(h, embeddedWorkerCSupport)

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

func workerBuildEnv(environ []string, tmpBuildDir string) []string {
	clientEnv := toolchain.SanitizeClientEnv(environ, nil, nil)
	clientEnv["LAKE_CACHE_DIR"] = ""
	return append(toolchain.StripUnsafeToolchainEnv(nil, clientEnv), "LEAN_PATH="+tmpBuildDir)
}

func workerExeName() string {
	if runtime.GOOS == "windows" {
		return "lean-fast-worker.exe"
	}
	return "lean-fast-worker"
}
