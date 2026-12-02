package deps

import (
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"strings"
	"sync"
	"time"
	"unicode/utf8"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

// CommandRunner executes a Lake subprocess inside workDir with env.
type CommandRunner func(ctx context.Context, bin string, args []string, workDir string, env []string) (stdout, stderr []byte, err error)

type fetchOptions struct {
	runner  CommandRunner
	lakeBin string
	env     []string
}

// Option customizes FetchDeps command execution, binary path, or environment.
type Option func(*fetchOptions)

// WithRunner replaces the subprocess executor used for `lake` commands.
func WithRunner(r CommandRunner) Option { return func(o *fetchOptions) { o.runner = r } }

// WithLakeBin overrides the `lake` binary path or executable name.
func WithLakeBin(bin string) Option { return func(o *fetchOptions) { o.lakeBin = bin } }

// WithEnv overrides the baseline environment passed to `lake` child processes.
func WithEnv(env []string) Option {
	return func(o *fetchOptions) { o.env = append([]string(nil), env...) }
}

// FetchDeps validates inputs, runs `lake script list` to materialize/verify
// pinned manifest packages (unless DryRun), scans imports from req.Targets (or
// project roots when empty), fetches remote-cached dependency roots via
// `lake exe cache get`, and optionally prunes non-proof external build files.
func FetchDeps(ctx context.Context, cfg abstract.Config, req abstract.FetchDepsRequest, opts ...Option) abstract.FetchDepsResult {
	start := time.Now()
	if ctx == nil {
		ctx = context.Background()
	}
	done := func(r abstract.FetchDepsResult, f *abstract.Failure) abstract.FetchDepsResult {
		r.Elapsed, r.Failure = time.Since(start), f
		return r
	}
	var fo fetchOptions
	for _, opt := range opts {
		if opt != nil {
			opt(&fo)
		}
	}
	if err := ctx.Err(); err != nil {
		return done(abstract.FetchDepsResult{}, toFailure(ctx, "fetch", err))
	}
	if _, _, err := checkDir(string(cfg.DepCacheDir), "dep cache", dirAllowMissing); err != nil {
		return done(abstract.FetchDepsResult{}, toFailure(ctx, "fetch", err))
	}
	projRoot, _, err := checkDir(string(cfg.ProjectDir), "project", dirRequire)
	if err != nil {
		return done(abstract.FetchDepsResult{}, toFailure(ctx, "fetch", err))
	}
	if len(req.Targets) > 0 {
		if _, err := validateTargets(ctx, projRoot, req.Targets); err != nil {
			return done(abstract.FetchDepsResult{}, toFailure(ctx, "fetch", err))
		}
	}

	var runner CommandRunner
	var lakeBin string
	var childEnv []string
	runLake := func(label string, checkCache bool, args ...string) *abstract.Failure {
		if runner == nil {
			base := fo.env
			if base == nil {
				base = os.Environ()
			}
			var eErr error
			if childEnv, eErr = buildLakeEnv(base, cfg.DepCacheDir); eErr != nil {
				return toFailure(ctx, label, eErr)
			}
			if fo.runner != nil {
				runner, lakeBin = fo.runner, strings.TrimSpace(fo.lakeBin)
				if lakeBin == "" {
					lakeBin = "lake"
				}
			} else if bin, bErr := resolveLakeBin(projRoot, strings.TrimSpace(fo.lakeBin), base); bErr != nil {
				return toFailure(ctx, label, bErr)
			} else {
				lakeBin = bin
				runner = func(c context.Context, b string, a []string, dir string, env []string) ([]byte, []byte, error) {
					so, se := &tailBuf{cap: 64 << 10}, &tailBuf{cap: 64 << 10}
					rErr := runCmd(c, b, a, dir, env, so, se)
					return so.bytes(), se.bytes(), rErr
				}
			}
		}
		out, errOut, rErr := runner(ctx, lakeBin, args, projRoot, childEnv)
		if rErr == nil {
			return nil
		}
		return classifyLakeErr(ctx, label, checkCache, rErr, out, errOut)
	}

	if !req.DryRun {
		hasManaged, mErr := validateManifest(ctx, projRoot)
		if mErr != nil {
			return done(abstract.FetchDepsResult{}, toFailure(ctx, "fetch", mErr))
		}
		if hasManaged {
			// Let Lake verify/check out pinned packages without modifying lake-manifest.json.
			if f := runLake("lake script list", false, "script", "list"); f != nil {
				return done(abstract.FetchDepsResult{}, f)
			}
		}
	}

	idx, roots, uncached, err := discoverBoundaries(ctx, projRoot, req.Targets)
	if err != nil {
		return done(abstract.FetchDepsResult{}, toFailure(ctx, "fetch", err))
	}
	res := abstract.FetchDepsResult{DependencyRoots: roots, UncachedPackages: uncached}
	if !req.DryRun && len(roots) > 0 {
		args := make([]string, 3, 3+len(roots))
		copy(args, []string{"exe", "cache", "get"})
		for _, r := range roots {
			args = append(args, string(r))
		}
		if f := runLake("lake exe cache get", true, args...); f != nil {
			return done(res, f)
		}
	}
	if req.DropNonProofFiles {
		reclaimed, _, pErr := pruneNonProofFiles(ctx, projRoot, idx, req.DryRun)
		res.ReclaimedMiB = bytesToMiB(reclaimed)
		if pErr != nil {
			return done(res, toFailure(ctx, "prune", pErr))
		}
	}
	return done(res, nil)
}

type tailBuf struct {
	mu        sync.Mutex
	data      []byte
	cap       int
	truncated bool
}

func (b *tailBuf) Write(p []byte) (int, error) {
	b.mu.Lock()
	defer b.mu.Unlock()
	if b.cap <= 0 || len(p) == 0 {
		return len(p), nil
	}
	if len(p) >= b.cap {
		b.truncated, b.data = b.truncated || len(p) > b.cap || len(b.data) > 0, append(b.data[:0], p[len(p)-b.cap:]...)
	} else if over := len(b.data) + len(p) - b.cap; over > 0 {
		b.truncated, b.data = true, append(b.data[:copy(b.data, b.data[over:])], p...)
	} else {
		b.data = append(b.data, p...)
	}
	return len(p), nil
}

func (b *tailBuf) bytes() []byte {
	b.mu.Lock()
	defer b.mu.Unlock()
	out := append([]byte(nil), b.data...)
	for b.truncated && len(out) > 0 && !utf8.RuneStart(out[0]) {
		out = out[1:]
	}
	return out
}

func envEq(a, b string) bool { return a == b || (runtime.GOOS == "windows" && strings.EqualFold(a, b)) }

func lookupEnv(env []string, key string) (val string, ok bool) {
	for _, kv := range env {
		if k, v, cut := strings.Cut(kv, "="); cut && envEq(k, key) {
			val, ok = v, true
		}
	}
	return val, ok
}

// buildLakeEnv clears LAKE_CACHE_DIR (disabling Lake 4.36 built-in cache),
// sets GIT_TERMINAL_PROMPT=0, and binds MATHLIB_CACHE_DIR to the cache dir.
func buildLakeEnv(base []string, depCacheDir abstract.DirPath) ([]string, error) {
	resolved, err := resolveDepCacheDir(depCacheDir, func(k string) (string, bool) { return lookupEnv(base, k) }, os.UserHomeDir)
	if err != nil {
		var de *depError
		if errors.As(err, &de) || strings.TrimSpace(string(depCacheDir)) != "" {
			return nil, err
		}
	}
	out, xdg := make([]string, 0, len(base)+4), ""
	for _, kv := range base {
		k, v, ok := strings.Cut(kv, "=")
		if !ok || envEq(k, "LAKE_CACHE_DIR") || envEq(k, "MATHLIB_CACHE_DIR") || envEq(k, "GIT_TERMINAL_PROMPT") {
			continue
		}
		if envEq(k, "XDG_CACHE_HOME") {
			xdg = strings.TrimSpace(v)
			continue
		}
		out = append(out, kv)
	}
	out = append(out, "LAKE_CACHE_DIR=", "GIT_TERMINAL_PROMPT=0")
	if resolved != "" {
		out = append(out, "MATHLIB_CACHE_DIR="+resolved)
	}
	if xdg != "" && !fsutil.ContainsNUL(xdg) {
		out = append(out, "XDG_CACHE_HOME="+absClean(xdg))
	}
	return out, nil
}

func resolveLakeBin(projRoot, explicit string, env []string) (string, error) {
	if fsutil.ContainsNUL(explicit) {
		return "", errInvalid("lake executable path contains NUL byte")
	}
	check := func(p string) (string, bool) {
		st, err := os.Stat(p)
		if err != nil || st.IsDir() || (runtime.GOOS != "windows" && st.Mode()&0o111 == 0) {
			return "", false
		}
		abs, err := filepath.Abs(p)
		return abs, err == nil
	}
	exeName := func(base string) string {
		if runtime.GOOS == "windows" && !strings.HasSuffix(strings.ToLower(base), ".exe") {
			return base + ".exe"
		}
		return base
	}
	look := func(name string) (string, bool) {
		pe, _ := lookupEnv(env, "PATH")
		if pe == "" {
			return "", false
		}
		for _, d := range filepath.SplitList(pe) {
			if d == "" {
				d = "."
			}
			if abs, ok := check(filepath.Join(d, name)); ok {
				return abs, true
			}
			if runtime.GOOS == "windows" {
				if abs, ok := check(filepath.Join(d, exeName(name))); ok {
					return abs, true
				}
			}
		}
		return "", false
	}
	if explicit != "" {
		if strings.ContainsAny(explicit, `/\`) {
			if abs, ok := check(explicit); ok {
				return abs, nil
			}
			return "", errMissing("lake executable %q not available", explicit)
		}
		if abs, ok := look(explicit); ok {
			return abs, nil
		}
		return "", errMissing("lake executable %q not found in PATH", explicit)
	}
	for d := filepath.Clean(projRoot); ; d = filepath.Dir(d) {
		if data, err := os.ReadFile(filepath.Join(d, "lean-toolchain")); err == nil {
			if id := toolchain.SanitizeToolchainID(fsutil.FirstNonEmptyLine(data)); isSafeSeg(id) {
				elan, _ := lookupEnv(env, "ELAN_HOME")
				if elan = strings.TrimSpace(elan); elan == "" {
					if h, ok := lookupEnv(env, "HOME"); ok && strings.TrimSpace(h) != "" {
						elan = filepath.Join(strings.TrimSpace(h), ".elan")
					} else if h, err := os.UserHomeDir(); err == nil && strings.TrimSpace(h) != "" {
						elan = filepath.Join(strings.TrimSpace(h), ".elan")
					}
				}
				if elan != "" {
					if abs, ok := check(filepath.Join(filepath.Clean(elan), "toolchains", id, "bin", exeName("lake"))); ok {
						return abs, nil
					}
				}
			}
			break
		}
		if filepath.Dir(d) == d {
			break
		}
	}
	if abs, ok := look("lake"); ok {
		return abs, nil
	}
	return "", errMissing("lake executable not found for toolchain or PATH")
}

func toFailure(ctx context.Context, label string, err error) *abstract.Failure {
	if errors.Is(err, context.Canceled) || errors.Is(ctx.Err(), context.Canceled) {
		return &abstract.Failure{Kind: abstract.ErrCanceled, Message: label + " canceled"}
	}
	if errors.Is(err, context.DeadlineExceeded) || errors.Is(ctx.Err(), context.DeadlineExceeded) {
		return &abstract.Failure{Kind: abstract.ErrTimedOut, Message: label + " timed out", Retryable: true}
	}
	var de *depError
	if errors.As(err, &de) {
		return &abstract.Failure{Kind: de.kind, Message: de.msg}
	}
	return &abstract.Failure{Kind: abstract.ErrOther, Message: err.Error()}
}

var unknownCacheExeRe = regexp.MustCompile("(?i)unknown executable (`cache`|'cache'|\"cache\"|cache(?:[^a-z0-9_-]|$))")

func classifyLakeErr(ctx context.Context, label string, checkCache bool, err error, stdout, stderr []byte) *abstract.Failure {
	if errors.Is(err, context.Canceled) || errors.Is(ctx.Err(), context.Canceled) ||
		errors.Is(err, context.DeadlineExceeded) || errors.Is(ctx.Err(), context.DeadlineExceeded) {
		return toFailure(ctx, label, err)
	}
	if errors.Is(err, exec.ErrNotFound) || errors.Is(err, os.ErrNotExist) {
		return &abstract.Failure{Kind: abstract.ErrMissingDep, Message: fmt.Sprintf("lake executable missing: %v", err)}
	}
	for _, stream := range [][]byte{stderr, stdout} {
		if checkCache && unknownCacheExeRe.Match(stream) {
			return &abstract.Failure{Kind: abstract.ErrMissingDep, Message: fmt.Sprintf("%s failed: %s", label, tailUTF8(stream))}
		}
	}
	for _, stream := range [][]byte{stderr, stdout} {
		if d := tailUTF8(stream); d != "" {
			return &abstract.Failure{Kind: abstract.ErrOther, Message: fmt.Sprintf("%s failed (%v): %s", label, err, d), Retryable: true}
		}
	}
	return &abstract.Failure{Kind: abstract.ErrOther, Message: fmt.Sprintf("%s failed: %v", label, err), Retryable: true}
}

func tailUTF8(raw []byte) string {
	s := strings.TrimSpace(string(raw))
	if len(s) <= 512 {
		return s
	}
	for s = s[len(s)-512:]; len(s) > 0 && !utf8.RuneStart(s[0]); s = s[1:] {
	}
	return "..." + s
}
