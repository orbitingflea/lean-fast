package leanfast

import (
	"context"
	"errors"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"strings"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/check"
	"github.com/orbitingflea/lean-fast/internal/deps"
	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/memgate"
	"github.com/orbitingflea/lean-fast/internal/rattlepolicy"
	"github.com/orbitingflea/lean-fast/internal/runner"
	"github.com/orbitingflea/lean-fast/internal/store"
	"github.com/orbitingflea/lean-fast/internal/tickets"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

const (
	bytesPerMiB   int64 = 1024 * 1024
	maxAllowedMiB       = math.MaxInt64 / bytesPerMiB
	execProbeWait       = 200 * time.Millisecond
)

// Check kernel-checks and lints Lean 4 files directly using one-shot workers
// coordinated via file locks under CacheDir (see abstract.CheckFn).
var Check abstract.CheckFn = runCheck

// Exec runs one command tree capped to MaxRamMiB, sharing the host RAM budget
// with active checks by default or draining under an exclusive lock when
// Exclusive is set or no RAM cap applies (see abstract.ExecFn).
var Exec abstract.ExecFn = runExec

// FetchDeps materializes dependencies via lake, scans imports, and fetches
// only the remote dependency slice targets import (see abstract.FetchDepsFn).
var FetchDeps abstract.FetchDepsFn = runFetchDeps

// Status reports live ticket reservations, host limits, and cache disk usage
// without modifying disk or starting any background process (see abstract.StatusFn).
var Status abstract.StatusFn = runStatus

// Clean reclaims requested CacheDir and DepCacheDir disk space under an
// exclusive lock, supporting DryRun previews (see abstract.CleanFn).
var Clean abstract.CleanFn = runClean

func runCheck(ctx context.Context, cfg abstract.Config, req abstract.CheckRequest) abstract.CheckResult {
	defer rattlepolicy.CloseIdle()
	if ctx == nil {
		return abstract.CheckResult{Failure: invalidInput("context must not be nil")}
	}
	return check.Check(ctx, cfg, req, check.WithBeforeSession(rejectExecCache))
}

func execFail(f *abstract.Failure) abstract.ExecResult {
	code := 2
	switch f.Kind {
	case abstract.ErrCanceled:
		code = 130
	case abstract.ErrTimedOut:
		code = 124
	}
	return abstract.ExecResult{ExitCode: code, Failure: f}
}

func runExec(ctx context.Context, cfg abstract.Config, req abstract.ExecRequest) abstract.ExecResult {
	defer rattlepolicy.CloseIdle()
	if fail := validateConfig(ctx, cfg, cfg.CacheDir, cfg.DepCacheDir); fail != nil {
		return execFail(fail)
	}
	if inExec() {
		return execFail(&abstract.Failure{
			Kind:    abstract.ErrRecursiveExec,
			Message: fmt.Sprintf("recursive exec rejected: %s is already set", runner.SentinelEnvVar),
		})
	}

	cacheDir, fail := resolveCacheDir(cfg.CacheDir)
	if fail != nil {
		return execFail(fail)
	}
	cfg.CacheDir = abstract.DirPath(cacheDir)
	hostCfg, err := tickets.LoadHostConfigContext(ctx, cacheDir)
	if err != nil {
		return execFail(classifyTicketsError(err))
	}

	if mg := memgate.Discover(ctx, os.Environ()); mg != nil {
		return runExecMemgate(ctx, cfg, req, hostCfg, mg)
	}

	defaultMaxRam, err := tickets.EffectiveDefaultExecRamMiB(hostCfg)
	if err != nil {
		return execFail(classifyTicketsError(err))
	}
	effectiveMaxRam := req.MaxRamMiB
	if effectiveMaxRam == 0 {
		effectiveMaxRam = defaultMaxRam
	}
	exclusive := req.Exclusive || effectiveMaxRam <= 0

	lockFn := func(context.Context) (runner.ReleaseFunc, error) {
		if exclusive {
			lease, lfail := acquireCacheExclusive(ctx, cacheDir, cfg.MaxQueueWait)
			if lfail != nil {
				return nil, &runner.FailureError{Failure: *lfail}
			}
			return func() { _ = lease.Release() }, nil
		}
		acquire := tickets.AcquireExec
		if memgate.InJob(os.Environ()) {
			acquire = tickets.AcquireJobExec
		}
		lease, _, lfail := acquire(ctx, cacheDir, effectiveMaxRam, cfg.MaxQueueWait)
		if lfail != nil {
			return nil, &runner.FailureError{Failure: *lfail}
		}
		return func() { _ = lease.Release() }, nil
	}

	return runner.Run(ctx, cfg, req,
		runner.WithDefaultMaxRamMiB(defaultMaxRam),
		runner.WithMaxTotalRamMiB(hostCfg.Limits.MaxTotalRamMiB),
		runner.WithLock(lockFn),
	)
}

func runExecMemgate(ctx context.Context, cfg abstract.Config, req abstract.ExecRequest, hostCfg tickets.HostConfig, mg *memgate.Client) abstract.ExecResult {
	if req.MaxRamMiB == 0 {
		st, err := mg.Status(ctx)
		if err != nil {
			if f := contextFailure(ctx.Err(), "exec"); f != nil {
				return execFail(f)
			}
			return execFail(&abstract.Failure{Kind: abstract.ErrOther, Message: fmt.Sprintf("query memgated budget: %v", err)})
		}
		memDefault := abstract.MiB(memgate.DefaultCapMiB(st))
		defCap := hostCfg.DefaultExecRamMiB
		if defCap == 0 {
			defCap = tickets.DefaultExecRamMiB
		}
		req.MaxRamMiB = min(defCap, memDefault)
	}
	claimBytes := int64(req.MaxRamMiB) * bytesPerMiB
	if req.MaxRamMiB < 0 || int64(req.MaxRamMiB) > maxAllowedMiB {
		claimBytes = 0
	}
	name := "lean-fast exec " + filepath.Base(req.Command)

	var claimedUnit string
	lockFn := func(context.Context) (runner.ReleaseFunc, error) {
		unit, release, f := acquireExecMemgate(ctx, string(cfg.CacheDir), cfg.MaxQueueWait, mg, claimBytes, name, req.Exclusive)
		if f != nil {
			return nil, &runner.FailureError{Failure: *f}
		}
		claimedUnit = unit
		return release, nil
	}

	return runner.Run(ctx, cfg, req,
		runner.WithSlice(memgate.Slice),
		runner.WithScopeUnitFunc(func() string { return claimedUnit }),
		runner.WithLock(lockFn),
	)
}

func acquireExecMemgate(ctx context.Context, cacheDir string, maxQueueWait time.Duration, mg *memgate.Client, claimBytes int64, name string, exclusive bool) (string, runner.ReleaseFunc, *abstract.Failure) {
	tryLocal := tickets.TryAcquireExecSlot
	acquireLocal := tickets.AcquireExecSlot
	if exclusive {
		tryLocal = tickets.TryAcquireExclusive
		acquireLocal = func(ctx context.Context, dir string, wait time.Duration) (*tickets.Lease, time.Duration, *abstract.Failure) {
			return tickets.AcquireExclusive(ctx, dir, wait)
		}
	}
	start := time.Now()
	remaining := func() time.Duration {
		if maxQueueWait <= 0 {
			return 0
		}
		if rem := maxQueueWait - time.Since(start); rem > 0 {
			return rem
		}
		return -1
	}
	timedOut := func() *abstract.Failure {
		return &abstract.Failure{
			Kind:      abstract.ErrQueueTimedOut,
			Message:   fmt.Sprintf("exec: queue wait timed out after %s", maxQueueWait),
			Retryable: true,
		}
	}
	both := func(claim *memgate.Lease, local *tickets.Lease) runner.ReleaseFunc {
		return func() {
			_ = claim.Release()
			_ = local.Release()
		}
	}
	for i := 0; ; i++ {
		rem := remaining()
		if i > 0 && rem < 0 {
			return "", nil, timedOut()
		}
		unit := memgate.NewUnitName()
		claim, _, f := mg.ClaimUnit(ctx, unit, claimBytes, rem, name)
		if f != nil {
			return "", nil, f
		}
		var local *tickets.Lease
		switch rem := remaining(); {
		case rem < 0:
			local, f = tryLocal(ctx, cacheDir)
		case rem == 0:
			local, _, f = acquireLocal(ctx, cacheDir, execProbeWait)
		default:
			local, _, f = acquireLocal(ctx, cacheDir, min(execProbeWait, rem))
		}
		if f == nil {
			return unit, both(claim, local), nil
		}
		_ = claim.Release()
		if f.Kind != abstract.ErrQueueTimedOut {
			return "", nil, f
		}
		rem = remaining()
		if rem < 0 {
			return "", nil, timedOut()
		}
		if local, _, f = acquireLocal(ctx, cacheDir, rem); f != nil {
			return "", nil, f
		}
		if remaining() < 0 {
			_ = local.Release()
			return "", nil, timedOut()
		}
		unit = memgate.NewUnitName()
		claim, _, f = mg.ClaimUnit(ctx, unit, claimBytes, -1, name)
		if f == nil {
			return unit, both(claim, local), nil
		}
		_ = local.Release()
		if f.Kind != abstract.ErrQueueTimedOut {
			return "", nil, f
		}
	}
}

func acquireCacheExclusive(ctx context.Context, cacheDir string, maxQueueWait time.Duration) (*tickets.Lease, *abstract.Failure) {
	if maxQueueWait > 0 || !memgate.InJob(os.Environ()) {
		lease, _, f := tickets.AcquireExclusive(ctx, cacheDir, maxQueueWait)
		return lease, f
	}
	lease, f := tickets.TryAcquireExclusive(ctx, cacheDir)
	if f != nil && f.Kind == abstract.ErrQueueTimedOut {
		f.Message = "cannot block indefinitely for exclusive cache lock inside MEMRUN_JOB while checks are active; retry or set max_queue_wait"
	}
	return lease, f
}

func runFetchDeps(ctx context.Context, cfg abstract.Config, req abstract.FetchDepsRequest) abstract.FetchDepsResult {
	if fail := validateConfig(ctx, cfg, cfg.CacheDir); fail != nil {
		return abstract.FetchDepsResult{Failure: fail}
	}
	return deps.FetchDeps(ctx, cfg, req)
}

func runStatus(ctx context.Context, cfg abstract.Config) abstract.StatusResult {
	defer rattlepolicy.CloseIdle()
	if fail := validateConfig(ctx, cfg, cfg.ProjectDir, cfg.CacheDir, cfg.DepCacheDir); fail != nil {
		return abstract.StatusResult{Failure: fail}
	}
	if fail := contextFailure(ctx.Err(), "status"); fail != nil {
		return abstract.StatusResult{Failure: fail}
	}

	cacheDir, fail := resolveCacheDir(cfg.CacheDir)
	if fail != nil {
		return abstract.StatusResult{Failure: fail}
	}
	depCacheDir, fail := resolveDepCacheDir(ctx, cfg.DepCacheDir)
	if fail != nil {
		return abstract.StatusResult{Failure: fail}
	}

	snap, err := tickets.InspectContext(ctx, cacheDir)
	if err != nil {
		return abstract.StatusResult{Failure: classifyTicketsError(err)}
	}
	res := abstract.StatusResult{
		ActiveChecks:    snap.ActiveChecks,
		ActiveExecs:     snap.ActiveExecs,
		ReservedRamMiB:  snap.ReservedRamMiB,
		ExclusiveActive: snap.ExclusiveActive,
		Limits:          snap.Limits,
	}

	if fail := contextFailure(ctx.Err(), "status"); fail != nil {
		return abstract.StatusResult{Failure: fail}
	}

	if stStats, err := store.StatusStatsOffline(ctx, cacheDir); err != nil {
		if !errors.Is(err, os.ErrNotExist) {
			return abstract.StatusResult{Failure: classifyStoreError(ctx, "status", err)}
		}
	} else {
		res.CacheDiskMiB = abstract.MiB(fsutil.BytesToMiBRound(stStats.CacheDiskBytes))
		res.CachedModules = stStats.CachedModules
		res.CachedProofs = stStats.CachedProofs
		res.EvictedTotal = stStats.EvictedTotal
		res.EvictedUnder24h = stStats.EvictedUnder24h
	}

	if fail := contextFailure(ctx.Err(), "status"); fail != nil {
		return abstract.StatusResult{Failure: fail}
	}

	depMiB, err := deps.DepCacheDiskMiB(depCacheDir)
	if err != nil {
		return abstract.StatusResult{Failure: classifyDepsError(ctx, "status", err)}
	}
	res.DepCacheDiskMiB = depMiB
	return res
}

func runClean(ctx context.Context, cfg abstract.Config, req abstract.CleanRequest) abstract.CleanResult {
	defer rattlepolicy.CloseIdle()
	if fail := validateConfig(ctx, cfg, cfg.ProjectDir, cfg.CacheDir, cfg.DepCacheDir); fail != nil {
		return abstract.CleanResult{Failure: fail}
	}
	if req.TrimDepCacheToMiB < 0 {
		return abstract.CleanResult{Failure: invalidInput("trim_dep_cache_to_mib must not be negative (got %d)", req.TrimDepCacheToMiB)}
	}
	if fail := contextFailure(ctx.Err(), "clean"); fail != nil {
		return abstract.CleanResult{Failure: fail}
	}

	hasCacheOp := req.RemoveProofs || req.RemoveModules || req.RemoveDeadWorktrees || req.CompactStorage
	hasDepOp := req.TrimDepCacheToMiB > 0
	if !hasCacheOp && !hasDepOp {
		return abstract.CleanResult{}
	}

	cacheDir, fail := resolveCacheDir(cfg.CacheDir)
	if fail != nil {
		return abstract.CleanResult{Failure: fail}
	}
	var depCacheDir abstract.DirPath
	if hasDepOp {
		depCacheDir, fail = resolveDepCacheDir(ctx, cfg.DepCacheDir)
		if fail != nil {
			return abstract.CleanResult{Failure: fail}
		}
	}

	depExists := req.DryRun
	if !req.DryRun {
		cacheExists, fail := dirExists(cacheDir, "cache_dir")
		if fail != nil {
			return abstract.CleanResult{Failure: fail}
		}
		if hasDepOp {
			depExists, fail = dirExists(string(depCacheDir), "dep_cache_dir")
			if fail != nil {
				return abstract.CleanResult{Failure: fail}
			}
		}
		if !cacheExists && !depExists {
			return abstract.CleanResult{}
		}
		if fail := rejectExecCache(cacheDir); fail != nil {
			return abstract.CleanResult{Failure: fail}
		}
		lease, acqFail := acquireCacheExclusive(ctx, cacheDir, cfg.MaxQueueWait)
		if acqFail != nil {
			return abstract.CleanResult{Failure: acqFail}
		}
		defer func() { _ = lease.Release() }()

		if fail := contextFailure(ctx.Err(), "clean"); fail != nil {
			return abstract.CleanResult{Failure: fail}
		}
	}

	opts := store.CleanOptions{
		RemoveProofs:        req.RemoveProofs,
		RemoveModules:       req.RemoveModules,
		RemoveDeadWorktrees: req.RemoveDeadWorktrees,
		Compact:             req.CompactStorage,
		DryRun:              req.DryRun,
	}

	var storeBytes int64
	var filesRemoved int
	var depReclaimedMiB abstract.MiB
	result := func(f *abstract.Failure) abstract.CleanResult {
		if req.DryRun && f != nil {
			return abstract.CleanResult{Failure: f}
		}
		return abstract.CleanResult{
			ReclaimedMiB: satAddMiB(abstract.MiB(fsutil.BytesToMiBRound(storeBytes)), depReclaimedMiB),
			FilesRemoved: filesRemoved,
			Failure:      f,
		}
	}

	if hasCacheOp {
		rep, err := cleanStore(ctx, cacheDir, opts)
		storeBytes = rep.ReclaimedBytes
		filesRemoved += rep.FilesRemoved
		if err != nil {
			return result(classifyStoreError(ctx, "clean", err))
		}
	}

	if hasDepOp && depExists {
		depMiB, depFiles, err := deps.TrimDepCache(ctx, depCacheDir, req.TrimDepCacheToMiB, req.DryRun)
		depReclaimedMiB = depMiB
		filesRemoved += depFiles
		if err != nil {
			return result(classifyDepsError(ctx, "clean", err))
		}
	}

	return result(nil)
}

func cleanStore(ctx context.Context, cacheDir string, opts store.CleanOptions) (store.CleanReport, error) {
	if opts.DryRun {
		rep, err := store.DryRunCleanOffline(ctx, cacheDir, opts)
		if errors.Is(err, os.ErrNotExist) {
			return store.CleanReport{}, nil
		}
		return rep, err
	}
	if _, err := os.Lstat(filepath.Join(cacheDir, store.DBFileName)); err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return store.CleanReport{}, nil
		}
		return store.CleanReport{}, err
	}
	st, err := store.Open(cacheDir)
	if err != nil {
		return store.CleanReport{}, err
	}
	rep, cleanErr := st.Clean(ctx, opts)
	closeErr := st.Close()
	if cleanErr != nil {
		return store.CleanReport{}, cleanErr
	}
	return rep, closeErr
}

func validateConfig(ctx context.Context, cfg abstract.Config, paths ...abstract.DirPath) *abstract.Failure {
	if ctx == nil {
		return invalidInput("context must not be nil")
	}
	if cfg.MaxQueueWait < 0 {
		return invalidInput("config max_queue_wait must not be negative (got %s)", cfg.MaxQueueWait)
	}
	for _, p := range paths {
		if fsutil.ContainsNUL(string(p)) {
			return invalidInput("config path contains NUL byte")
		}
	}
	return nil
}

func inExec() bool {
	v := strings.TrimSpace(os.Getenv(runner.SentinelEnvVar))
	return v != "" && v != "0"
}

func sameExistingDir(a, b string) bool {
	fa, err := os.Stat(a)
	if err != nil || !fa.IsDir() {
		return false
	}
	fb, err := os.Stat(b)
	return err == nil && fb.IsDir() && os.SameFile(fa, fb)
}

func rejectExecCache(cacheDir string) *abstract.Failure {
	locked := os.Getenv(runner.ExecCacheEnvVar)
	if locked == "" || !inExec() {
		return nil
	}
	if sameExistingDir(locked, cacheDir) || sameExistingDir(filepath.Join(locked, "tickets"), filepath.Join(cacheDir, "tickets")) {
		return &abstract.Failure{Kind: abstract.ErrRecursiveExec, Message: "parent exec holds a ticket on this cache directory"}
	}
	return nil
}

func resolveCacheDir(raw abstract.DirPath) (string, *abstract.Failure) {
	resolved, err := fsutil.ResolveCacheDir(string(raw))
	if err != nil {
		return "", invalidInput("resolve cache_dir: %v", err)
	}
	if fsutil.ContainsNUL(resolved) {
		return "", invalidInput("cache_dir contains NUL byte")
	}
	if _, fail := dirExists(resolved, "cache_dir"); fail != nil {
		return "", fail
	}
	canon, err := toolchain.CanonicalPathAllowMissingTail(resolved)
	if err != nil {
		return "", invalidInput("canonicalize cache_dir %q: %v", resolved, err)
	}
	return canon, nil
}

func resolveDepCacheDir(ctx context.Context, raw abstract.DirPath) (abstract.DirPath, *abstract.Failure) {
	if trimmed := strings.TrimSpace(string(raw)); trimmed != "" {
		return abstract.DirPath(trimmed), nil
	}
	dir, err := deps.DefaultDepCacheDir()
	if err != nil {
		return "", classifyDepsError(ctx, "resolve dep_cache_dir", err)
	}
	return dir, nil
}

func classifyStatError(path, label string, err error) *abstract.Failure {
	if errors.Is(err, os.ErrPermission) {
		return &abstract.Failure{Kind: abstract.ErrOther, Message: fmt.Sprintf("%s %q: %v", label, path, err)}
	}
	return invalidInput("%s %q: %v", label, path, err)
}

func dirExists(path, label string) (bool, *abstract.Failure) {
	clean := filepath.Clean(path)
	lfi, err := os.Lstat(clean)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return false, nil
		}
		return false, classifyStatError(path, label, err)
	}
	fi, err := os.Stat(clean)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) && lfi.Mode()&os.ModeSymlink != 0 {
			return false, invalidInput("%s %q is a broken symlink", label, path)
		}
		return false, classifyStatError(path, label, err)
	}
	if !fi.IsDir() {
		return false, invalidInput("%s %q is not a directory", label, path)
	}
	return true, nil
}

func satAddMiB(a, b abstract.MiB) abstract.MiB {
	if b <= 0 {
		return a
	}
	if int64(a) > math.MaxInt64-int64(b) {
		return abstract.MiB(math.MaxInt64)
	}
	return a + b
}

func invalidInput(format string, args ...any) *abstract.Failure {
	return &abstract.Failure{Kind: abstract.ErrInvalidInput, Message: fmt.Sprintf(format, args...)}
}

func contextFailure(err error, op string) *abstract.Failure {
	if err == nil {
		return nil
	}
	if errors.Is(err, context.DeadlineExceeded) {
		return &abstract.Failure{Kind: abstract.ErrTimedOut, Message: op + " timed out", Retryable: true}
	}
	if errors.Is(err, context.Canceled) {
		return &abstract.Failure{Kind: abstract.ErrCanceled, Message: op + " canceled"}
	}
	return nil
}

func classifyTicketsError(err error) *abstract.Failure {
	if f := contextFailure(err, "tickets"); f != nil {
		return f
	}
	if errors.Is(err, tickets.ErrInvalidInput) {
		return &abstract.Failure{Kind: abstract.ErrInvalidInput, Message: err.Error()}
	}
	return &abstract.Failure{Kind: abstract.ErrOther, Message: err.Error()}
}

func classifyStoreError(ctx context.Context, op string, err error) *abstract.Failure {
	if f := contextFailure(err, op); f != nil {
		return f
	}
	if f := contextFailure(ctx.Err(), op); f != nil {
		return f
	}
	if errors.Is(err, store.ErrInvalidPath) || errors.Is(err, store.ErrPathEscape) || errors.Is(err, store.ErrInvalidKey) {
		return &abstract.Failure{Kind: abstract.ErrInvalidInput, Message: err.Error()}
	}
	return &abstract.Failure{Kind: abstract.ErrOther, Message: err.Error()}
}

func classifyDepsError(ctx context.Context, op string, err error) *abstract.Failure {
	if kind, ok := deps.ErrorKind(err); ok {
		return &abstract.Failure{Kind: kind, Message: err.Error(), Retryable: kind == abstract.ErrTimedOut}
	}
	if f := contextFailure(ctx.Err(), op); f != nil {
		return f
	}
	return &abstract.Failure{Kind: abstract.ErrOther, Message: err.Error()}
}
