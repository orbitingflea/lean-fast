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
	"github.com/orbitingflea/lean-fast/internal/runner"
	"github.com/orbitingflea/lean-fast/internal/store"
	"github.com/orbitingflea/lean-fast/internal/tickets"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

const bytesPerMiB int64 = 1024 * 1024

// Check kernel-checks and lints Lean 4 files directly using one-shot workers
// coordinated via file locks under CacheDir (see abstract.CheckFn).
var Check abstract.CheckFn = runCheck

// Exec waits for active checks to drain via an exclusive lock under CacheDir
// and runs one command tree capped to MaxRamMiB (see abstract.ExecFn).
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
	if ctx == nil {
		return abstract.CheckResult{Failure: invalidInput("context must not be nil")}
	}
	if fail := rejectExecCache(cfg.CacheDir); fail != nil {
		return abstract.CheckResult{Failure: fail}
	}
	return check.Check(ctx, cfg, req)
}

func runExec(ctx context.Context, cfg abstract.Config, req abstract.ExecRequest) abstract.ExecResult {
	// Fail fast before resolving CacheDir or reading host.json so negative queue
	// waits and nested exec invocations do not touch disk or fail with unrelated
	// host.json errors (runner.Run enforces the same invariants defensively).
	if fail := validateConfig(ctx, cfg, rejectNestedExec, cfg.CacheDir, cfg.DepCacheDir); fail != nil {
		return abstract.ExecResult{ExitCode: 2, Failure: fail}
	}

	cacheDir, fail := resolveCacheDir(cfg.CacheDir)
	if fail != nil {
		return abstract.ExecResult{ExitCode: 2, Failure: fail}
	}
	cfg.CacheDir = abstract.DirPath(cacheDir)
	limits, err := tickets.LoadHostLimits(cacheDir)
	if err != nil {
		return abstract.ExecResult{ExitCode: 2, Failure: classifyTicketsError(err)}
	}

	if mg := memgate.Discover(ctx, os.Environ()); mg != nil {
		return runExecMemgate(ctx, cfg, req, mg)
	}

	// Pass the caller ctx (not runner's inner queue-timeout ctx) to
	// AcquireExclusive so queue expiry returns ErrQueueTimedOut instead of
	// racing with lockCtx deadline cancellation (ErrTimedOut).
	lockFn := func(_ context.Context, _ runner.LockInfo) (runner.ReleaseFunc, error) {
		lease, lfail := acquireCacheExclusive(ctx, cacheDir, cfg.MaxQueueWait)
		if lfail != nil {
			return nil, &runner.FailureError{Failure: *lfail}
		}
		return func() { _ = lease.Release() }, nil
	}

	return runner.Run(
		ctx,
		cfg,
		req,
		runner.WithDefaultMaxRamMiB(limits.MaxTotalRamMiB),
		runner.WithLock(lockFn),
	)
}

// runExecMemgate runs req with memgated as the RAM arbiter instead of host
// max_total_ram_mib. MaxRamMiB == 0 defaults to memgated's current max claim.
// The lock holds both a memgated claim and the exclusive cache ticket and
// releases the claim first after the scope is reaped (see acquireExecMemgate).
func runExecMemgate(ctx context.Context, cfg abstract.Config, req abstract.ExecRequest, mg *memgate.Client) abstract.ExecResult {
	if req.MaxRamMiB == 0 {
		st, err := mg.Status(ctx)
		if err != nil {
			if f := failureFromContext(ctx, "exec"); f != nil {
				return abstract.ExecResult{ExitCode: 2, Failure: f}
			}
			return abstract.ExecResult{ExitCode: 2, Failure: &abstract.Failure{
				Kind:    abstract.ErrOther,
				Message: fmt.Sprintf("query memgated budget: %v", err),
			}}
		}
		req.MaxRamMiB = abstract.MiB(memgate.DefaultCapMiB(st))
	}
	claimBytes := int64(req.MaxRamMiB) * bytesPerMiB
	if req.MaxRamMiB < 0 || int64(req.MaxRamMiB) > math.MaxInt64/bytesPerMiB {
		claimBytes = 0 // runner.Run rejects these before calling the lock.
	}
	name := "lean-fast exec " + filepath.Base(req.Command)

	var claimedUnit string
	lockFn := func(context.Context, runner.LockInfo) (runner.ReleaseFunc, error) {
		unit, release, f := acquireExecMemgate(ctx, string(cfg.CacheDir), cfg.MaxQueueWait, mg, claimBytes, name)
		if f != nil {
			return nil, &runner.FailureError{Failure: *f}
		}
		claimedUnit = unit
		return release, nil
	}

	return runner.Run(
		ctx,
		cfg,
		req,
		runner.WithSlice(memgate.Slice),
		runner.WithScopeUnitFunc(func() string { return claimedUnit }),
		runner.WithLock(lockFn),
	)
}

// execProbeWait bounds how long exec holds an admitted memgated claim while it
// waits for the exclusive cache ticket.
const execProbeWait = 200 * time.Millisecond

// acquireExecMemgate takes a memgated claim and the exclusive cache ticket
// without ever waiting in one queue while holding the other for long, and
// returns the claimed scope unit. Each claim uses a fresh unit name, since
// memgated keeps killing a released unit for a moment.
//
//  1. Queue in memgated holding no cache ticket.
//  2. Wait up to execProbeWait for the exclusive ticket.
//  3. If check sessions still hold the cache, they may need memgated RAM to
//     finish, so release the claim and wait for the exclusive ticket alone.
//  4. Claim again without queuing. If memgated is busy, release the ticket and
//     go back to step 1.
//
// maxQueueWait > 0 bounds the whole wait (retryable ErrQueueTimedOut).
func acquireExecMemgate(ctx context.Context, cacheDir string, maxQueueWait time.Duration, mg *memgate.Client, claimBytes int64, name string) (string, runner.ReleaseFunc, *abstract.Failure) {
	start := time.Now()
	// remaining returns the wait budget left: 0 when unbounded, < 0 when spent.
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
	both := func(claim *memgate.Lease, excl *tickets.Lease) runner.ReleaseFunc {
		return func() {
			_ = claim.Release()
			_ = excl.Release()
		}
	}
	for i := 0; ; i++ {
		// 1.
		rem := remaining()
		if i > 0 && rem < 0 {
			return "", nil, timedOut()
		}
		unit := memgate.NewUnitName()
		claim, _, f := mg.ClaimUnit(ctx, unit, claimBytes, rem, name)
		if f != nil {
			return "", nil, f
		}
		// 2.
		var excl *tickets.Lease
		switch rem := remaining(); {
		case rem < 0:
			excl, f = tickets.TryAcquireExclusive(ctx, cacheDir)
		case rem == 0:
			excl, _, f = tickets.AcquireExclusive(ctx, cacheDir, execProbeWait)
		default:
			excl, _, f = tickets.AcquireExclusive(ctx, cacheDir, min(execProbeWait, rem))
		}
		if f == nil {
			return unit, both(claim, excl), nil
		}
		_ = claim.Release()
		if f.Kind != abstract.ErrQueueTimedOut {
			return "", nil, f
		}
		// 3.
		rem = remaining()
		if rem < 0 {
			return "", nil, timedOut()
		}
		if excl, _, f = tickets.AcquireExclusive(ctx, cacheDir, rem); f != nil {
			return "", nil, f
		}
		// 4.
		if remaining() < 0 {
			_ = excl.Release()
			return "", nil, timedOut()
		}
		unit = memgate.NewUnitName()
		claim, _, f = mg.ClaimUnit(ctx, unit, claimBytes, -1, name)
		if f == nil {
			return unit, both(claim, excl), nil
		}
		_ = excl.Release()
		if f.Kind != abstract.ErrQueueTimedOut {
			return "", nil, f
		}
	}
}

// acquireCacheExclusive takes the exclusive cache ticket. Inside a memrun job
// with no queue bound it does not wait: the job holds memgated RAM that an
// active check session may be queued for, so waiting for that session to
// drain could deadlock.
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
	if fail := validateConfig(ctx, cfg, nil); fail != nil {
		return abstract.FetchDepsResult{Failure: fail}
	}
	if containsNUL(string(cfg.CacheDir)) {
		return abstract.FetchDepsResult{Failure: invalidInput("config cache_dir contains NUL byte")}
	}
	return deps.FetchDeps(ctx, cfg, req)
}

func runStatus(ctx context.Context, cfg abstract.Config) abstract.StatusResult {
	if fail := validateConfig(ctx, cfg, nil, cfg.ProjectDir, cfg.CacheDir, cfg.DepCacheDir); fail != nil {
		return abstract.StatusResult{Failure: fail}
	}
	if fail := failureFromContext(ctx, "status"); fail != nil {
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

	snap, err := tickets.Inspect(cacheDir)
	if err != nil {
		return abstract.StatusResult{Failure: classifyTicketsError(err)}
	}
	res := abstract.StatusResult{
		ActiveChecks:    snap.ActiveChecks,
		ReservedRamMiB:  snap.ReservedRamMiB,
		ExclusiveActive: snap.ExclusiveActive,
		Limits:          snap.Limits,
	}

	if fail := failureFromContext(ctx, "status"); fail != nil {
		return abstract.StatusResult{Failure: fail}
	}

	stStats, err := store.StatusStatsOffline(ctx, cacheDir)
	if err != nil {
		if !errors.Is(err, os.ErrNotExist) {
			return abstract.StatusResult{Failure: classifyStoreError(ctx, "status", err)}
		}
	} else {
		res.CacheDiskMiB = bytesToMiB(stStats.CacheDiskBytes)
		res.CachedModules = stStats.CachedModules
		res.CachedProofs = stStats.CachedProofs
		res.EvictedTotal = stStats.EvictedTotal
		res.EvictedUnder24h = stStats.EvictedUnder24h
	}

	if fail := failureFromContext(ctx, "status"); fail != nil {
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
	checkTrim := func() *abstract.Failure {
		if req.TrimDepCacheToMiB < 0 {
			return invalidInput("trim_dep_cache_to_mib must not be negative (got %d)", req.TrimDepCacheToMiB)
		}
		return nil
	}
	if fail := validateConfig(ctx, cfg, checkTrim, cfg.ProjectDir, cfg.CacheDir, cfg.DepCacheDir); fail != nil {
		return abstract.CleanResult{Failure: fail}
	}
	if fail := failureFromContext(ctx, "clean"); fail != nil {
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

	opts := store.CleanOptions{
		RemoveProofs:        req.RemoveProofs,
		RemoveModules:       req.RemoveModules,
		RemoveDeadWorktrees: req.RemoveDeadWorktrees,
		Compact:             req.CompactStorage,
		DryRun:              req.DryRun,
	}

	var (
		storeBytes      int64
		filesRemoved    int
		depReclaimedMiB abstract.MiB
	)

	if req.DryRun {
		if hasCacheOp {
			rep, err := store.DryRunCleanOffline(ctx, cacheDir, opts)
			if err != nil {
				if !errors.Is(err, os.ErrNotExist) {
					return abstract.CleanResult{Failure: classifyStoreError(ctx, "clean", err)}
				}
			} else {
				storeBytes = satAddInt64(storeBytes, rep.ReclaimedBytes)
				filesRemoved += rep.FilesRemoved
			}
		}
		if hasDepOp {
			depMiB, depFiles, err := deps.TrimDepCache(ctx, depCacheDir, req.TrimDepCacheToMiB, true)
			if err != nil {
				return abstract.CleanResult{Failure: classifyDepsError(ctx, "clean", err)}
			}
			depReclaimedMiB = depMiB
			filesRemoved += depFiles
		}
		return abstract.CleanResult{
			ReclaimedMiB: satAddMiB(bytesToMiB(storeBytes), depReclaimedMiB),
			FilesRemoved: filesRemoved,
		}
	}

	cacheExists, fail := dirExists(cacheDir, "cache_dir")
	if fail != nil {
		return abstract.CleanResult{Failure: fail}
	}
	depExists := false
	if hasDepOp {
		depExists, fail = dirExists(string(depCacheDir), "dep_cache_dir")
		if fail != nil {
			return abstract.CleanResult{Failure: fail}
		}
	}
	if !cacheExists && !depExists {
		return abstract.CleanResult{}
	}

	if fail := rejectExecCache(abstract.DirPath(cacheDir)); fail != nil {
		return abstract.CleanResult{Failure: fail}
	}
	lease, acqFail := acquireCacheExclusive(ctx, cacheDir, cfg.MaxQueueWait)
	if acqFail != nil {
		return abstract.CleanResult{Failure: acqFail}
	}
	defer func() {
		_ = lease.Release()
	}()

	if fail := failureFromContext(ctx, "clean"); fail != nil {
		return abstract.CleanResult{Failure: fail}
	}

	result := func(f *abstract.Failure) abstract.CleanResult {
		return abstract.CleanResult{
			ReclaimedMiB: satAddMiB(bytesToMiB(storeBytes), depReclaimedMiB),
			FilesRemoved: filesRemoved,
			Failure:      f,
		}
	}

	if hasCacheOp {
		dbPath := filepath.Join(cacheDir, store.DBFileName)
		if _, err := os.Lstat(dbPath); err == nil {
			st, oErr := store.Open(cacheDir)
			if oErr != nil {
				return result(classifyStoreError(ctx, "clean", oErr))
			}
			rep, cErr := st.Clean(ctx, opts)
			closeErr := st.Close()
			if cErr != nil {
				return result(classifyStoreError(ctx, "clean", cErr))
			}
			storeBytes = satAddInt64(storeBytes, rep.ReclaimedBytes)
			filesRemoved += rep.FilesRemoved
			if closeErr != nil {
				return result(classifyStoreError(ctx, "clean", closeErr))
			}
		} else if !errors.Is(err, os.ErrNotExist) {
			return result(classifyStoreError(ctx, "clean", err))
		}
	}

	if hasDepOp && depExists {
		depMiB, depFiles, err := deps.TrimDepCache(ctx, depCacheDir, req.TrimDepCacheToMiB, false)
		depReclaimedMiB = depMiB
		filesRemoved += depFiles
		if err != nil {
			return result(classifyDepsError(ctx, "clean", err))
		}
	}

	return result(nil)
}

// validateConfig runs the shared fail-fast boundary checks in order: nil ctx,
// negative MaxQueueWait, extra (when non-nil), then a NUL byte in any of paths.
func validateConfig(ctx context.Context, cfg abstract.Config, extra func() *abstract.Failure, paths ...abstract.DirPath) *abstract.Failure {
	if ctx == nil {
		return invalidInput("context must not be nil")
	}
	if cfg.MaxQueueWait < 0 {
		return invalidInput("config max_queue_wait must not be negative (got %s)", cfg.MaxQueueWait)
	}
	if extra != nil {
		if fail := extra(); fail != nil {
			return fail
		}
	}
	for _, p := range paths {
		if containsNUL(string(p)) {
			return invalidInput("config path contains NUL byte")
		}
	}
	return nil
}

func inExec() bool {
	v := strings.TrimSpace(os.Getenv(runner.SentinelEnvVar))
	return v != "" && v != "0"
}

func rejectExecCache(raw abstract.DirPath) *abstract.Failure {
	locked := os.Getenv(runner.ExecCacheEnvVar)
	if locked == "" || !inExec() {
		return nil
	}
	requested, err := fsutil.ResolveCacheDir(string(raw))
	if err != nil {
		return nil
	}
	parent, err := os.Stat(locked)
	if err != nil {
		return nil
	}
	dir, err := os.Stat(requested)
	if err != nil || !os.SameFile(parent, dir) {
		return nil
	}
	return &abstract.Failure{Kind: abstract.ErrRecursiveExec, Message: "parent exec holds the exclusive lock on this cache directory"}
}

func rejectNestedExec() *abstract.Failure {
	if inExec() {
		return &abstract.Failure{
			Kind:    abstract.ErrRecursiveExec,
			Message: fmt.Sprintf("recursive exec rejected: %s is already set", runner.SentinelEnvVar),
		}
	}
	return nil
}

func resolveCacheDir(raw abstract.DirPath) (string, *abstract.Failure) {
	if containsNUL(string(raw)) {
		return "", invalidInput("config cache_dir contains NUL byte")
	}
	resolved, err := fsutil.ResolveCacheDir(string(raw))
	if err != nil {
		return "", invalidInput("resolve cache_dir: %v", err)
	}
	if containsNUL(resolved) {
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
	s := string(raw)
	if containsNUL(s) {
		return "", invalidInput("config dep_cache_dir contains NUL byte")
	}
	if trimmed := strings.TrimSpace(s); trimmed != "" {
		return abstract.DirPath(trimmed), nil
	}
	dir, err := deps.DefaultDepCacheDir()
	if err != nil {
		return "", classifyDepsError(ctx, "resolve dep_cache_dir", err)
	}
	return dir, nil
}

func dirExists(path, label string) (bool, *abstract.Failure) {
	clean := filepath.Clean(path)
	lfi, err := os.Lstat(clean)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return false, nil
		}
		if errors.Is(err, os.ErrPermission) {
			return false, &abstract.Failure{
				Kind:    abstract.ErrOther,
				Message: fmt.Sprintf("%s %q: %v", label, path, err),
			}
		}
		return false, invalidInput("%s %q: %v", label, path, err)
	}
	fi, err := os.Stat(clean)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) && lfi.Mode()&os.ModeSymlink != 0 {
			return false, invalidInput("%s %q is a broken symlink", label, path)
		}
		if errors.Is(err, os.ErrPermission) {
			return false, &abstract.Failure{
				Kind:    abstract.ErrOther,
				Message: fmt.Sprintf("%s %q: %v", label, path, err),
			}
		}
		return false, invalidInput("%s %q: %v", label, path, err)
	}
	if !fi.IsDir() {
		return false, invalidInput("%s %q is not a directory", label, path)
	}
	return true, nil
}

// bytesToMiB converts raw bytes to MiB using half-up rounding, matching
// internal/deps.
func bytesToMiB(b int64) abstract.MiB {
	if b <= 0 {
		return 0
	}
	q := b / bytesPerMiB
	if b%bytesPerMiB >= bytesPerMiB/2 {
		q++
	}
	return abstract.MiB(q)
}

func satAddInt64(a, b int64) int64 {
	if b <= 0 {
		return a
	}
	if a > math.MaxInt64-b {
		return math.MaxInt64
	}
	return a + b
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

func containsNUL(s string) bool {
	return strings.IndexByte(s, 0) >= 0
}

func invalidInput(format string, args ...any) *abstract.Failure {
	return &abstract.Failure{
		Kind:    abstract.ErrInvalidInput,
		Message: fmt.Sprintf(format, args...),
	}
}

func failureFromContext(ctx context.Context, op string) *abstract.Failure {
	err := ctx.Err()
	if err == nil {
		return nil
	}
	if errors.Is(err, context.DeadlineExceeded) {
		return &abstract.Failure{
			Kind:      abstract.ErrTimedOut,
			Message:   op + " timed out: context deadline exceeded",
			Retryable: true,
		}
	}
	return &abstract.Failure{
		Kind:    abstract.ErrCanceled,
		Message: op + " canceled",
	}
}

func classifyTicketsError(err error) *abstract.Failure {
	if errors.Is(err, tickets.ErrInvalidInput) {
		return &abstract.Failure{Kind: abstract.ErrInvalidInput, Message: err.Error()}
	}
	return &abstract.Failure{Kind: abstract.ErrOther, Message: err.Error()}
}

func classifyStoreError(ctx context.Context, op string, err error) *abstract.Failure {
	if errors.Is(err, context.Canceled) {
		return &abstract.Failure{Kind: abstract.ErrCanceled, Message: op + " canceled"}
	}
	if errors.Is(err, context.DeadlineExceeded) {
		return &abstract.Failure{Kind: abstract.ErrTimedOut, Message: op + " timed out", Retryable: true}
	}
	if f := failureFromContext(ctx, op); f != nil {
		return f
	}
	if errors.Is(err, store.ErrInvalidPath) || errors.Is(err, store.ErrPathEscape) || errors.Is(err, store.ErrInvalidKey) {
		return &abstract.Failure{Kind: abstract.ErrInvalidInput, Message: err.Error()}
	}
	return &abstract.Failure{Kind: abstract.ErrOther, Message: err.Error()}
}

func classifyDepsError(ctx context.Context, op string, err error) *abstract.Failure {
	if kind, ok := deps.ErrorKind(err); ok {
		return &abstract.Failure{
			Kind:      kind,
			Message:   err.Error(),
			Retryable: kind == abstract.ErrTimedOut,
		}
	}
	if f := failureFromContext(ctx, op); f != nil {
		return f
	}
	return &abstract.Failure{Kind: abstract.ErrOther, Message: err.Error()}
}
