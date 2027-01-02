// Package runner implements fail-closed subprocess execution behind
// abstract.ExecFn.
package runner

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"io"
	"math"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/fsutil"
)

const (
	// SentinelEnvVar is exported into every subprocess launched by Run so nested
	// calls fail immediately with abstract.ErrRecursiveExec.
	SentinelEnvVar  = "LEAN_FAST_IN_EXEC"
	ExecCacheEnvVar = "LEAN_FAST_EXEC_CACHE_DIR"

	defaultMaxCaptureBytes = 16 << 20

	exitCodeInfra    = 2
	exitCodeTimedOut = 124
	exitCodeNoExec   = 126
	exitCodeNotFound = 127
	exitCodeCanceled = 130
	exitCodeOOM      = 137

	mibBytes      = int64(1024 * 1024)
	maxAllowedMiB = math.MaxInt64 / mibBytes

	scopeUnitPrefix   = "lean-fast-exec-"
	defaultSlice      = "app.slice"
	memgateSlice      = "memgate.slice"
	memrunJobEnv      = "MEMRUN_JOB"
	systemdCtlTimeout = 5 * time.Second
	pipeWaitDelay     = 500 * time.Millisecond
)

// ReleaseFunc releases the exclusive lock acquired by a LockFunc.
type ReleaseFunc func()

// LockFunc drains active checks and blocks until exclusive execution access is
// granted or ctx completes. Returning a *FailureError preserves its typed
// abstract.Failure in ExecResult.
type LockFunc func(ctx context.Context) (ReleaseFunc, error)

// FailureError allows a LockFunc to propagate a typed abstract.Failure.
type FailureError struct {
	Failure abstract.Failure
}

func (e *FailureError) Error() string {
	if e == nil {
		return ""
	}
	return e.Failure.Message
}

type memoryCapProbe func(ctx context.Context, env []string) error

// Option configures optional hooks for Run.
type Option func(*options)

type options struct {
	lockFn             LockFunc
	probeFn            memoryCapProbe
	defaultMaxRamMiB   abstract.MiB
	maxTotalRamMiB     abstract.MiB
	hasMaxTotalRamMiB  bool
	exclusiveCacheLock bool
	baseEnv            []string
	maxCaptureBytes    int
	stdin              io.Reader
	stdout             io.Writer
	stderr             io.Writer
	scopeObserver      func(unitName string)
	cgroupRoot         string
	slice              string
	scopeUnitFn        func() string
}

// WithLock registers a drain/exclusive-lock hook around the subprocess
// lifetime; lock wait time populates QueueWait and is excluded from Timeout.
func WithLock(fn LockFunc) Option {
	return func(o *options) {
		o.lockFn = fn
	}
}

// WithDefaultMaxRamMiB sets the default RAM cap used when req.MaxRamMiB == 0
// (and also acts as the upper ceiling when WithMaxTotalRamMiB is not set).
func WithDefaultMaxRamMiB(limit abstract.MiB) Option {
	return func(o *options) {
		o.defaultMaxRamMiB = limit
	}
}

// WithMaxTotalRamMiB sets the host total RAM upper ceiling; requests above it
// fail fast with ErrTotalRamExceeded.
func WithMaxTotalRamMiB(limit abstract.MiB) Option {
	return func(o *options) {
		o.maxTotalRamMiB = limit
		o.hasMaxTotalRamMiB = true
	}
}

// WithExclusiveCacheLock controls whether LEAN_FAST_EXEC_CACHE_DIR is exported
// into the child environment to reject nested same-cache check/clean calls.
func WithExclusiveCacheLock(exclusive bool) Option {
	return func(o *options) {
		o.exclusiveCacheLock = exclusive
	}
}

// WithSlice selects the systemd user slice for memory-capped scopes (default
// "app.slice"); under "memgate.slice", MEMRUN_JOB is set to the scope unit.
func WithSlice(slice string) Option {
	return func(o *options) {
		if slice != "" {
			o.slice = slice
		}
	}
}

// WithScopeUnitFunc resolves the memory-capped Linux scope unit after the lock
// hook succeeds.
func WithScopeUnitFunc(fn func() string) Option {
	return func(o *options) {
		o.scopeUnitFn = fn
	}
}

func withMemoryCapProbe(fn memoryCapProbe) Option {
	return func(o *options) {
		o.probeFn = fn
	}
}

func withBaseEnv(env []string) Option {
	return func(o *options) {
		o.baseEnv = append([]string(nil), env...)
	}
}

func withMaxCaptureBytes(limit int) Option {
	return func(o *options) {
		if limit > 0 {
			o.maxCaptureBytes = limit
		}
	}
}

func withStdio(stdin io.Reader, stdout, stderr io.Writer) Option {
	return func(o *options) {
		o.stdin = stdin
		o.stdout = stdout
		o.stderr = stderr
	}
}

func withScopeObserver(fn func(unitName string)) Option {
	return func(o *options) {
		o.scopeObserver = fn
	}
}

func withCgroupRoot(root string) Option {
	return func(o *options) {
		o.cgroupRoot = root
	}
}

// ProbeMemoryCap checks whether this host can enforce hard RAM caps for
// memory-limited ExecRequest invocations.
func ProbeMemoryCap(ctx context.Context) error {
	_, err := probeMemoryCapWithRoot(ctx, ensureSystemdEnv(os.Environ()), defaultCgroupRoot)
	return err
}

// Run executes req under cfg per the abstract.ExecFn contract, failing closed
// before locking on invalid inputs, recursive execution, ceiling overruns,
// unresolved commands, canceled contexts, or missing RAM cap support.
func Run(ctx context.Context, cfg abstract.Config, req abstract.ExecRequest, opts ...Option) abstract.ExecResult {
	o := options{
		exclusiveCacheLock: true,
		baseEnv:            os.Environ(),
		maxCaptureBytes:    defaultMaxCaptureBytes,
		stdin:              os.Stdin,
		stdout:             os.Stdout,
		stderr:             os.Stderr,
		cgroupRoot:         defaultCgroupRoot,
		slice:              defaultSlice,
	}
	for _, opt := range opts {
		opt(&o)
	}

	if isSentinelActive(o.baseEnv) {
		return failedResult(exitCodeInfra, abstract.ErrRecursiveExec,
			fmt.Sprintf("recursive exec rejected: %s is already set", SentinelEnvVar), false)
	}

	if err := validateInputs(cfg, req, o.defaultMaxRamMiB, o.maxTotalRamMiB); err != nil {
		return failedResult(exitCodeInfra, abstract.ErrInvalidInput, err.Error(), false)
	}

	workDir, err := resolveWorkDir(cfg, req)
	if err != nil {
		return failedResult(exitCodeInfra, abstract.ErrInvalidInput, err.Error(), false)
	}

	ceiling := o.maxTotalRamMiB
	if !o.hasMaxTotalRamMiB {
		ceiling = o.defaultMaxRamMiB
	}
	if ceiling > 0 && req.MaxRamMiB > ceiling {
		return failedResult(exitCodeInfra, abstract.ErrTotalRamExceeded,
			fmt.Sprintf("requested max RAM limit %d MiB exceeds host total RAM limit %d MiB",
				req.MaxRamMiB, ceiling), false)
	}

	effectiveMaxRam := req.MaxRamMiB
	if effectiveMaxRam == 0 {
		effectiveMaxRam = o.defaultMaxRamMiB
	}

	childEnv := buildChildEnv(o.baseEnv, req.ExtraEnv, cfg.CacheDir, o.exclusiveCacheLock)
	mergedPath, _ := lookupEnv(childEnv, "PATH")

	resolvedCmd, code, err := resolveExecutable(req.Command, workDir, mergedPath)
	if err != nil {
		return failedResult(code, abstract.ErrInvalidInput, err.Error(), false)
	}

	if res, canceled := contextResult(ctx); canceled {
		return res
	}

	var systemdCtlEnv []string
	var probeInfo scopeProbeInfo
	if effectiveMaxRam > 0 {
		systemdCtlEnv = ensureSystemdEnv(o.baseEnv)
		info, err := checkMemoryCap(ctx, o, systemdCtlEnv)
		if err != nil {
			if res, canceled := contextResult(ctx); canceled {
				return res
			}
			return failedResult(exitCodeInfra, abstract.ErrMemoryCapMissing, err.Error(), false)
		}
		probeInfo = info
	}

	var queueWait time.Duration
	if o.lockFn != nil {
		lockStart := time.Now()
		lockCtx := ctx
		var cancelLock context.CancelFunc
		var queueTimedOut bool
		if cfg.MaxQueueWait > 0 {
			lockCtx, cancelLock = context.WithTimeout(ctx, cfg.MaxQueueWait)
		}
		release, lockErr := o.lockFn(lockCtx)
		queueWait = time.Since(lockStart)
		if cancelLock != nil {
			queueTimedOut = errors.Is(lockCtx.Err(), context.DeadlineExceeded) && ctx.Err() == nil
			cancelLock()
		}
		if lockErr != nil {
			if release != nil {
				release()
			}
			res := mapLockError(ctx, lockErr, queueTimedOut)
			res.QueueWait = queueWait
			return res
		}
		if release != nil {
			defer release()
		}
	}

	if res, canceled := contextResult(ctx); canceled {
		res.QueueWait = queueWait
		return res
	}

	var scopeUnit string
	var scopeEnv []string
	var scopeSetEnv []string
	if effectiveMaxRam > 0 {
		if o.scopeUnitFn != nil {
			scopeUnit = o.scopeUnitFn()
			if !isValidScopeUnit(scopeUnit) {
				res := failedResult(exitCodeInfra, abstract.ErrInvalidInput, fmt.Sprintf("invalid systemd scope unit name %q", scopeUnit), false)
				res.QueueWait = queueWait
				return res
			}
		} else {
			scopeUnit = makeScopeUnitName()
		}
		if o.slice == memgateSlice {
			childEnv = setEnv(childEnv, memrunJobEnv, scopeUnit)
		}
		scopeEnv, scopeSetEnv = buildScopedBusEnv(childEnv, systemdCtlEnv)
	}

	params := runParams{
		resolvedCmd:     resolvedCmd,
		args:            req.Args,
		workDir:         workDir,
		childEnv:        childEnv,
		scopeEnv:        scopeEnv,
		scopeSetEnv:     scopeSetEnv,
		systemdCtlEnv:   systemdCtlEnv,
		timeout:         req.Timeout,
		maxRamMiB:       effectiveMaxRam,
		captureOutput:   req.CaptureOutput,
		maxCaptureBytes: o.maxCaptureBytes,
		stdin:           o.stdin,
		stdout:          o.stdout,
		stderr:          o.stderr,
		scopeUnit:       scopeUnit,
		scopeObserver:   o.scopeObserver,
		cgroupRoot:      o.cgroupRoot,
		probe:           probeInfo,
		slice:           o.slice,
	}

	execStart := time.Now()
	res := runPlatform(ctx, params)
	res.Elapsed = time.Since(execStart)
	res.QueueWait = queueWait
	return res
}

type systemdRunCaps struct {
	noExpandEnv    bool
	oomPolicyScope bool
}

type scopeProbeInfo struct {
	systemdRunBin string
	systemctlBin  string
	userRootRel   string
	caps          systemdRunCaps
}

type runParams struct {
	resolvedCmd     string
	args            []string
	workDir         string
	childEnv        []string
	scopeEnv        []string
	scopeSetEnv     []string
	systemdCtlEnv   []string
	timeout         time.Duration
	maxRamMiB       abstract.MiB
	captureOutput   bool
	maxCaptureBytes int
	stdin           io.Reader
	stdout          io.Writer
	stderr          io.Writer
	scopeUnit       string
	scopeObserver   func(string)
	cgroupRoot      string
	probe           scopeProbeInfo
	slice           string
}

type cancelKind int32

const (
	cancelNone cancelKind = iota
	cancelTimeout
	cancelDeadline
	cancelContext
)

func checkMemoryCap(ctx context.Context, o options, env []string) (scopeProbeInfo, error) {
	if o.probeFn != nil {
		return scopeProbeInfo{}, o.probeFn(ctx, env)
	}
	return probeMemoryCapWithRoot(ctx, env, o.cgroupRoot)
}

func startWatchdog(ctx context.Context, timeout time.Duration, waitDone <-chan struct{}, reason *atomic.Int32, triggerKill context.CancelFunc) <-chan struct{} {
	done := make(chan struct{})
	go func() {
		defer close(done)
		var timer *time.Timer
		var timerCh <-chan time.Time
		if timeout > 0 {
			timer = time.NewTimer(timeout)
			defer timer.Stop()
			timerCh = timer.C
		}
		select {
		case <-waitDone:
			return
		case <-timerCh:
			reason.CompareAndSwap(int32(cancelNone), int32(cancelTimeout))
			triggerKill()
		case <-ctx.Done():
			if errors.Is(ctx.Err(), context.DeadlineExceeded) {
				reason.CompareAndSwap(int32(cancelNone), int32(cancelDeadline))
			} else {
				reason.CompareAndSwap(int32(cancelNone), int32(cancelContext))
			}
			triggerKill()
		}
	}()
	return done
}

func timeoutMessage(kind cancelKind, timeout time.Duration) string {
	if kind == cancelTimeout && timeout > 0 {
		return fmt.Sprintf("command timed out after %s", timeout)
	}
	return "command deadline exceeded"
}

func canceledResult(kind cancelKind, timeout time.Duration, base abstract.ExecResult) (abstract.ExecResult, bool) {
	switch kind {
	case cancelContext:
		base.ExitCode = exitCodeCanceled
		base.Failure = &abstract.Failure{
			Kind:      abstract.ErrCanceled,
			Message:   "command canceled",
			Retryable: false,
		}
		return base, true
	case cancelTimeout, cancelDeadline:
		base.ExitCode = exitCodeTimedOut
		base.Failure = &abstract.Failure{
			Kind:      abstract.ErrTimedOut,
			Message:   timeoutMessage(kind, timeout),
			Retryable: true,
		}
		return base, true
	default:
		return base, false
	}
}

func mapLockError(ctx context.Context, err error, queueTimedOut bool) abstract.ExecResult {
	var fe *FailureError
	if errors.As(err, &fe) && fe != nil {
		code := exitCodeForKind(fe.Failure.Kind)
		f := fe.Failure
		return abstract.ExecResult{
			ExitCode: code,
			Failure:  &f,
		}
	}
	if queueTimedOut {
		return failedResult(exitCodeInfra, abstract.ErrQueueTimedOut,
			fmt.Sprintf("exclusive lock wait timed out: %v", err), true)
	}
	if errors.Is(ctx.Err(), context.Canceled) {
		return failedResult(exitCodeCanceled, abstract.ErrCanceled, "canceled while waiting for exclusive lock", false)
	}
	if errors.Is(ctx.Err(), context.DeadlineExceeded) {
		return failedResult(exitCodeTimedOut, abstract.ErrTimedOut, "caller deadline exceeded while waiting for exclusive lock", true)
	}
	if errors.Is(err, context.DeadlineExceeded) {
		return failedResult(exitCodeInfra, abstract.ErrQueueTimedOut,
			fmt.Sprintf("exclusive lock wait timed out: %v", err), true)
	}
	return failedResult(exitCodeInfra, abstract.ErrOther,
		fmt.Sprintf("failed to acquire exclusive lock: %v", err), false)
}

func exitCodeForKind(kind abstract.ErrorKind) int {
	switch kind {
	case abstract.ErrCanceled:
		return exitCodeCanceled
	case abstract.ErrTimedOut:
		return exitCodeTimedOut
	default:
		return exitCodeInfra
	}
}

func contextResult(ctx context.Context) (abstract.ExecResult, bool) {
	err := ctx.Err()
	if err == nil {
		return abstract.ExecResult{}, false
	}
	if errors.Is(err, context.DeadlineExceeded) {
		return failedResult(exitCodeTimedOut, abstract.ErrTimedOut, "context deadline exceeded before execution started", true), true
	}
	return failedResult(exitCodeCanceled, abstract.ErrCanceled, "execution canceled before start", false), true
}

func failedResult(exitCode int, kind abstract.ErrorKind, msg string, retryable bool) abstract.ExecResult {
	return abstract.ExecResult{
		ExitCode: exitCode,
		Failure: &abstract.Failure{
			Kind:      kind,
			Message:   msg,
			Retryable: retryable,
		},
	}
}

func validateInputs(cfg abstract.Config, req abstract.ExecRequest, defaultMaxRamMiB, maxTotalRamMiB abstract.MiB) error {
	if strings.TrimSpace(req.Command) == "" {
		return errors.New("command must not be empty")
	}
	if fsutil.ContainsNUL(req.Command) {
		return errors.New("command contains NUL byte")
	}
	for i, arg := range req.Args {
		if fsutil.ContainsNUL(arg) {
			return fmt.Errorf("arg[%d] contains NUL byte", i)
		}
	}
	if fsutil.ContainsNUL(string(req.WorkDir)) || fsutil.ContainsNUL(string(cfg.ProjectDir)) {
		return errors.New("working directory contains NUL byte")
	}
	if req.Timeout < 0 {
		return fmt.Errorf("timeout must not be negative (got %s)", req.Timeout)
	}
	if req.MaxRamMiB < 0 {
		return fmt.Errorf("max RAM limit must not be negative (got %d MiB)", req.MaxRamMiB)
	}
	if req.MaxRamMiB > abstract.MiB(maxAllowedMiB) {
		return fmt.Errorf("max RAM limit %d MiB overflows byte representation", req.MaxRamMiB)
	}
	if defaultMaxRamMiB < 0 {
		return fmt.Errorf("default max RAM limit must not be negative (got %d MiB)", defaultMaxRamMiB)
	}
	if defaultMaxRamMiB > abstract.MiB(maxAllowedMiB) {
		return fmt.Errorf("default max RAM limit %d MiB overflows byte representation", defaultMaxRamMiB)
	}
	if maxTotalRamMiB < 0 {
		return fmt.Errorf("host total RAM limit must not be negative (got %d MiB)", maxTotalRamMiB)
	}
	if maxTotalRamMiB > abstract.MiB(maxAllowedMiB) {
		return fmt.Errorf("host total RAM limit %d MiB overflows byte representation", maxTotalRamMiB)
	}
	if cfg.MaxQueueWait < 0 {
		return fmt.Errorf("config MaxQueueWait must not be negative (got %s)", cfg.MaxQueueWait)
	}
	for k, v := range req.ExtraEnv {
		if k == "" || strings.ContainsRune(k, '=') || fsutil.ContainsNUL(k) {
			return fmt.Errorf("invalid extra env key %q", k)
		}
		if fsutil.ContainsNUL(v) {
			return fmt.Errorf("extra env value for %q contains NUL byte", k)
		}
	}
	return nil
}

func resolveWorkDir(cfg abstract.Config, req abstract.ExecRequest) (string, error) {
	dir := string(req.WorkDir)
	if dir == "" {
		dir = string(cfg.ProjectDir)
	}
	if dir == "" {
		wd, err := os.Getwd()
		if err != nil {
			return "", fmt.Errorf("resolve working directory: %w", err)
		}
		return wd, nil
	}
	info, err := os.Stat(dir)
	if err != nil {
		return "", fmt.Errorf("working directory %q: %w", dir, err)
	}
	if !info.IsDir() {
		return "", fmt.Errorf("working directory %q is not a directory", dir)
	}
	abs, err := filepath.Abs(dir)
	if err != nil {
		return "", fmt.Errorf("resolve working directory %q: %w", dir, err)
	}
	return abs, nil
}

type limitedBuffer struct {
	mu       sync.Mutex
	maxBytes int
	buf      bytes.Buffer
}

func (b *limitedBuffer) Write(p []byte) (int, error) {
	b.mu.Lock()
	defer b.mu.Unlock()
	rem := b.maxBytes - b.buf.Len()
	if rem > 0 {
		if len(p) <= rem {
			b.buf.Write(p)
		} else {
			b.buf.Write(p[:rem])
		}
	}
	return len(p), nil
}

func (b *limitedBuffer) bytesCopy() []byte {
	b.mu.Lock()
	defer b.mu.Unlock()
	if b.buf.Len() == 0 {
		return nil
	}
	out := make([]byte, b.buf.Len())
	copy(out, b.buf.Bytes())
	return out
}
