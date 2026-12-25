// Package runner implements fail-closed subprocess execution behind
// abstract.ExecFn.
package runner

import (
	"bytes"
	"context"
	"crypto/rand"
	"encoding/hex"
	"errors"
	"fmt"
	"io"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
)

const (
	// SentinelEnvVar is exported into every subprocess launched by Run so nested
	// calls fail immediately with abstract.ErrRecursiveExec instead of
	// deadlocking on the exclusive lock.
	SentinelEnvVar = "LEAN_FAST_IN_EXEC"

	// defaultMaxCaptureBytes caps buffered Stdout and Stderr per stream when
	// CaptureOutput is true so runaway output cannot exhaust caller RAM.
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

// LockInfo describes an upcoming run passed to LockFunc during acquire.
// ScopeUnit is non-empty when Run will execute under a Linux systemd transient
// scope, allowing a caller to tear down the scope via killScope on external
// cancellation or cleanup.
type LockInfo struct {
	ScopeUnit string
}

// ReleaseFunc releases the exclusive lock acquired by a LockFunc.
type ReleaseFunc func()

// LockFunc drains active checks and blocks until exclusive execution access is
// granted or ctx completes. Returning a *FailureError preserves its typed
// abstract.Failure in ExecResult.
type LockFunc func(ctx context.Context, info LockInfo) (ReleaseFunc, error)

// FailureError allows a LockFunc or hook to propagate a typed abstract.Failure.
type FailureError struct {
	Failure abstract.Failure
}

func (e *FailureError) Error() string {
	if e == nil {
		return ""
	}
	return e.Failure.Message
}

// MemoryCapProbe reports whether hard RAM cap enforcement is available on the
// host. A nil error means hard limits can be enforced; any non-nil error causes
// Run to fail closed with abstract.ErrMemoryCapMissing.
type MemoryCapProbe func(ctx context.Context, env []string) error

// Option configures optional hooks for Run and newExecFn.
type Option func(*options)

type options struct {
	lockFn           LockFunc
	probeFn          MemoryCapProbe
	defaultMaxRamMiB abstract.MiB
	baseEnv          []string
	hasBaseEnv       bool
	maxCaptureBytes  int
	stdin            io.Reader
	stdout           io.Writer
	stderr           io.Writer
	hasStdio         bool
	scopeObserver    func(unitName string)
	cgroupRoot       string
	slice            string
	scopeUnit        string
	scopeUnitFn      func() string
}

// WithLock registers a drain/exclusive-lock hook invoked around the subprocess
// lifetime. Lock acquisition time populates ExecResult.QueueWait and is
// excluded from both ExecResult.Elapsed and req.Timeout.
func WithLock(fn LockFunc) Option {
	return func(o *options) {
		o.lockFn = fn
	}
}

// WithDefaultMaxRamMiB sets the host total RAM limit (typically from
// abstract.HostLimits.MaxTotalRamMiB) used as both the default cap and the
// upper ceiling for Run and newExecFn. When limit > 0:
//   - req.MaxRamMiB == 0 defaults to limit.
//   - req.MaxRamMiB > limit fails fast before locking or probing with
//     abstract.ErrTotalRamExceeded (Retryable: false), never silently clamped.
//
// Negative or byte-overflowing limits fail fast with abstract.ErrInvalidInput.
// Passing 0 leaves both the default cap and ceiling unset.
func WithDefaultMaxRamMiB(limit abstract.MiB) Option {
	return func(o *options) {
		o.defaultMaxRamMiB = limit
	}
}

// WithMemoryCapProbe overrides the host memory-cap probe used when an
// execution requests a positive RAM limit.
func WithMemoryCapProbe(fn MemoryCapProbe) Option {
	return func(o *options) {
		o.probeFn = fn
	}
}

// WithBaseEnv replaces the inherited base environment (default os.Environ).
// On memory-capped Linux runs, host XDG_RUNTIME_DIR and
// DBUS_SESSION_BUS_ADDRESS are preserved in systemd-run's environment when a
// trimmed base environment omits them so user-scope D-Bus calls succeed; explicit
// entries in baseEnv or req.ExtraEnv (including empty values) override those
// keys inside the target subprocess via `systemd-run -E`.
func WithBaseEnv(env []string) Option {
	return func(o *options) {
		o.hasBaseEnv = true
		o.baseEnv = append([]string(nil), env...)
	}
}

// WithMaxCaptureBytes sets the per-stream byte ceiling when CaptureOutput is
// true. Non-positive values remove the cap; omitting the option uses
// defaultMaxCaptureBytes.
func WithMaxCaptureBytes(limit int) Option {
	return func(o *options) {
		if limit < 0 {
			limit = 0
		}
		o.maxCaptureBytes = limit
	}
}

// WithStdio overrides stdin, and overrides live stdout/stderr when
// CaptureOutput is false (defaulting to os.Stdin, os.Stdout, os.Stderr). In
// capture mode, a controlling terminal stdin is left disconnected (/dev/null)
// so backgrounded children cannot stop on SIGTTIN.
func WithStdio(stdin io.Reader, stdout, stderr io.Writer) Option {
	return func(o *options) {
		o.hasStdio = true
		o.stdin = stdin
		o.stdout = stdout
		o.stderr = stderr
	}
}

// WithScopeObserver registers a callback invoked with the systemd scope unit
// name right before launching a memory-capped Linux run.
func WithScopeObserver(fn func(unitName string)) Option {
	return func(o *options) {
		o.scopeObserver = fn
	}
}

// WithSlice selects the systemd user slice for memory-capped scopes (default
// "app.slice"). Under "memgate.slice", the child also receives MEMRUN_JOB set
// to the scope unit so nested memrun calls run in place.
func WithSlice(slice string) Option {
	return func(o *options) {
		o.slice = slice
	}
}

// WithScopeUnit overrides the transient systemd scope unit name used for a
// memory-capped Linux run.
func WithScopeUnit(unit string) Option {
	return func(o *options) {
		o.scopeUnit = unit
	}
}

// WithScopeUnitFunc resolves the memory-capped Linux scope unit after the lock
// hook succeeds, overriding WithScopeUnit when set.
func WithScopeUnitFunc(fn func() string) Option {
	return func(o *options) {
		o.scopeUnitFn = fn
	}
}

// withCgroupRoot overrides /sys/fs/cgroup for Linux unit tests.
func withCgroupRoot(root string) Option {
	return func(o *options) {
		o.cgroupRoot = root
	}
}

// newExecFn returns an abstract.ExecFn backed by Run with pre-applied options.
func newExecFn(opts ...Option) abstract.ExecFn {
	copied := append([]Option(nil), opts...)
	return func(ctx context.Context, cfg abstract.Config, req abstract.ExecRequest) abstract.ExecResult {
		return Run(ctx, cfg, req, copied...)
	}
}

// ProbeMemoryCap checks whether this host can enforce hard RAM caps for
// memory-limited ExecRequest invocations.
func ProbeMemoryCap(ctx context.Context) error {
	if ctx == nil {
		ctx = context.Background()
	}
	_, err := probeMemoryCapWithRoot(ctx, ensureSystemdEnv(os.Environ()), defaultCgroupRoot)
	return err
}

// killScope best-effort kills all processes inside a transient systemd scope
// unit under slice and resets any failed state. Safe to invoke on non-Linux
// hosts or after the scope has already exited.
func killScope(ctx context.Context, slice, unitName string) error {
	if ctx == nil {
		ctx = context.Background()
	}
	return killScopePlatform(ctx, ensureSystemdEnv(os.Environ()), defaultCgroupRoot, slice, unitName)
}

// resetFailedScope resets the failed state of a specific transient systemd
// scope unit so stopped units do not accumulate in the user manager.
func resetFailedScope(ctx context.Context, unitName string) error {
	if ctx == nil {
		ctx = context.Background()
	}
	return resetFailedScopePlatform(ctx, ensureSystemdEnv(os.Environ()), unitName)
}

// Run executes req under cfg per the abstract.ExecFn contract.
//
// Pre-flight failures (recursive execution, invalid input, requested RAM above
// the WithDefaultMaxRamMiB ceiling, missing/non-exec command, canceled context,
// missing hard RAM cap support) fail closed before calling any lock hook.
// Ordinary non-zero command exits return ExitCode with Failure == nil; missing
// and non-executable commands return ExitCode 127 and 126 with
// Failure.Kind == abstract.ErrInvalidInput.
func Run(ctx context.Context, cfg abstract.Config, req abstract.ExecRequest, opts ...Option) abstract.ExecResult {
	if ctx == nil {
		ctx = context.Background()
	}
	o := options{
		maxCaptureBytes: defaultMaxCaptureBytes,
		cgroupRoot:      defaultCgroupRoot,
		slice:           defaultSlice,
	}
	for _, opt := range opts {
		if opt != nil {
			opt(&o)
		}
	}
	if !o.hasStdio {
		o.stdin = os.Stdin
		o.stdout = os.Stdout
		o.stderr = os.Stderr
	}

	var baseEnv []string
	if o.hasBaseEnv {
		baseEnv = o.baseEnv
	} else {
		baseEnv = os.Environ()
	}

	// Reject nested exclusive exec immediately so it cannot deadlock against the
	// already-held exclusive lock of the parent command.
	if isSentinelActive(baseEnv) {
		return failedResult(exitCodeInfra, abstract.ErrRecursiveExec,
			fmt.Sprintf("recursive exec rejected: %s is already set", SentinelEnvVar), false)
	}

	if err := validateInputs(cfg, req, o.defaultMaxRamMiB); err != nil {
		return failedResult(exitCodeInfra, abstract.ErrInvalidInput, err.Error(), false)
	}
	if !isValidSliceName(o.slice) {
		return failedResult(exitCodeInfra, abstract.ErrInvalidInput, fmt.Sprintf("invalid systemd slice name %q", o.slice), false)
	}
	if o.scopeUnit != "" && !isValidScopeUnit(o.scopeUnit) {
		return failedResult(exitCodeInfra, abstract.ErrInvalidInput, fmt.Sprintf("invalid systemd scope unit name %q", o.scopeUnit), false)
	}

	workDir, err := resolveWorkDir(cfg, req)
	if err != nil {
		return failedResult(exitCodeInfra, abstract.ErrInvalidInput, err.Error(), false)
	}

	// Never clamp requested RAM down to the host limit: fail fast instead.
	if o.defaultMaxRamMiB > 0 && req.MaxRamMiB > o.defaultMaxRamMiB {
		return failedResult(exitCodeInfra, abstract.ErrTotalRamExceeded,
			fmt.Sprintf("requested max RAM limit %d MiB exceeds host total RAM limit %d MiB",
				req.MaxRamMiB, o.defaultMaxRamMiB), false)
	}

	effectiveMaxRam := req.MaxRamMiB
	if effectiveMaxRam == 0 {
		effectiveMaxRam = o.defaultMaxRamMiB
	}

	childEnv := buildChildEnv(baseEnv, req.ExtraEnv)
	mergedPath, _ := lookupEnv(childEnv, "PATH")

	resolvedCmd, code, err := resolveExecutable(req.Command, workDir, mergedPath)
	if err != nil {
		return failedResult(code, abstract.ErrInvalidInput, err.Error(), false)
	}

	if res, canceled := contextResult(ctx); canceled {
		return res
	}

	var scopeUnit string
	var scopeEnv []string
	var scopeSetEnv []string
	var systemdCtlEnv []string
	var controlPathEnv string
	var userRootRel string
	if effectiveMaxRam > 0 {
		scopeUnit = o.scopeUnit
		if scopeUnit == "" {
			scopeUnit = makeScopeUnitName()
		}
		basePath, _ := lookupEnv(baseEnv, "PATH")
		controlPathEnv = basePath
		systemdCtlEnv = ensureSystemdEnv(baseEnv)
		rootRel, err := checkMemoryCap(ctx, o, systemdCtlEnv)
		if err != nil {
			if res, canceled := contextResult(ctx); canceled {
				return res
			}
			return failedResult(exitCodeInfra, abstract.ErrMemoryCapMissing, err.Error(), false)
		}
		userRootRel = rootRel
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
		release, lockErr := o.lockFn(lockCtx, LockInfo{ScopeUnit: scopeUnit})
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

	if effectiveMaxRam > 0 {
		if o.scopeUnitFn != nil {
			scopeUnit = o.scopeUnitFn()
			if !isValidScopeUnit(scopeUnit) {
				res := failedResult(exitCodeInfra, abstract.ErrInvalidInput, fmt.Sprintf("invalid systemd scope unit name %q", scopeUnit), false)
				res.QueueWait = queueWait
				return res
			}
		}
		if o.slice == memgateSlice {
			childEnv = setEnv(childEnv, memrunJobEnv, scopeUnit)
		}
		// Keep systemd-run's own bus variables matching the probe environment;
		// differing child overrides (from baseEnv or ExtraEnv) go via -E flags.
		scopeEnv, scopeSetEnv = buildScopedBusEnv(baseEnv, childEnv, systemdCtlEnv, req.ExtraEnv)
	}

	params := runParams{
		resolvedCmd:     resolvedCmd,
		args:            req.Args,
		workDir:         workDir,
		childEnv:        childEnv,
		scopeEnv:        scopeEnv,
		scopeSetEnv:     scopeSetEnv,
		systemdCtlEnv:   systemdCtlEnv,
		controlPath:     controlPathEnv,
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
		userRootRel:     userRootRel,
		slice:           o.slice,
	}

	execStart := time.Now()
	res := runPlatform(ctx, params)
	res.Elapsed = time.Since(execStart)
	res.QueueWait = queueWait
	if !req.CaptureOutput {
		res.Stdout = nil
		res.Stderr = nil
	}
	return res
}

type runParams struct {
	resolvedCmd     string
	args            []string
	workDir         string
	childEnv        []string
	scopeEnv        []string
	scopeSetEnv     []string
	systemdCtlEnv   []string
	controlPath     string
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
	userRootRel     string
	slice           string
}

type cancelKind int32

const (
	cancelNone cancelKind = iota
	cancelTimeout
	cancelDeadline
	cancelContext
)

func attachStdio(cmd *exec.Cmd, p runParams) (stdoutBuf, stderrBuf *limitedBuffer) {
	if p.captureOutput {
		if !isControllingTTY(p.stdin) {
			cmd.Stdin = p.stdin
		}
		stdoutBuf = newLimitedBuffer(p.maxCaptureBytes)
		stderrBuf = newLimitedBuffer(p.maxCaptureBytes)
		cmd.Stdout = stdoutBuf
		cmd.Stderr = stderrBuf
		return stdoutBuf, stderrBuf
	}
	cmd.Stdin = p.stdin
	cmd.Stdout = p.stdout
	cmd.Stderr = p.stderr
	return nil, nil
}

func checkMemoryCap(ctx context.Context, o options, env []string) (string, error) {
	if o.probeFn != nil {
		return "", o.probeFn(ctx, env)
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

// exitCodeForKind maps a lock failure to an exit code. The lock runs before
// any child starts, so a RAM refusal there (such as memgated refusing a claim
// above max_claim) is an infrastructure failure (2), not an OOM kill (137).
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

func validateInputs(cfg abstract.Config, req abstract.ExecRequest, defaultMaxRamMiB abstract.MiB) error {
	if strings.TrimSpace(req.Command) == "" {
		return errors.New("command must not be empty")
	}
	if containsNUL(req.Command) {
		return errors.New("command contains NUL byte")
	}
	for i, arg := range req.Args {
		if containsNUL(arg) {
			return fmt.Errorf("arg[%d] contains NUL byte", i)
		}
	}
	if containsNUL(string(req.WorkDir)) || containsNUL(string(cfg.ProjectDir)) {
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
	if cfg.MaxQueueWait < 0 {
		return fmt.Errorf("config MaxQueueWait must not be negative (got %s)", cfg.MaxQueueWait)
	}
	for k, v := range req.ExtraEnv {
		if k == "" || strings.ContainsRune(k, '=') || containsNUL(k) {
			return fmt.Errorf("invalid extra env key %q", k)
		}
		if containsNUL(v) {
			return fmt.Errorf("extra env value for %q contains NUL byte", k)
		}
	}
	return nil
}

func containsNUL(s string) bool {
	return strings.IndexByte(s, 0) >= 0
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

// resolveExecutable performs explicit executable validation ahead of execve so
// systemd-run cannot collapse missing (127) and non-executable (126) failures
// into exit code 1.
func resolveExecutable(command, workDir, pathEnv string) (string, int, error) {
	if hasPathSeparator(command) {
		candidate := command
		if !filepath.IsAbs(candidate) {
			candidate = filepath.Join(workDir, candidate)
		}
		return checkCandidate(command, candidate, false)
	}

	if pathEnv == "" {
		return "", exitCodeNotFound, fmt.Errorf("executable %q not found: PATH is empty", command)
	}

	var firstPermErr error
	for _, dir := range filepath.SplitList(pathEnv) {
		if dir == "" {
			dir = workDir
		} else if !filepath.IsAbs(dir) {
			dir = filepath.Join(workDir, dir)
		}
		candidate := filepath.Join(dir, command)
		resolved, code, err := checkCandidate(candidate, candidate, true)
		if err == nil {
			return resolved, 0, nil
		}
		if code == exitCodeNoExec && firstPermErr == nil {
			firstPermErr = err
		}
	}
	if firstPermErr != nil {
		return "", exitCodeNoExec, firstPermErr
	}
	return "", exitCodeNotFound, fmt.Errorf("executable %q not found in PATH", command)
}

func hasPathSeparator(s string) bool {
	if strings.ContainsRune(s, '/') {
		return true
	}
	return filepath.Separator != '/' && strings.ContainsRune(s, filepath.Separator)
}

func checkCandidate(display, candidate string, skipDir bool) (string, int, error) {
	info, err := os.Stat(candidate)
	if err != nil {
		if errors.Is(err, os.ErrPermission) {
			return "", exitCodeNoExec, fmt.Errorf("executable %q not accessible: %w", display, err)
		}
		if skipDir || errors.Is(err, os.ErrNotExist) || isNotDirErr(err) {
			return "", exitCodeNotFound, fmt.Errorf("executable %q not found: %w", display, err)
		}
		return "", exitCodeNoExec, fmt.Errorf("executable %q: %w", display, err)
	}
	if info.IsDir() {
		if skipDir {
			// POSIX PATH search skips directories matching the command name.
			return "", exitCodeNotFound, fmt.Errorf("%q is a directory", display)
		}
		return "", exitCodeNoExec, fmt.Errorf("executable %q is a directory", display)
	}
	if !info.Mode().IsRegular() {
		return "", exitCodeNoExec, fmt.Errorf("executable %q is not a regular file", display)
	}
	if err := checkExecutablePerm(candidate, info); err != nil {
		return "", exitCodeNoExec, fmt.Errorf("executable %q is not executable: %w", display, err)
	}
	abs, err := filepath.Abs(candidate)
	if err != nil {
		return candidate, 0, nil
	}
	return abs, 0, nil
}

func isSentinelActive(env []string) bool {
	prefix := SentinelEnvVar + "="
	for _, entry := range env {
		if !strings.HasPrefix(entry, prefix) {
			continue
		}
		trimmed := strings.TrimSpace(entry[len(prefix):])
		if trimmed != "" && trimmed != "0" {
			return true
		}
	}
	return false
}

func lookupEnv(env []string, key string) (string, bool) {
	found := false
	val := ""
	prefix := key + "="
	for _, entry := range env {
		if strings.HasPrefix(entry, prefix) {
			val = entry[len(prefix):]
			found = true
		}
	}
	return val, found
}

func buildChildEnv(baseEnv []string, extra map[string]string) []string {
	kv := envSliceToMap(baseEnv)
	for k, v := range extra {
		kv[k] = v
	}
	// Force recursion sentinel after ExtraEnv so callers cannot strip it.
	kv[SentinelEnvVar] = "1"
	return formatSortedEnv(kv)
}

var systemdBusEnvKeys = []string{"XDG_RUNTIME_DIR", "DBUS_SESSION_BUS_ADDRESS"}

func envSliceToMap(env []string) map[string]string {
	kv := make(map[string]string, len(env))
	for _, entry := range env {
		eq := strings.IndexByte(entry, '=')
		if eq <= 0 {
			continue
		}
		kv[entry[:eq]] = entry[eq+1:]
	}
	return kv
}

// ensureSystemdEnv keeps XDG_RUNTIME_DIR and DBUS_SESSION_BUS_ADDRESS pointing
// at the live host user session whenever available, falling back to env if the
// host environment has no non-empty value for that key.
func ensureSystemdEnv(env []string) []string {
	kv := envSliceToMap(env)
	for _, key := range systemdBusEnvKeys {
		if hostVal, ok := os.LookupEnv(key); ok && hostVal != "" {
			kv[key] = hostVal
		} else if cur := kv[key]; cur == "" {
			delete(kv, key)
		}
	}
	return formatSortedEnv(kv)
}

// buildScopedBusEnv keeps systemd-run's own D-Bus connection vars aligned with
// systemdCtlEnv while emitting KEY=VALUE -E overrides for any explicit caller
// value (from baseEnv or req.ExtraEnv) that differs from systemdCtlEnv.
func buildScopedBusEnv(baseEnv, childEnv, systemdCtlEnv []string, extra map[string]string) ([]string, []string) {
	baseKV := envSliceToMap(baseEnv)
	kv := envSliceToMap(childEnv)
	ctlKV := envSliceToMap(systemdCtlEnv)
	var setEnv []string
	for _, key := range systemdBusEnvKeys {
		ctlVal, hasCtl := ctlKV[key]
		if extraVal, hasExtra := extra[key]; hasExtra {
			if !hasCtl || extraVal != ctlVal {
				setEnv = append(setEnv, key+"="+extraVal)
			}
		} else if baseVal, hasBase := baseKV[key]; hasBase {
			if !hasCtl || baseVal != ctlVal {
				setEnv = append(setEnv, key+"="+baseVal)
			}
		}
		if hasCtl {
			kv[key] = ctlVal
		} else {
			delete(kv, key)
		}
	}
	return formatSortedEnv(kv), setEnv
}

func formatSortedEnv(kv map[string]string) []string {
	keys := make([]string, 0, len(kv))
	for k := range kv {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	out := make([]string, 0, len(keys))
	for _, k := range keys {
		out = append(out, k+"="+kv[k])
	}
	return out
}

func makeScopeUnitName() string {
	var b [4]byte
	if _, err := rand.Read(b[:]); err != nil {
		return fmt.Sprintf("%s%d-%x.scope", scopeUnitPrefix, os.Getpid(), time.Now().UnixNano())
	}
	return fmt.Sprintf("%s%d-%s.scope", scopeUnitPrefix, os.Getpid(), hex.EncodeToString(b[:]))
}

// isValidScopeUnit rejects unsafe or glob-matching unit names before passing
// them to systemctl (which interprets fnmatch patterns like `*`, `?`, `[`).
func isValidScopeUnit(unit string) bool {
	if len(unit) <= len(".scope") || len(unit) > 255 || !strings.HasSuffix(unit, ".scope") {
		return false
	}
	if strings.HasPrefix(unit, "-") || strings.HasPrefix(unit, ".") || strings.Contains(unit, "..") {
		return false
	}
	for i := 0; i < len(unit); i++ {
		c := unit[i]
		switch {
		case c >= 'a' && c <= 'z', c >= 'A' && c <= 'Z', c >= '0' && c <= '9':
		case c == ':', c == '-', c == '_', c == '.', c == '@':
		default:
			return false
		}
	}
	return true
}

// memgateUnitRE matches the lean-fast-<pid>-<8hex>.scope names that
// memgate.NewUnitName generates for runs admitted by memgated.
var memgateUnitRE = regexp.MustCompile(`^lean-fast-[0-9]+-[0-9a-f]{8}\.scope$`)

func isOwnedScopeUnit(unit string) bool {
	if !isValidScopeUnit(unit) {
		return false
	}
	return (strings.HasPrefix(unit, scopeUnitPrefix) && len(unit) > len(scopeUnitPrefix)+len(".scope")) || memgateUnitRE.MatchString(unit)
}

// isValidSliceName accepts plain systemd slice unit names such as app.slice.
func isValidSliceName(slice string) bool {
	if len(slice) <= len(".slice") || len(slice) > 255 || !strings.HasSuffix(slice, ".slice") {
		return false
	}
	if strings.HasPrefix(slice, "-") || strings.HasPrefix(slice, ".") || strings.Contains(slice, "..") {
		return false
	}
	for i := 0; i < len(slice); i++ {
		c := slice[i]
		switch {
		case c >= 'a' && c <= 'z', c >= 'A' && c <= 'Z', c >= '0' && c <= '9':
		case c == '-', c == '_', c == '.', c == ':':
		default:
			return false
		}
	}
	return true
}

// setEnv returns env with key set to val, replacing earlier entries.
func setEnv(env []string, key, val string) []string {
	kv := envSliceToMap(env)
	kv[key] = val
	return formatSortedEnv(kv)
}

func bytesToMiB(n int64) abstract.MiB {
	if n <= 0 {
		return 0
	}
	if n > math.MaxInt64-(mibBytes-1) {
		return abstract.MiB(n / mibBytes)
	}
	return abstract.MiB((n + mibBytes - 1) / mibBytes)
}

// limitedBuffer keeps up to maxBytes of captured output while draining any
// overflow silently so subprocesses never stall or hit SIGPIPE on noisy output.
type limitedBuffer struct {
	mu       sync.Mutex
	maxBytes int
	buf      bytes.Buffer
}

func newLimitedBuffer(maxBytes int) *limitedBuffer {
	return &limitedBuffer{maxBytes: maxBytes}
}

func (b *limitedBuffer) Write(p []byte) (int, error) {
	b.mu.Lock()
	defer b.mu.Unlock()
	if b.maxBytes <= 0 {
		b.buf.Write(p)
		return len(p), nil
	}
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

func lookPathInList(name, pathEnv string) (string, error) {
	if hasPathSeparator(name) {
		abs, _, err := checkCandidate(name, name, false)
		return abs, err
	}
	if pathEnv == "" {
		return "", fmt.Errorf("%q not found: PATH is empty", name)
	}
	for _, dir := range filepath.SplitList(pathEnv) {
		if dir == "" {
			continue
		}
		candidate := filepath.Join(dir, name)
		if abs, _, err := checkCandidate(candidate, candidate, true); err == nil {
			return abs, nil
		}
	}
	return "", fmt.Errorf("%q not found in PATH", name)
}
