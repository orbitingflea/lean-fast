//go:build linux

package runner

import (
	"bytes"
	"context"
	"encoding/binary"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
)

const (
	defaultCgroupRoot   = "/sys/fs/cgroup"
	scopeSampleInterval = 10 * time.Millisecond
)

var defaultOOMRetryDelays = []time.Duration{
	10 * time.Millisecond,
	20 * time.Millisecond,
	40 * time.Millisecond,
	60 * time.Millisecond,
	80 * time.Millisecond,
}

func probeMemoryCapWithRoot(ctx context.Context, env []string, cgroupRoot string) (string, error) {
	_, _, userRootRel, err := probeSystemdUserMemoryCap(ctx, env, cgroupRoot)
	return userRootRel, err
}

func probeSystemdUserMemoryCap(ctx context.Context, env []string, cgroupRoot string) (systemdRunBin, systemctlBin, userRootRel string, err error) {
	pathEnv, _ := lookupEnv(env, "PATH")
	systemdRunBin, err = lookPathInList("systemd-run", pathEnv)
	if err != nil {
		return "", "", "", fmt.Errorf("hard memory cap unavailable: systemd-run not found (%w)", err)
	}
	systemctlBin, err = lookPathInList("systemctl", pathEnv)
	if err != nil {
		return "", "", "", fmt.Errorf("hard memory cap unavailable: systemctl not found (%w)", err)
	}

	rootControllersPath := filepath.Join(cgroupRoot, "cgroup.controllers")
	rootControllers, err := os.ReadFile(rootControllersPath)
	if err != nil {
		return "", "", "", fmt.Errorf("hard memory cap unavailable: cgroup v2 unified hierarchy not readable at %s: %w", rootControllersPath, err)
	}
	if !containsControllerToken(string(rootControllers), "memory") {
		return "", "", "", fmt.Errorf("hard memory cap unavailable: kernel cgroup v2 root lacks memory controller (%q)", strings.TrimSpace(string(rootControllers)))
	}

	probeCtx, cancel := boundedContext(ctx, systemdCtlTimeout)
	defer cancel()

	userRootRel, err = queryUserRootCgroup(probeCtx, systemctlBin, env)
	if err != nil {
		return "", "", "", fmt.Errorf("hard memory cap unavailable: systemd user session unreachable: %w", err)
	}

	userRootDir, ok := safeCgroupSubdir(cgroupRoot, userRootRel)
	if !ok {
		return "", "", "", fmt.Errorf("hard memory cap unavailable: unexpected user manager cgroup path %q", userRootRel)
	}
	ctrlPath := filepath.Join(userRootDir, "cgroup.controllers")
	ctrlBytes, err := os.ReadFile(ctrlPath)
	if err != nil {
		return "", "", "", fmt.Errorf("hard memory cap unavailable: cannot read delegated controllers at %s: %w", ctrlPath, err)
	}
	if !containsControllerToken(string(ctrlBytes), "memory") {
		return "", "", "", fmt.Errorf("hard memory cap unavailable: memory controller is not delegated to user systemd slice (%s has %q)", ctrlPath, strings.TrimSpace(string(ctrlBytes)))
	}
	if _, err := probeSystemdRunCaps(probeCtx, systemdRunBin); err != nil {
		return "", "", "", fmt.Errorf("hard memory cap unavailable: %w", err)
	}
	return systemdRunBin, systemctlBin, userRootRel, nil
}

func runPlatform(ctx context.Context, p runParams) abstract.ExecResult {
	if p.maxRamMiB <= 0 {
		return runUncappedUnix(ctx, p)
	}
	return runScopedLinux(ctx, p)
}

func runScopedLinux(ctx context.Context, p runParams) abstract.ExecResult {
	launch, failure, ok := planScopeLaunch(ctx, p)
	if !ok {
		return failure
	}
	r := &scopedRun{
		p:      p,
		launch: launch,
		tracker: &scopeTracker{
			cgroupRoot:        p.cgroupRoot,
			unitName:          p.scopeUnit,
			candidateDir:      launch.candidateDir,
			enableOOMGroupCgv: !launch.oomPolicyScope,
		},
	}

	// Open the inotify watch before spawning systemd-run so the kernel buffers
	// the scope directory creation event even if a fast command exits 1 before
	// the sampler goroutine wakes.
	createWatch := openScopeCreateWatch(launch.watchDir)
	defer createWatch.close()

	exit, err := r.supervise(ctx)
	if err != nil {
		return r.startFailure(err)
	}

	// Perform post-exit observation and cleanup with a detached timeout context
	// so canceled/timed-out runs still record OOM status and reset failed units.
	ctlCtx, cancelCtl := context.WithTimeout(context.Background(), systemdCtlTimeout)
	defer cancelCtl()
	state := r.observeExit(ctlCtx, exit)

	// Tear down any detached background descendants (for example double-forked
	// setsid children) left in the scope AFTER collecting memory.events/Result.
	cleanupScopeAfterExit(ctlCtx, scopeCleanupSpec{
		systemctlBin: launch.systemctlBin,
		env:          p.systemdCtlEnv,
		tracker:      r.tracker,
		pid:          exit.pid,
		state:        state,
	})

	return r.result(ctlCtx, exit, state, createWatch)
}

// scopeLaunch is the planned systemd-run invocation for one capped command.
type scopeLaunch struct {
	systemdRunBin  string
	systemctlBin   string
	slice          string
	candidateDir   string
	watchDir       string
	watchTarget    string
	oomPolicyScope bool
	args           []string
}

// scopedRun is one command running inside a transient systemd scope.
type scopedRun struct {
	p       runParams
	launch  scopeLaunch
	tracker *scopeTracker
}

// scopeExit is what the runner saw when systemd-run exited.
type scopeExit struct {
	pid          int
	exitCode     int
	hasExitCode  bool
	sigkilled    bool
	rusageRSS    int64
	waitErr      error
	killInvoked  bool
	cancelReason cancelKind
	stdout       *limitedBuffer
	stderr       *limitedBuffer
}

// scopeExitState is what systemd and cgroupfs reported about the scope after
// systemd-run exited.
type scopeExitState struct {
	props      scopeProps
	propsValid bool
	oomKilled  bool
}

func planScopeLaunch(ctx context.Context, p runParams) (scopeLaunch, abstract.ExecResult, bool) {
	systemdRunBin, err := lookPathInList("systemd-run", p.controlPath)
	if err != nil {
		return scopeLaunch{}, failedResult(exitCodeInfra, abstract.ErrMemoryCapMissing,
			fmt.Sprintf("hard memory cap unavailable: systemd-run not found (%v)", err), false), false
	}
	systemctlBin, err := lookPathInList("systemctl", p.controlPath)
	if err != nil {
		return scopeLaunch{}, failedResult(exitCodeInfra, abstract.ErrMemoryCapMissing,
			fmt.Sprintf("hard memory cap unavailable: systemctl not found (%v)", err), false), false
	}

	l := scopeLaunch{
		systemdRunBin: systemdRunBin,
		systemctlBin:  systemctlBin,
		slice:         p.slice,
	}
	if l.slice == "" {
		l.slice = defaultSlice
	}
	var pinSlice bool
	userRootRel := p.userRootRel
	if userRootRel == "" {
		rootCtx, cancelRoot := boundedContext(ctx, systemdCtlTimeout)
		if rel, err := queryUserRootCgroup(rootCtx, systemctlBin, p.systemdCtlEnv); err == nil {
			userRootRel = rel
		}
		cancelRoot()
	}
	if userRootRel != "" {
		if sd, ok := safeCgroupSubdir(p.cgroupRoot, path.Join(userRootRel, l.slice)); ok && dirExists(sd) {
			l.watchDir = sd
			l.watchTarget = p.scopeUnit
			pinSlice = true
		} else if rootDir, ok := safeCgroupSubdir(p.cgroupRoot, userRootRel); ok && dirExists(rootDir) {
			// On a fresh idle user session the slice may not exist yet; watch the
			// parent cgroup so we still detect failure to materialize the slice.
			l.watchDir = rootDir
			l.watchTarget = l.slice
			pinSlice = true
		}
		if dir, ok := safeScopeDir(p.cgroupRoot, path.Join(userRootRel, l.slice, p.scopeUnit), p.scopeUnit); ok {
			l.candidateDir = dir
		}
	}

	caps, err := probeSystemdRunCaps(ctx, systemdRunBin)
	if err != nil {
		if res, canceled := contextResult(ctx); canceled {
			return scopeLaunch{}, res, false
		}
		return scopeLaunch{}, failedResult(exitCodeInfra, abstract.ErrMemoryCapMissing,
			fmt.Sprintf("hard memory cap unavailable: %v", err), false), false
	}
	l.oomPolicyScope = caps.oomPolicyScope
	l.args = systemdRunArgs(p, l.slice, pinSlice, caps)
	return l, abstract.ExecResult{}, true
}

func systemdRunArgs(p runParams, slice string, pinSlice bool, caps systemdRunCaps) []string {
	// Do NOT pass --collect: systemd releases collected transient scopes within
	// ~2 ms of exit, erasing memory.events and resetting Result=oom-kill back to
	// success before callers can observe it. Cleanup resets failed units via
	// explicit `systemctl --user reset-failed`.
	args := make([]string, 0, 16+2*len(p.scopeSetEnv)+len(p.args))
	args = append(args,
		"--user",
		"--scope",
		"--unit="+p.scopeUnit,
		"--quiet",
	)
	if pinSlice || slice != defaultSlice {
		// Pin the slice consistently so candidateDir, inotify, and killScope match
		// even if the inotify watch could not be created (e.g. EMFILE).
		args = append(args, "--slice="+slice)
	}
	if caps.noExpandEnv {
		// Modern systemd-run (256+) defaults to --expand-environment=yes for
		// --scope, rewriting `$VAR`, `${VAR}`, and `$$` inside argv before exec.
		args = append(args, "--expand-environment=no")
	}
	for _, kv := range p.scopeSetEnv {
		args = append(args, "-E", kv)
	}
	args = append(args,
		"-p", "MemoryAccounting=yes",
		"-p", fmt.Sprintf("MemoryMax=%dM", p.maxRamMiB),
		"-p", "MemorySwapMax=0",
	)
	if caps.oomPolicyScope {
		// Transient scope units support OOMPolicy=kill starting in systemd 253.
		args = append(args, "-p", "OOMPolicy=kill")
	}
	args = append(args, "--", p.resolvedCmd)
	return append(args, p.args...)
}

// killTree SIGKILLs every process of the scope started as pid.
func (r *scopedRun) killTree(pid int) bool {
	p, tracker := r.p, r.tracker
	dir := tracker.resolveDir(pid)
	if dir != "" {
		// Snapshot peak/OOM counters right before killing the scope.
		tracker.sampleDir(dir)
	}
	killedCgroup := dir != "" && writeCgroupKill(p.cgroupRoot, dir, p.scopeUnit)
	// Also SIGKILL the process group in case systemd-run has not yet joined
	// the transient scope during startup.
	pgrpErr := killProcessGroup(pid)
	killedPgrp := pgrpErr == nil
	if !killedCgroup {
		if dir2 := queryScopeDirFromSystemd(r.launch.systemctlBin, p.systemdCtlEnv, p.cgroupRoot, p.scopeUnit); dir2 != "" {
			tracker.setDir(dir2)
			tracker.sampleDir(dir2)
			killedCgroup = writeCgroupKill(p.cgroupRoot, dir2, p.scopeUnit)
		}
	}
	killedCtl := false
	if !killedCgroup {
		ctlCtx, cancel := context.WithTimeout(context.Background(), 2*time.Second)
		killedCtl = systemctlKillScope(ctlCtx, r.launch.systemctlBin, p.systemdCtlEnv, p.scopeUnit) == nil
		cancel()
	}
	return killedCgroup || killedPgrp || killedCtl
}

// supervise starts systemd-run, samples the scope while it runs, and waits
// for it to exit. It returns an error only when systemd-run did not start.
func (r *scopedRun) supervise(ctx context.Context) (scopeExit, error) {
	p := r.p
	var ttyFile *os.File
	var ownPGID int
	var useJobControl bool
	if !p.captureOutput {
		ttyFile, ownPGID, useJobControl = foregroundTTYFile(p.stdin, p.stdout, p.stderr)
	}

	var reason atomic.Int32
	var killInvoked atomic.Bool
	var cmd *exec.Cmd
	var triggerKill context.CancelFunc
	if useJobControl {
		cmd = exec.Command(r.launch.systemdRunBin, r.launch.args...)
	} else {
		var killCtx context.Context
		killCtx, triggerKill = context.WithCancel(context.Background())
		defer triggerKill()
		cmd = exec.CommandContext(killCtx, r.launch.systemdRunBin, r.launch.args...)
		cmd.WaitDelay = pipeWaitDelay
		cmd.Cancel = func() error {
			if cmd.Process == nil {
				return os.ErrProcessDone
			}
			if r.killTree(cmd.Process.Pid) {
				killInvoked.Store(true)
				return nil
			}
			return os.ErrProcessDone
		}
	}
	cmd.Dir = p.workDir
	cmd.Env = p.scopeEnv
	cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}

	stdoutBuf, stderrBuf := attachStdio(cmd, p)

	if p.scopeObserver != nil {
		p.scopeObserver(p.scopeUnit)
	}

	if err := cmd.Start(); err != nil {
		return scopeExit{}, err
	}

	pid := cmd.Process.Pid
	stopSampler := startScopeSampler(r.tracker, pid)
	var exit scopeExit
	if useJobControl {
		exit = r.waitWithJobControl(ctx, cmd, ttyFile, ownPGID, &reason, &killInvoked)
	} else {
		exit = waitPiped(ctx, p.timeout, cmd, triggerKill, &reason)
	}
	stopSampler()

	exit.pid = pid
	exit.killInvoked = killInvoked.Load()
	exit.cancelReason = cancelKind(reason.Load())
	exit.stdout, exit.stderr = stdoutBuf, stderrBuf
	return exit, nil
}

func (r *scopedRun) startFailure(err error) abstract.ExecResult {
	cleanupCtx, cancel := context.WithTimeout(context.Background(), systemdCtlTimeout)
	_ = resetFailedScopeCmd(cleanupCtx, r.launch.systemctlBin, r.p.systemdCtlEnv, r.p.scopeUnit)
	cancel()
	_, kind, retryable := classifyStartErr(err)
	if kind == abstract.ErrInvalidInput {
		// systemd-run missing or unexecutable means hard memory cap is absent.
		kind = abstract.ErrMemoryCapMissing
	}
	return failedResult(exitCodeInfra, kind,
		fmt.Sprintf("failed to start systemd-run scope %s: %v", r.p.scopeUnit, err), retryable)
}

// startScopeSampler samples the scope's cgroup counters every
// scopeSampleInterval until stop is called. stop waits for the last sample.
func startScopeSampler(tracker *scopeTracker, pid int) (stop func()) {
	stopSample := make(chan struct{})
	sampleDone := make(chan struct{})
	go func() {
		defer close(sampleDone)
		tracker.samplePID(pid)
		ticker := time.NewTicker(scopeSampleInterval)
		defer ticker.Stop()
		for {
			select {
			case <-stopSample:
				return
			case <-ticker.C:
				tracker.samplePID(pid)
			}
		}
	}()
	return func() {
		close(stopSample)
		<-sampleDone
	}
}

// waitWithJobControl hands the foreground TTY to systemd-run and waits for it
// with job-control support (Ctrl-Z, SIGTTIN).
func (r *scopedRun) waitWithJobControl(ctx context.Context, cmd *exec.Cmd, ttyFile *os.File, ownPGID int, reason *atomic.Int32, killInvoked *atomic.Bool) scopeExit {
	pid := cmd.Process.Pid
	defer func() { _ = cmd.Process.Release() }()
	restoreTTY, _ := handoffForegroundTTY(ttyFile, ownPGID, pid)
	defer restoreTTY()

	var reapMu sync.Mutex
	var reaped bool
	waitDone := make(chan struct{})
	watchDone := startWatchdog(ctx, r.p.timeout, waitDone, reason, func() {
		reapMu.Lock()
		defer reapMu.Unlock()
		if reaped {
			return
		}
		if r.killTree(pid) {
			killInvoked.Store(true)
		}
	})
	ws, ru, werr := waitPIDWithJobControl(ttyFile.Fd(), ownPGID, pid, &reapMu, &reaped)
	close(waitDone)
	<-watchDone
	restoreTTY()

	exit := scopeExit{rusageRSS: rusageMaxRSSBytes(&ru)}
	if werr != nil {
		exit.waitErr = werr
		return exit
	}
	exit.exitCode = waitStatusExitCode(ws)
	exit.hasExitCode = true
	exit.sigkilled = ws.Signaled() && ws.Signal() == syscall.SIGKILL
	return exit
}

// waitPiped waits for a systemd-run whose stdio is not a foreground TTY.
func waitPiped(ctx context.Context, timeout time.Duration, cmd *exec.Cmd, triggerKill context.CancelFunc, reason *atomic.Int32) scopeExit {
	waitDone := make(chan struct{})
	watchDone := startWatchdog(ctx, timeout, waitDone, reason, triggerKill)
	waitErr := cmd.Wait()
	close(waitDone)
	<-watchDone

	exit := scopeExit{rusageRSS: maxRSSBytes(cmd.ProcessState)}
	switch {
	case waitErr == nil:
		exit.exitCode = 0
		exit.hasExitCode = true
	case errors.Is(waitErr, exec.ErrWaitDelay):
		// Child exited while a descendant kept stdout/stderr open.
		if c, ok := exitCodeFromProcessState(cmd.ProcessState); ok {
			exit.exitCode = c
			exit.hasExitCode = true
			exit.sigkilled = killedBySIGKILL(waitErr, cmd.ProcessState)
		} else {
			exit.waitErr = waitErr
		}
	default:
		if c, isExit := exitCodeFromWaitErr(waitErr); isExit {
			exit.exitCode = c
			exit.hasExitCode = true
			exit.sigkilled = killedBySIGKILL(waitErr, cmd.ProcessState)
		} else {
			exit.waitErr = waitErr
		}
	}
	return exit
}

// observeExit reads the scope's final memory counters and systemd state, and
// decides whether the kernel OOM-killed it.
func (r *scopedRun) observeExit(ctx context.Context, exit scopeExit) scopeExitState {
	systemctlBin, env, unit := r.launch.systemctlBin, r.p.systemdCtlEnv, r.p.scopeUnit
	r.tracker.sampleKnownDir()

	props, propErr := queryScopeProps(ctx, systemctlBin, env, unit)
	if propErr == nil {
		applyScopeProps(r.tracker, props)
	}

	oomKilled := r.tracker.oomObserved.Load() || props.Result == "oom-kill"

	// On a SIGKILL not triggered by our own watchdog, systemd's user manager may
	// still be flipping the scope from active to failed (Result=oom-kill).
	if !oomKilled && !exit.killInvoked && exit.sigkilled && props.isTransitioning() {
		for _, delay := range defaultOOMRetryDelays {
			time.Sleep(delay)
			r.tracker.sampleKnownDir()
			if nextProps, err := queryScopeProps(ctx, systemctlBin, env, unit); err == nil {
				props = nextProps
				propErr = nil
				applyScopeProps(r.tracker, props)
			}
			if r.tracker.oomObserved.Load() || props.Result == "oom-kill" {
				oomKilled = true
				break
			}
			if !props.isTransitioning() {
				break
			}
		}
	}
	return scopeExitState{props: props, propsValid: propErr == nil, oomKilled: oomKilled}
}

// result classifies the finished run as OOM, success, cancel, wait failure,
// systemd-run launch failure, or a plain command exit code.
func (r *scopedRun) result(ctx context.Context, exit scopeExit, state scopeExitState, createWatch scopeCreateWatch) abstract.ExecResult {
	p := r.p
	peakBytes := r.tracker.bestPeakBytes()
	if peakBytes == 0 {
		peakBytes = exit.rusageRSS
	}

	res := abstract.ExecResult{
		PeakRamMiB: bytesToMiB(peakBytes),
	}
	if p.captureOutput {
		res.Stdout = exit.stdout.bytesCopy()
		res.Stderr = exit.stderr.bytesCopy()
	}

	if state.oomKilled {
		code := exit.exitCode
		if !exit.hasExitCode || code == 0 {
			code = exitCodeOOM
		}
		res.ExitCode = code
		res.Failure = &abstract.Failure{
			Kind: abstract.ErrTotalRamExceeded,
			Message: fmt.Sprintf("command exceeded hard RAM limit (%d MiB, peak %d MiB, unit %s)",
				p.maxRamMiB, res.PeakRamMiB, p.scopeUnit),
			Retryable: false,
		}
		return res
	}

	if exit.hasExitCode && exit.exitCode == 0 {
		res.ExitCode = 0
		return res
	}

	if exit.killInvoked {
		if cancelRes, ok := canceledResult(exit.cancelReason, p.timeout, res); ok {
			return cancelRes
		}
	}

	if !exit.hasExitCode {
		res.ExitCode = exitCodeInfra
		res.Failure = &abstract.Failure{
			Kind:      abstract.ErrOther,
			Message:   fmt.Sprintf("command wait failed: %v", exit.waitErr),
			Retryable: false,
		}
		return res
	}

	res.ExitCode = exit.exitCode

	// Detect systemd-run failing before creating the transient scope (rc=1).
	l := r.launch
	if exit.exitCode == 1 && !scopeObserved(createWatch, l.watchDir, l.watchTarget, l.slice, r.tracker, state.props) {
		if createWatch.active() {
			msg := fmt.Sprintf("systemd-run failed before creating scope %s", p.scopeUnit)
			if detail := firstErrorLine(res.Stderr); detail != "" {
				msg += ": " + detail
			}
			res.ExitCode = exitCodeInfra
			res.Failure = &abstract.Failure{
				Kind:      abstract.ErrMemoryCapMissing,
				Message:   msg,
				Retryable: false,
			}
		} else if _, err := queryUserRootCgroup(ctx, l.systemctlBin, p.systemdCtlEnv); err != nil {
			res.ExitCode = exitCodeInfra
			res.Failure = &abstract.Failure{
				Kind:      abstract.ErrMemoryCapMissing,
				Message:   fmt.Sprintf("systemd user session unavailable while launching scope %s: %v", p.scopeUnit, err),
				Retryable: false,
			}
		}
	}
	return res
}

func applyScopeProps(tracker *scopeTracker, props scopeProps) {
	if props.MemoryPeak > 0 {
		updateMaxInt64(&tracker.peakBytes, props.MemoryPeak)
	}
	if props.MemoryCurrent > 0 {
		updateMaxInt64(&tracker.currentBytes, props.MemoryCurrent)
	}
	if props.ControlGroup != "" {
		if dir, ok := safeScopeDir(tracker.cgroupRoot, props.ControlGroup, tracker.unitName); ok {
			tracker.setDir(dir)
			tracker.sampleDir(dir)
		}
	}
}

// scopeCleanupSpec names an exited scope for cleanupScopeAfterExit. The
// tracker supplies the cgroup root and unit name.
type scopeCleanupSpec struct {
	systemctlBin string
	env          []string
	tracker      *scopeTracker
	pid          int
	state        scopeExitState
}

func cleanupScopeAfterExit(ctx context.Context, s scopeCleanupSpec) {
	systemctlBin, env, tracker, props := s.systemctlBin, s.env, s.tracker, s.state.props
	cgroupRoot := tracker.cgroupRoot
	observedDir := tracker.dir()
	dir := observedDir
	if dir == "" && props.ControlGroup != "" {
		if d, ok := safeScopeDir(cgroupRoot, props.ControlGroup, tracker.unitName); ok {
			dir = d
		}
	}
	if dir == "" {
		dir = tracker.candidateDir
	}

	killed := false
	if dir != "" && dirExists(dir) {
		killed = writeCgroupKill(cgroupRoot, dir, tracker.unitName)
	}
	if !killed && props.isActiveOrStopping() {
		_ = systemctlKillScope(ctx, systemctlBin, env, tracker.unitName)
	}
	// Avoid signaling -pgid after reaping once systemd confirms the scope ended
	// or a tracked scope directory is already gone (limits PID-reuse window).
	scopeAlreadyEnded := s.state.propsValid && props.isEnded()
	if !killed && observedDir == "" && !scopeAlreadyEnded {
		_ = killProcessGroup(s.pid)
	}
	_ = resetFailedScopeCmd(ctx, systemctlBin, env, tracker.unitName)

	// If memory.events observed oom_kill before systemd transitioned the unit
	// from active to failed, wait briefly so reset-failed catches the transition.
	if s.state.oomKilled && props.isTransitioning() {
		for _, delay := range defaultOOMRetryDelays {
			time.Sleep(delay)
			cur, err := queryScopeProps(ctx, systemctlBin, env, tracker.unitName)
			if err != nil {
				continue
			}
			if cur.ActiveState == "failed" {
				_ = resetFailedScopeCmd(ctx, systemctlBin, env, tracker.unitName)
				return
			}
			if cur.LoadState == "not-found" || cur.ActiveState == "inactive" {
				return
			}
		}
		_ = resetFailedScopeCmd(ctx, systemctlBin, env, tracker.unitName)
	}
}

func killScopePlatform(ctx context.Context, env []string, cgroupRoot, slice, unitName string) error {
	if !isOwnedScopeUnit(unitName) {
		return fmt.Errorf("invalid systemd scope unit name %q", unitName)
	}
	pathEnv, _ := lookupEnv(env, "PATH")
	systemctlBin, err := lookPathInList("systemctl", pathEnv)
	if err != nil {
		return err
	}
	ctlCtx, cancel := boundedContext(ctx, systemdCtlTimeout)
	defer cancel()

	props, propErr := queryScopeProps(ctlCtx, systemctlBin, env, unitName)
	killed := false
	if propErr == nil && props.ControlGroup != "" {
		if dir, ok := safeScopeDir(cgroupRoot, props.ControlGroup, unitName); ok {
			killed = writeCgroupKill(cgroupRoot, dir, unitName)
		}
	}
	if !killed {
		if rootRel, err := queryUserRootCgroup(ctlCtx, systemctlBin, env); err == nil {
			if slice == "" {
				slice = defaultSlice
			}
			if dir, ok := safeScopeDir(cgroupRoot, path.Join(rootRel, slice, unitName), unitName); ok {
				killed = writeCgroupKill(cgroupRoot, dir, unitName)
			}
		}
	}
	var killErr error
	confirmedGone := propErr == nil && props.isEnded()
	if !killed && !confirmedGone {
		if err := systemctlKillScope(ctlCtx, systemctlBin, env, unitName); err != nil && !errors.Is(err, errUnitNotLoaded) {
			// Clear the error only when a follow-up query succeeds and confirms
			// the scope already unloaded or ended.
			after, afterErr := queryScopeProps(ctlCtx, systemctlBin, env, unitName)
			if afterErr != nil || !after.isEnded() {
				killErr = err
			}
		}
	}
	_ = resetFailedScopeCmd(ctlCtx, systemctlBin, env, unitName)
	return killErr
}

func resetFailedScopePlatform(ctx context.Context, env []string, unitName string) error {
	if !isOwnedScopeUnit(unitName) {
		return fmt.Errorf("invalid systemd scope unit name %q", unitName)
	}
	pathEnv, _ := lookupEnv(env, "PATH")
	systemctlBin, err := lookPathInList("systemctl", pathEnv)
	if err != nil {
		return err
	}
	ctlCtx, cancel := boundedContext(ctx, systemdCtlTimeout)
	defer cancel()
	err = resetFailedScopeCmd(ctlCtx, systemctlBin, env, unitName)
	if errors.Is(err, errUnitNotLoaded) {
		return nil
	}
	if err != nil {
		// Only swallow non-zero reset-failed when systemctl confirms the unit
		// is already unloaded or inactive.
		props, propErr := queryScopeProps(ctlCtx, systemctlBin, env, unitName)
		if propErr == nil && (props.LoadState == "not-found" || props.ActiveState == "inactive") {
			return nil
		}
	}
	return err
}

type scopeTracker struct {
	cgroupRoot        string
	unitName          string
	candidateDir      string
	enableOOMGroupCgv bool

	mu           sync.Mutex
	discovered   string
	oomGroupOnce sync.Once
	peakBytes    atomic.Int64
	currentBytes atomic.Int64
	oomObserved  atomic.Bool
}

func (s *scopeTracker) dir() string {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.discovered
}

func (s *scopeTracker) setDir(dir string) {
	if dir == "" {
		return
	}
	s.mu.Lock()
	s.discovered = dir
	s.mu.Unlock()
	if s.enableOOMGroupCgv {
		// On systemd < 253 where -p OOMPolicy=kill is rejected on scope units,
		// best-effort enable cgroup-wide OOM termination directly via cgroupfs.
		s.oomGroupOnce.Do(func() {
			if f, err := os.OpenFile(filepath.Join(dir, "memory.oom.group"), os.O_WRONLY, 0); err == nil {
				_, _ = f.WriteString("1\n")
				_ = f.Close()
			}
		})
	}
}

func (s *scopeTracker) resolveDir(pid int) string {
	if d := s.dir(); d != "" {
		return d
	}
	if pid > 0 {
		if data, err := os.ReadFile(fmt.Sprintf("/proc/%d/cgroup", pid)); err == nil {
			if rel, ok := parseCgroupV2Path(string(data)); ok {
				// Only accept the cgroup path once systemd-run has actually moved
				// the process into our transient unit; before that /proc/pid/cgroup
				// points to the caller's own service cgroup.
				if dir, ok := safeScopeDir(s.cgroupRoot, rel, s.unitName); ok {
					s.setDir(dir)
					return dir
				}
			}
		}
	}
	if s.candidateDir != "" && dirExists(s.candidateDir) {
		s.setDir(s.candidateDir)
		return s.candidateDir
	}
	return ""
}

func (s *scopeTracker) samplePID(pid int) {
	dir := s.resolveDir(pid)
	if dir == "" {
		return
	}
	s.sampleDir(dir)
}

func (s *scopeTracker) sampleKnownDir() {
	dir := s.dir()
	if dir == "" {
		dir = s.candidateDir
	}
	if dir == "" {
		return
	}
	s.sampleDir(dir)
}

func (s *scopeTracker) sampleDir(dir string) {
	if data, err := os.ReadFile(filepath.Join(dir, "memory.peak")); err == nil {
		if v, ok := parsePositiveInt64(string(data)); ok {
			updateMaxInt64(&s.peakBytes, v)
		}
	}
	if data, err := os.ReadFile(filepath.Join(dir, "memory.current")); err == nil {
		if v, ok := parsePositiveInt64(string(data)); ok {
			updateMaxInt64(&s.currentBytes, v)
		}
	}
	if data, err := os.ReadFile(filepath.Join(dir, "memory.events")); err == nil {
		if parseMemoryEventsOOMKill(string(data)) > 0 {
			s.oomObserved.Store(true)
		}
	}
}

func (s *scopeTracker) bestPeakBytes() int64 {
	if v := s.peakBytes.Load(); v > 0 {
		return v
	}
	return s.currentBytes.Load()
}

type scopeProps struct {
	LoadState     string
	ActiveState   string
	SubState      string
	Result        string
	ControlGroup  string
	MemoryPeak    int64
	MemoryCurrent int64
}

func (p scopeProps) isActiveOrStopping() bool {
	switch p.ActiveState {
	case "active", "activating", "deactivating", "reloading":
		return true
	default:
		return false
	}
}

func (p scopeProps) isTransitioning() bool {
	if p.LoadState != "loaded" {
		return false
	}
	return p.ActiveState != "inactive" && p.ActiveState != "failed"
}

func (p scopeProps) isEnded() bool {
	return p.LoadState == "not-found" || p.ActiveState == "inactive" || p.ActiveState == "failed"
}

func queryUserRootCgroup(ctx context.Context, systemctlBin string, env []string) (string, error) {
	cmd := exec.CommandContext(ctx, systemctlBin,
		"--user", "show", "-p", "ControlGroup", "--value", "--", "-.slice")
	cmd.Env = env
	var out, errBuf bytes.Buffer
	cmd.Stdout = &out
	cmd.Stderr = &errBuf
	if err := cmd.Run(); err != nil {
		msg := strings.TrimSpace(errBuf.String())
		if msg != "" {
			return "", fmt.Errorf("%v: %s", err, msg)
		}
		return "", err
	}
	rel := strings.TrimSpace(out.String())
	if rel == "" || !strings.HasPrefix(rel, "/") {
		return "", fmt.Errorf("empty ControlGroup from user systemd manager")
	}
	return rel, nil
}

func queryScopeProps(ctx context.Context, systemctlBin string, env []string, unitName string) (scopeProps, error) {
	cmd := exec.CommandContext(ctx, systemctlBin,
		"--user", "show",
		"-p", "LoadState",
		"-p", "ActiveState",
		"-p", "SubState",
		"-p", "Result",
		"-p", "ControlGroup",
		"-p", "MemoryPeak",
		"-p", "MemoryCurrent",
		"--", unitName)
	cmd.Env = env
	var out, errBuf bytes.Buffer
	cmd.Stdout = &out
	cmd.Stderr = &errBuf
	if err := cmd.Run(); err != nil {
		msg := strings.TrimSpace(errBuf.String())
		if msg != "" {
			return scopeProps{}, fmt.Errorf("%w: %s", err, msg)
		}
		return scopeProps{}, err
	}
	parsed := parseSystemctlShow(out.String())
	if parsed.LoadState == "" && parsed.ActiveState == "" {
		return scopeProps{}, errors.New("empty systemctl show output")
	}
	return parsed, nil
}

func queryScopeDirFromSystemd(systemctlBin string, env []string, cgroupRoot, unitName string) string {
	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Second)
	defer cancel()
	props, err := queryScopeProps(ctx, systemctlBin, env, unitName)
	if err != nil || props.ControlGroup == "" {
		return ""
	}
	dir, ok := safeScopeDir(cgroupRoot, props.ControlGroup, unitName)
	if !ok {
		return ""
	}
	return dir
}

var errUnitNotLoaded = errors.New("unit not loaded")

func systemctlKillScope(ctx context.Context, systemctlBin string, env []string, unitName string) error {
	cmd := exec.CommandContext(ctx, systemctlBin,
		"--user", "kill", "--signal=SIGKILL", "--", unitName)
	cmd.Env = env
	var errBuf bytes.Buffer
	cmd.Stderr = &errBuf
	err := cmd.Run()
	if err != nil && isUnitNotLoadedMsg(errBuf.String()) {
		return errUnitNotLoaded
	}
	return err
}

func resetFailedScopeCmd(ctx context.Context, systemctlBin string, env []string, unitName string) error {
	cmd := exec.CommandContext(ctx, systemctlBin,
		"--user", "reset-failed", "--", unitName)
	cmd.Env = env
	var errBuf bytes.Buffer
	cmd.Stderr = &errBuf
	err := cmd.Run()
	if err != nil && isUnitNotLoadedMsg(errBuf.String()) {
		return errUnitNotLoaded
	}
	return err
}

func isUnitNotLoadedMsg(msg string) bool {
	lower := strings.ToLower(msg)
	return strings.Contains(lower, "not loaded") || strings.Contains(lower, "could not be found")
}

// writeCgroupKill terminates every process inside the transient scope by writing
// "1\n" directly to <scope>/cgroup.kill without blocking on D-Bus. It verifies
// the directory sits strictly inside cgroupRoot and its basename equals unitName
// so it can never signal a parent slice or service cgroup.
func writeCgroupKill(cgroupRoot, dir, unitName string) bool {
	if !isValidScopeUnit(unitName) || dir == "" {
		return false
	}
	cleanRoot := filepath.Clean(cgroupRoot)
	cleanDir := filepath.Clean(dir)
	if filepath.Base(cleanDir) != unitName {
		return false
	}
	rel, err := filepath.Rel(cleanRoot, cleanDir)
	if err != nil || rel == "." || strings.HasPrefix(rel, "..") {
		return false
	}
	f, err := os.OpenFile(filepath.Join(cleanDir, "cgroup.kill"), os.O_WRONLY, 0)
	if err != nil {
		return false
	}
	_, werr := f.WriteString("1\n")
	cerr := f.Close()
	return werr == nil && cerr == nil
}

func dirExists(dir string) bool {
	info, err := os.Stat(dir)
	return err == nil && info.IsDir()
}

type systemdRunCaps struct {
	majorVersion   int
	noExpandEnv    bool
	oomPolicyScope bool
}

var systemdCapsCache sync.Map // map[string]systemdRunCaps keyed by resolved binary path

// probeSystemdRunCaps discovers version-gated flags supported by systemdRunBin:
// `--expand-environment=no` (systemd 256+) and `-p OOMPolicy=kill` on transient
// scope units (systemd 253+). Only successful probes are cached so a transient
// error never poisons subsequent calls or silently drops flags.
func probeSystemdRunCaps(ctx context.Context, systemdRunBin string) (systemdRunCaps, error) {
	if cached, ok := systemdCapsCache.Load(systemdRunBin); ok {
		return cached.(systemdRunCaps), nil
	}

	verCtx, cancelVer := boundedContext(ctx, systemdCtlTimeout)
	defer cancelVer()
	verOut, err := exec.CommandContext(verCtx, systemdRunBin, "--version").CombinedOutput()
	if err != nil {
		return systemdRunCaps{}, fmt.Errorf("probe systemd-run --version failed: %w", err)
	}
	major, ok := parseSystemdMajorVersion(string(verOut))
	if !ok {
		return systemdRunCaps{}, fmt.Errorf("probe systemd-run --version: unrecognized output %q", firstErrorLine(verOut))
	}

	helpCtx, cancelHelp := boundedContext(ctx, systemdCtlTimeout)
	defer cancelHelp()
	helpOut, err := exec.CommandContext(helpCtx, systemdRunBin, "--help").CombinedOutput()
	if err != nil {
		return systemdRunCaps{}, fmt.Errorf("probe systemd-run --help failed: %w", err)
	}

	caps := systemdRunCaps{
		majorVersion:   major,
		noExpandEnv:    strings.Contains(string(helpOut), "--expand-environment"),
		oomPolicyScope: major >= 253,
	}
	systemdCapsCache.Store(systemdRunBin, caps)
	return caps, nil
}

func parseSystemdMajorVersion(raw string) (int, bool) {
	for _, line := range strings.Split(raw, "\n") {
		line = strings.TrimSpace(line)
		if line == "" {
			continue
		}
		fields := strings.Fields(line)
		if len(fields) < 2 || !strings.EqualFold(fields[0], "systemd") {
			return 0, false
		}
		tok := fields[1]
		end := 0
		for end < len(tok) && tok[end] >= '0' && tok[end] <= '9' {
			end++
		}
		if end == 0 {
			return 0, false
		}
		n, err := strconv.Atoi(tok[:end])
		if err != nil || n <= 0 {
			return 0, false
		}
		return n, true
	}
	return 0, false
}

func safeCgroupSubdir(cgroupRoot, rel string) (string, bool) {
	if !strings.HasPrefix(rel, "/") || strings.ContainsRune(rel, 0) {
		return "", false
	}
	// Reject explicit traversal segments before path.Clean collapses them.
	for _, seg := range strings.Split(rel, "/") {
		if seg == ".." {
			return "", false
		}
	}
	cleanedRel := path.Clean(rel)
	if cleanedRel == "/" {
		return "", false
	}
	root := filepath.Clean(cgroupRoot)
	joined := filepath.Join(root, filepath.FromSlash(strings.TrimPrefix(cleanedRel, "/")))
	check, err := filepath.Rel(root, joined)
	if err != nil || check == "." || strings.HasPrefix(check, "..") {
		return "", false
	}
	return joined, true
}

func safeScopeDir(cgroupRoot, rel, unitName string) (string, bool) {
	if !isValidScopeUnit(unitName) {
		return "", false
	}
	dir, ok := safeCgroupSubdir(cgroupRoot, rel)
	if !ok {
		return "", false
	}
	if filepath.Base(dir) != unitName {
		return "", false
	}
	return dir, true
}

func parseCgroupV2Path(content string) (string, bool) {
	for _, line := range strings.Split(content, "\n") {
		line = strings.TrimSpace(line)
		if strings.HasPrefix(line, "0::") {
			p := strings.TrimPrefix(line, "0::")
			if strings.HasPrefix(p, "/") {
				return p, true
			}
		}
	}
	return "", false
}

func containsControllerToken(content, controller string) bool {
	for _, tok := range strings.Fields(content) {
		if tok == controller {
			return true
		}
	}
	return false
}

func parseMemoryEventsOOMKill(content string) int64 {
	var total int64
	for _, line := range strings.Split(content, "\n") {
		fields := strings.Fields(line)
		if len(fields) != 2 {
			continue
		}
		if fields[0] != "oom_kill" && fields[0] != "oom_group_kill" {
			continue
		}
		if v, err := strconv.ParseInt(fields[1], 10, 64); err == nil && v > 0 {
			if v > total {
				total = v
			}
		}
	}
	return total
}

func parseSystemctlShow(content string) scopeProps {
	var p scopeProps
	for _, line := range strings.Split(content, "\n") {
		line = strings.TrimSpace(line)
		if line == "" {
			continue
		}
		eq := strings.IndexByte(line, '=')
		if eq <= 0 {
			continue
		}
		k := line[:eq]
		v := strings.TrimSpace(line[eq+1:])
		switch k {
		case "LoadState":
			p.LoadState = v
		case "ActiveState":
			p.ActiveState = v
		case "SubState":
			p.SubState = v
		case "Result":
			p.Result = v
		case "ControlGroup":
			p.ControlGroup = v
		case "MemoryPeak":
			if n, ok := parsePositiveInt64(v); ok {
				p.MemoryPeak = n
			}
		case "MemoryCurrent":
			if n, ok := parsePositiveInt64(v); ok {
				p.MemoryCurrent = n
			}
		}
	}
	return p
}

func parsePositiveInt64(raw string) (int64, bool) {
	s := strings.TrimSpace(raw)
	if s == "" || s == "[not set]" || s == "infinity" || s == "max" {
		return 0, false
	}
	// systemd encodes unset uint64 counters as math.MaxUint64 in some properties.
	u, err := strconv.ParseUint(s, 10, 64)
	if err != nil || u == 0 || u > 1<<62 {
		return 0, false
	}
	return int64(u), true
}

func updateMaxInt64(dst *atomic.Int64, val int64) {
	if val <= 0 {
		return
	}
	for {
		cur := dst.Load()
		if val <= cur {
			return
		}
		if dst.CompareAndSwap(cur, val) {
			return
		}
	}
}

func boundedContext(parent context.Context, d time.Duration) (context.Context, context.CancelFunc) {
	if dl, ok := parent.Deadline(); ok {
		if time.Until(dl) <= d {
			return context.WithCancel(parent)
		}
	}
	return context.WithTimeout(parent, d)
}

type scopeCreateWatch struct {
	fd int
}

func openScopeCreateWatch(sliceDir string) scopeCreateWatch {
	if sliceDir == "" {
		return scopeCreateWatch{fd: -1}
	}
	fd, err := syscall.InotifyInit1(syscall.IN_CLOEXEC | syscall.IN_NONBLOCK)
	if err != nil {
		return scopeCreateWatch{fd: -1}
	}
	if _, err := syscall.InotifyAddWatch(fd, sliceDir, syscall.IN_CREATE|syscall.IN_ONLYDIR); err != nil {
		_ = syscall.Close(fd)
		return scopeCreateWatch{fd: -1}
	}
	return scopeCreateWatch{fd: fd}
}

func (w scopeCreateWatch) active() bool {
	return w.fd >= 0
}

func (w *scopeCreateWatch) close() {
	if w.fd >= 0 {
		_ = syscall.Close(w.fd)
		w.fd = -1
	}
}

// seen reports whether the kernel recorded an IN_CREATE event for unitName
// under the watched slice directory. Queue overflow returns overflow=true so
// callers treat a missed event as inconclusive rather than failing closed.
func (w scopeCreateWatch) seen(unitName string) (created, overflow bool) {
	if w.fd < 0 {
		return false, false
	}
	buf := make([]byte, 4096)
	for {
		n, err := syscall.Read(w.fd, buf)
		if n > 0 {
			evCreated, evOverflow := scanInotifyEvents(buf[:n], unitName)
			if evCreated {
				created = true
			}
			if evOverflow {
				overflow = true
			}
		}
		if err != nil {
			if errors.Is(err, syscall.EINTR) {
				continue
			}
			return created, overflow
		}
		if n == 0 {
			return created, overflow
		}
	}
}

func scanInotifyEvents(data []byte, unitName string) (created, overflow bool) {
	const hdrSize = syscall.SizeofInotifyEvent
	off := 0
	for off+hdrSize <= len(data) {
		mask := binary.NativeEndian.Uint32(data[off+4 : off+8])
		nameLenU := binary.NativeEndian.Uint32(data[off+12 : off+16])
		if mask&syscall.IN_Q_OVERFLOW != 0 {
			overflow = true
		}
		off += hdrSize
		if uint64(nameLenU) > uint64(len(data)-off) {
			break
		}
		nameLen := int(nameLenU)
		if nameLen > 0 && mask&syscall.IN_CREATE != 0 {
			raw := bytes.TrimRight(data[off:off+nameLen], "\x00")
			if string(raw) == unitName {
				created = true
			}
		}
		off += nameLen
	}
	return created, overflow
}

func scopeObserved(w scopeCreateWatch, watchDir, target, slice string, tracker *scopeTracker, props scopeProps) bool {
	if tracker.dir() != "" || props.LoadState == "loaded" || props.MemoryPeak > 0 {
		return true
	}
	if !w.active() {
		return false
	}
	created, overflow := w.seen(target)
	if created || overflow {
		return true
	}
	// If watching the user root for slice materialization, treat an
	// already-present slice as inconclusive to avoid a race with a
	// concurrent slice creation before opening the inotify watch.
	return target == slice && watchDir != "" && dirExists(filepath.Join(watchDir, slice))
}

func firstErrorLine(stderr []byte) string {
	s := strings.TrimSpace(string(stderr))
	if s == "" {
		return ""
	}
	if nl := strings.IndexByte(s, '\n'); nl >= 0 {
		s = strings.TrimSpace(s[:nl])
	}
	const maxLen = 200
	if len(s) > maxLen {
		return s[:maxLen] + "..."
	}
	return s
}
