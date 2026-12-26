//go:build linux

package runner

import (
	"context"
	"fmt"
	"os"
	"path"
	"path/filepath"
	"sync"
	"sync/atomic"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/fsutil"
)

const scopeSampleInterval = 10 * time.Millisecond

var defaultOOMRetryDelays = []time.Duration{
	10 * time.Millisecond,
	20 * time.Millisecond,
	40 * time.Millisecond,
	60 * time.Millisecond,
	80 * time.Millisecond,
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

	createWatch := openScopeCreateWatch(launch.watchDir)
	defer createWatch.close()

	exit, err := superviseUnix(ctx, superviseConfig{
		bin:    launch.systemdRunBin,
		args:   launch.args,
		env:    p.scopeEnv,
		params: p,
		beforeStart: func() {
			if p.scopeObserver != nil {
				p.scopeObserver(p.scopeUnit)
			}
		},
		onStart: func(pid int) func() {
			return startScopeSampler(r.tracker, pid)
		},
		killTree: r.killTree,
	})
	if err != nil {
		return r.startFailure(err)
	}

	ctlCtx, cancelCtl := context.WithTimeout(context.Background(), systemdCtlTimeout)
	defer cancelCtl()
	state := r.observeExit(ctlCtx, exit)

	r.cleanupAfterExit(ctlCtx, exit, state)

	return r.result(ctlCtx, exit, state, createWatch)
}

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

type scopedRun struct {
	p       runParams
	launch  scopeLaunch
	tracker *scopeTracker
}

type scopeExitState struct {
	props      scopeProps
	propsValid bool
	oomKilled  bool
}

func planScopeLaunch(ctx context.Context, p runParams) (scopeLaunch, abstract.ExecResult, bool) {
	systemdRunBin := p.probe.systemdRunBin
	if systemdRunBin == "" {
		var err error
		systemdRunBin, _, err = resolveExecutable("systemd-run", "/", p.controlPath)
		if err != nil {
			return scopeLaunch{}, failedResult(exitCodeInfra, abstract.ErrMemoryCapMissing,
				fmt.Sprintf("hard memory cap unavailable: systemd-run not found (%v)", err), false), false
		}
	}
	systemctlBin := p.probe.systemctlBin
	if systemctlBin == "" {
		var err error
		systemctlBin, _, err = resolveExecutable("systemctl", "/", p.controlPath)
		if err != nil {
			return scopeLaunch{}, failedResult(exitCodeInfra, abstract.ErrMemoryCapMissing,
				fmt.Sprintf("hard memory cap unavailable: systemctl not found (%v)", err), false), false
		}
	}

	l := scopeLaunch{
		systemdRunBin: systemdRunBin,
		systemctlBin:  systemctlBin,
		slice:         p.slice,
	}
	userRootRel := p.probe.userRootRel
	if userRootRel == "" {
		rootCtx, cancelRoot := context.WithTimeout(ctx, systemdCtlTimeout)
		if rel, err := queryUserRootCgroup(rootCtx, systemctlBin, p.systemdCtlEnv); err == nil {
			userRootRel = rel
		}
		cancelRoot()
	}
	if userRootRel != "" {
		if sd, ok := safeCgroupSubdir(p.cgroupRoot, path.Join(userRootRel, l.slice)); ok && dirExists(sd) {
			l.watchDir = sd
			l.watchTarget = p.scopeUnit
		} else if rootDir, ok := safeCgroupSubdir(p.cgroupRoot, userRootRel); ok && dirExists(rootDir) {
			l.watchDir = rootDir
			l.watchTarget = l.slice
		}
		if dir, ok := safeScopeDir(p.cgroupRoot, path.Join(userRootRel, l.slice, p.scopeUnit), p.scopeUnit); ok {
			l.candidateDir = dir
		}
	}

	caps := p.probe.caps
	if !p.probe.hasCaps {
		var err error
		caps, err = probeSystemdRunCaps(ctx, systemdRunBin)
		if err != nil {
			if res, canceled := contextResult(ctx); canceled {
				return scopeLaunch{}, res, false
			}
			return scopeLaunch{}, failedResult(exitCodeInfra, abstract.ErrMemoryCapMissing,
				fmt.Sprintf("hard memory cap unavailable: %v", err), false), false
		}
	}
	l.oomPolicyScope = caps.oomPolicyScope
	l.args = systemdRunArgs(p, l.slice, caps)
	return l, abstract.ExecResult{}, true
}

func systemdRunArgs(p runParams, slice string, caps systemdRunCaps) []string {
	args := make([]string, 0, 16+2*len(p.scopeSetEnv)+len(p.args))
	args = append(args,
		"--user",
		"--scope",
		"--unit="+p.scopeUnit,
		"--quiet",
		"--slice="+slice,
	)
	if caps.noExpandEnv {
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
		args = append(args, "-p", "OOMPolicy=kill")
	}
	args = append(args, "--", p.resolvedCmd)
	return append(args, p.args...)
}

func (r *scopedRun) killTree(pid int) bool {
	p, tracker := r.p, r.tracker
	dir := tracker.resolveDir(pid)
	if dir != "" {
		tracker.sampleDir(dir)
	}
	killedCgroup := dir != "" && writeCgroupKill(p.cgroupRoot, dir, p.scopeUnit)
	killedPgrp := killProcessGroup(pid) == nil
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

func (r *scopedRun) startFailure(err error) abstract.ExecResult {
	cleanupCtx, cancel := context.WithTimeout(context.Background(), systemdCtlTimeout)
	_ = resetFailedScopeCmd(cleanupCtx, r.launch.systemctlBin, r.p.systemdCtlEnv, r.p.scopeUnit)
	cancel()
	_, kind, retryable := classifyStartErr(err)
	if kind == abstract.ErrInvalidInput {
		kind = abstract.ErrMemoryCapMissing
	}
	return failedResult(exitCodeInfra, kind,
		fmt.Sprintf("failed to start systemd-run scope %s: %v", r.p.scopeUnit, err), retryable)
}

func startScopeSampler(tracker *scopeTracker, pid int) func() {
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

func (r *scopedRun) observeExit(ctx context.Context, exit procExit) scopeExitState {
	systemctlBin, env, unit := r.launch.systemctlBin, r.p.systemdCtlEnv, r.p.scopeUnit
	r.tracker.sampleKnownDir()

	props, propErr := queryScopeProps(ctx, systemctlBin, env, unit)
	if propErr == nil {
		applyScopeProps(r.tracker, props)
	}

	oomKilled := r.tracker.oomObserved.Load() || props.Result == "oom-kill"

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

func (r *scopedRun) result(ctx context.Context, exit procExit, state scopeExitState, createWatch scopeCreateWatch) abstract.ExecResult {
	p := r.p
	peakBytes := r.tracker.bestPeakBytes()
	if peakBytes == 0 {
		peakBytes = exit.rusageRSS
	}

	res := abstract.ExecResult{
		PeakRamMiB: abstract.MiB(fsutil.BytesToMiBCeil(peakBytes)),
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
	updateMaxInt64(&tracker.peakBytes, props.MemoryPeak)
	updateMaxInt64(&tracker.currentBytes, props.MemoryCurrent)
	if props.ControlGroup != "" {
		if dir, ok := safeScopeDir(tracker.cgroupRoot, props.ControlGroup, tracker.unitName); ok {
			tracker.setDir(dir)
			tracker.sampleDir(dir)
		}
	}
}

func (r *scopedRun) cleanupAfterExit(ctx context.Context, exit procExit, state scopeExitState) {
	systemctlBin, env, tracker, props := r.launch.systemctlBin, r.p.systemdCtlEnv, r.tracker, state.props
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
	scopeAlreadyEnded := state.propsValid && props.isEnded()
	if !killed && observedDir == "" && !scopeAlreadyEnded {
		_ = killProcessGroup(exit.pid)
	}
	_ = resetFailedScopeCmd(ctx, systemctlBin, env, tracker.unitName)

	if (state.oomKilled || exit.killInvoked) && props.isTransitioning() {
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
