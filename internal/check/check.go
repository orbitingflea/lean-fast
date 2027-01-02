// Package check implements daemonless, one-shot Lean 4 module checking behind
// abstract.CheckFn.
//
// Each Check call holds one zero-RAM shared session lease under
// <cacheDir>/tickets for the full invocation (blocking exclusive Clean/Exec
// operations from mutating the cache mid-run) and acquires at most one
// per-subprocess check RAM slot around each uncached Lean subprocess (dynamic
// lakefile evaluation or one-shot worker), releasing the RAM slot as soon as
// that subprocess exits. Holding at most one RAM slot inside the session makes
// cross-process hold-and-wait deadlocks impossible and lets per-file dynamic
// RAM sizing reserve only what each module needs.
package check

import (
	"context"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/lakefile"
	"github.com/orbitingflea/lean-fast/internal/memgate"
	"github.com/orbitingflea/lean-fast/internal/store"
	"github.com/orbitingflea/lean-fast/internal/tickets"
	"github.com/orbitingflea/lean-fast/internal/workspace"
)

var runScratchSeq atomic.Uint64

// Option configures optional Check overrides used for deterministic testing.
type Option func(*checkOptions)

type checkOptions struct {
	nowFn            func() time.Time
	baseEnv          []string
	hasBaseEnv       bool
	workerBin        string
	sampleInterval   time.Duration
	memSampleFn      func(pid, pgid int) int64
	stampObserver    func(stampMetrics)
	claimObserver    func(module string, claimMiB abstract.MiB, isRetry bool)
	moduleTimeoutCtx   func(context.Context, time.Duration) (context.Context, context.CancelFunc)
	workerBuildTimeout time.Duration
	beforeSession      func(cacheDir string) *abstract.Failure
}

// WithNow overrides the wall clock used for cache timestamps and LRU disk budget
// eviction checks (including the 24-hour eviction window).
func WithNow(fn func() time.Time) Option {
	return func(o *checkOptions) {
		if fn != nil {
			o.nowFn = fn
		}
	}
}

// WithBaseEnv overrides the inherited base environment (default os.Environ())
// before toolchain scrubbing and req.ForwardEnvKeys filtering.
func WithBaseEnv(env []string) Option {
	return func(o *checkOptions) {
		o.hasBaseEnv = true
		o.baseEnv = append([]string(nil), env...)
	}
}

// WithBeforeSession runs fn with the canonical cacheDir immediately before
// acquiring the shared session lock, aborting without waiting on non-nil failure.
func WithBeforeSession(fn func(cacheDir string) *abstract.Failure) Option {
	return func(o *checkOptions) {
		o.beforeSession = fn
	}
}

func withWorkerBinary(binPath string) Option {
	return func(o *checkOptions) {
		o.workerBin = binPath
	}
}

func withMemSampleFn(fn func(pid, pgid int) int64) Option {
	return func(o *checkOptions) {
		o.memSampleFn = fn
	}
}

func withSampleInterval(d time.Duration) Option {
	return func(o *checkOptions) {
		o.sampleInterval = d
	}
}

func withStampObserver(fn func(stampMetrics)) Option {
	return func(o *checkOptions) {
		o.stampObserver = fn
	}
}

func withClaimObserver(fn func(module string, claimMiB abstract.MiB, isRetry bool)) Option {
	return func(o *checkOptions) {
		o.claimObserver = fn
	}
}

func withModuleTimeoutCtx(fn func(context.Context, time.Duration) (context.Context, context.CancelFunc)) Option {
	return func(o *checkOptions) {
		o.moduleTimeoutCtx = fn
	}
}

func withWorkerBuildTimeout(d time.Duration) Option {
	return func(o *checkOptions) {
		o.workerBuildTimeout = d
	}
}

// queueBudget tracks cumulative flock queue waiting across the session lease
// and all per-subprocess RAM slot acquisitions in one Check invocation against
// cfg.MaxQueueWait.
type queueBudget struct {
	mu      sync.Mutex
	maxWait time.Duration
	waited  time.Duration
}

func (q *queueBudget) totalWait() time.Duration {
	q.mu.Lock()
	defer q.mu.Unlock()
	return q.waited
}

func (q *queueBudget) remaining() (time.Duration, bool) {
	q.mu.Lock()
	defer q.mu.Unlock()
	if q.maxWait <= 0 {
		return 0, false
	}
	return q.maxWait - q.waited, true
}

func (q *queueBudget) addWait(w time.Duration) {
	if w <= 0 {
		return
	}
	q.mu.Lock()
	q.waited += w
	q.mu.Unlock()
}

func (q *queueBudget) acquireSession(ctx context.Context, cacheDir string, inJob bool) (*tickets.Session, *abstract.Failure) {
	acquire := tickets.AcquireSession
	if inJob {
		acquire = tickets.AcquireJobSession
	}
	session, w, f := acquire(ctx, cacheDir, q.maxWait)
	q.addWait(w)
	return session, f
}

func (q *queueBudget) acquireSlot(ctx context.Context, session *tickets.Session, claimMiB abstract.MiB) (*tickets.Lease, *abstract.Failure) {
	rem, bounded := q.remaining()
	if bounded {
		if rem <= 0 {
			return session.TryAcquireCheck(ctx, claimMiB)
		}
		lease, w, f := session.AcquireCheck(ctx, claimMiB, rem)
		q.addWait(w)
		return lease, f
	}
	lease, w, f := session.AcquireCheck(ctx, claimMiB, 0)
	q.addWait(w)
	return lease, f
}

func (q *queueBudget) acquireConcurrencySlot(ctx context.Context, session *tickets.Session) (*tickets.Lease, *abstract.Failure) {
	rem, bounded := q.remaining()
	if bounded {
		if rem <= 0 {
			return session.TryAcquireConcurrencySlot(ctx)
		}
		lease, w, f := session.AcquireConcurrencySlot(ctx, rem)
		q.addWait(w)
		return lease, f
	}
	lease, w, f := session.AcquireConcurrencySlot(ctx, 0)
	q.addWait(w)
	return lease, f
}

func (q *queueBudget) claimMemgate(ctx context.Context, mg *memgate.Client, claimMiB abstract.MiB, name string) (*memgate.Lease, *abstract.Failure) {
	var maxWait time.Duration
	if rem, bounded := q.remaining(); bounded {
		maxWait = rem
		if rem <= 0 {
			maxWait = -1
		}
	}
	lease, w, f := mg.Claim(ctx, int64(claimMiB)*mibBytes, maxWait, name)
	q.addWait(w)
	return lease, f
}

// subprocessGate admits one uncached Lean subprocess at a time per caller.
// Without memgated it takes a RAM-sized check slot in the local tickets
// session. With memgated it takes, in this order, a memgated claim and then a
// zero-RAM local concurrency slot, and runs the subprocess in the claimed
// memgate.slice scope. Claiming first matches a check nested in a memrun job,
// which holds the job's claim before it takes a local slot, so no slot holder
// ever waits in memgated.
type subprocessGate struct {
	qBudget *queueBudget
	session *tickets.Session
	mg      *memgate.Client
}

// admission is a granted subprocess slot. wrap is nil when no scope applies.
// release must run only after the subprocess has been reaped.
type admission struct {
	wrap    func(bin string, args, env []string) (string, []string, []string)
	release func()
}

func (g *subprocessGate) acquire(ctx context.Context, claimMiB abstract.MiB, name string) (admission, *abstract.Failure) {
	if g.mg == nil {
		lease, f := g.qBudget.acquireSlot(ctx, g.session, claimMiB)
		if f != nil {
			return admission{}, f
		}
		return admission{release: func() { _ = lease.Release() }}, nil
	}
	mgLease, f := g.qBudget.claimMemgate(ctx, g.mg, claimMiB, name)
	if f != nil {
		return admission{}, f
	}
	slot, f := g.qBudget.acquireConcurrencySlot(ctx, g.session)
	if f != nil {
		_ = mgLease.Release()
		return admission{}, f
	}
	unit, mg := mgLease.Unit(), g.mg
	return admission{
		wrap: func(bin string, args, env []string) (string, []string, []string) {
			return mg.WrapUncappedScope(unit, bin, args, env)
		},
		release: func() {
			_ = slot.Release()
			_ = mgLease.Release()
		},
	}, nil
}

// Check validates req against cfg, enforces fail-fast host RAM admission via
// <cacheDir>/host.json (never clamping), holds a zero-RAM shared session lease
// across the invocation, opens <cacheDir>/cache.sqlite, and runs uncached Lean
// subprocesses under per-file cross-process flock check RAM slots with zero
// idle retention.
//
// Check never modifies ProjectDir, SharedDepsDir, or the Lean toolchain, and
// forces LAKE_CACHE_DIR="" on every spawned lean/lake/worker subprocess.
func Check(ctx context.Context, cfg abstract.Config, req abstract.CheckRequest, opts ...Option) abstract.CheckResult {
	startAll := time.Now()
	if ctx == nil {
		ctx = context.Background()
	}
	o := checkOptions{nowFn: time.Now}
	for _, opt := range opts {
		if opt != nil {
			opt(&o)
		}
	}
	finish := func(res abstract.CheckResult) abstract.CheckResult {
		return finalizeCheckResult(res, startAll)
	}

	if f := failureFromContext(ctx); f != nil {
		return finish(abstract.CheckResult{Failure: f})
	}

	vin, vFail := validateInputs(cfg, req)
	if vFail != nil {
		return finish(abstract.CheckResult{Failure: vFail})
	}

	baseEnv := os.Environ()
	if o.hasBaseEnv {
		baseEnv = o.baseEnv
	}
	// memgated, when present, replaces host max_total_ram_mib as the RAM
	// arbiter shared with every other memgate client on this machine.
	mg := memgate.Discover(ctx, baseEnv)

	budget, bFail := resolveCheckRamBudget(ctx, vin, req.MaxRamPerFileMiB, mg)
	if bFail != nil {
		return finish(abstract.CheckResult{Failure: bFail})
	}

	if f := failureFromContext(ctx); f != nil {
		return finish(abstract.CheckResult{Failure: f})
	}

	if o.beforeSession != nil {
		if f := o.beforeSession(vin.cacheDir); f != nil {
			return finish(abstract.CheckResult{Failure: f})
		}
	}

	qBudget := &queueBudget{maxWait: cfg.MaxQueueWait}

	// Hold a zero-RAM shared session lease across the entire Check invocation
	// (including SQLite access, CAS reads/publishes, and EnforceBudget) so
	// exclusive Clean/Exec runs cannot race with active checks. Inside a memrun
	// job the session does not queue behind a waiting exec, which may itself
	// wait on a check that waits in memgated for this job's RAM.
	session, acqFail := qBudget.acquireSession(ctx, vin.cacheDir, memgate.InJob(baseEnv))
	if acqFail != nil {
		return finish(abstract.CheckResult{
			QueueWait: qBudget.totalWait(),
			Failure:   acqFail,
		})
	}
	var run *checkRun
	defer func() {
		if run != nil {
			_ = run.exclLease.Release()
		}
		_ = session.Release()
	}()

	if f := failureFromContext(ctx); f != nil {
		return finish(abstract.CheckResult{
			QueueWait: qBudget.totalWait(),
			Failure:   f,
		})
	}

	st, err := store.Open(vin.cacheDir, store.WithNow(o.nowFn))
	if err != nil {
		return finish(abstract.CheckResult{
			QueueWait: qBudget.totalWait(),
			Failure:   classifyStoreError(err),
		})
	}
	defer func() {
		_ = st.Close()
	}()

	run = &checkRun{
		req:            req,
		opts:           o,
		vin:            vin,
		baseEnv:        baseEnv,
		clientEnv:      buildClientEnv(baseEnv, req.ForwardEnvKeys),
		budget:         budget,
		qBudget:        qBudget,
		session:        session,
		store:          st,
		gate:           &subprocessGate{qBudget: qBudget, session: session, mg: mg},
		temps:          runTempDirs{cacheDir: vin.cacheDir},
		limitAnonBytes: int64(budget.claimMiB) * mibBytes,
	}
	defer run.temps.cleanup()
	return finish(run.execute(ctx))
}

// finalizeCheckResult stamps the total elapsed time and derives Passed from
// the run failure and every module result.
func finalizeCheckResult(res abstract.CheckResult, start time.Time) abstract.CheckResult {
	elapsed := time.Since(start)
	if elapsed < 0 {
		elapsed = 0
	}
	res.TotalElapsed = elapsed
	if res.Failure != nil {
		res.Passed = false
	} else {
		for _, m := range res.Modules {
			if !m.Passed || m.Failure != nil {
				res.Passed = false
				break
			}
		}
	}
	return res
}

// resolveCheckRamBudget resolves the per-file RAM claim. When memgated admits
// RAM and nothing else sets the claim, it uses memgated's max_claim.
func resolveCheckRamBudget(ctx context.Context, vin validatedInputs, reqMaxMiB abstract.MiB, mg *memgate.Client) (resolvedRamBudget, *abstract.Failure) {
	budget, f := resolveRamBudget(vin.cacheDir, vin.canonProj, vin.canonSharedDeps, reqMaxMiB, mg != nil)
	if f != nil || mg == nil || budget.claimMiB != 0 {
		return budget, f
	}
	st, err := mg.Status(ctx)
	if err != nil {
		if f := failureFromContext(ctx); f != nil {
			return budget, f
		}
		return budget, makeFailure(abstract.ErrOther, false, "query memgated budget: %v", err)
	}
	budget.claimMiB = abstract.MiB(memgate.DefaultCapMiB(st))
	budget.claimSource = "memgated max_claim"
	return budget, nil
}

// checkRun is one Check invocation once its session lease and cache store are
// held: it runs reverse-dependency waves, exports artifacts, and enforces the
// cache disk budget.
type checkRun struct {
	req       abstract.CheckRequest
	opts      checkOptions
	vin       validatedInputs
	baseEnv   []string
	clientEnv map[string]string
	budget    resolvedRamBudget
	qBudget   *queueBudget
	session   *tickets.Session
	exclLease *tickets.Lease
	store     *store.Store
	gate      *subprocessGate
	temps     runTempDirs

	// limitAnonBytes is the per-file RAM limit. The first wave refines it from
	// the project layout; lakefile evaluation and workers both use it.
	limitAnonBytes int64
	// evalErr is the first lakefile admission or RAM failure of the current plan.
	evalErr failureSlot
	// evalWrap is the scope wrapper of the current lakefile admission.
	evalWrap func(bin string, args, env []string) (string, []string, []string)

	stampCache  *persistentStampCache
	metrics     stampMetrics
	dispRoot    displayRoot
	hasDispRoot bool
}

// checkProgress accumulates module results and the first failure across waves.
type checkProgress struct {
	modules      []abstract.ModuleResult
	moduleIdx    map[string]int
	resolvedAll  map[string]workspace.ResolvedModuleArtifact
	exportDeps   map[string][]string
	firstFailure *abstract.Failure
	allOK        bool
	wroteCache   bool
}

func (p *checkProgress) fail(f *abstract.Failure) {
	p.firstFailure = f
	p.allOK = false
}

// merge adds a wave's module results. A later wave replaces an earlier result
// when it promoted the module, the module failed, or the module missed the
// cache where the earlier result hit it.
func (p *checkProgress) merge(mods []abstract.ModuleResult, laterWave bool, promoted map[string]bool) {
	for _, mr := range mods {
		key := string(mr.Module)
		idx, seen := p.moduleIdx[key]
		if !seen {
			p.moduleIdx[key] = len(p.modules)
			p.modules = append(p.modules, mr)
		} else if laterWave && (promoted[key] || !mr.Passed || mr.Failure != nil || (!mr.ModuleCacheHit && p.modules[idx].ModuleCacheHit)) {
			p.modules[idx] = mr
		}
	}
}

type pendingBaseline struct {
	plan     *workspace.CheckPlan
	okMods   map[string]bool
	resolved map[string]workspace.ResolvedModuleArtifact
}

// rippleState tracks the targets of each reverse-dependency wave.
type rippleState struct {
	targets   []string
	baselines *workspace.BaselineStore
	// promoted holds every module already checked as a target.
	promoted map[string]bool
	// wavePromoted holds the modules the previous wave promoted into this one.
	wavePromoted map[string]bool
	revDeps      *workspace.WorkspaceReverseDeps
	pending      []pendingBaseline
}

func (rip *rippleState) stageBaseline(plan *workspace.CheckPlan, okMods map[string]bool, resolved map[string]workspace.ResolvedModuleArtifact) {
	if plan == nil || plan.Layout == nil || len(okMods) == 0 || len(resolved) == 0 {
		return
	}
	rip.pending = append(rip.pending, pendingBaseline{
		plan:     plan,
		okMods:   okMods,
		resolved: resolved,
	})
}

func (rip *rippleState) commitBaselines() {
	for _, pb := range rip.pending {
		rip.baselines.Update(pb.plan.Layout, pb.plan, pb.okMods, pb.resolved)
	}
	rip.pending = nil
}

func (r *checkRun) execute(ctx context.Context) abstract.CheckResult {
	prog := checkProgress{
		moduleIdx:   make(map[string]int),
		resolvedAll: make(map[string]workspace.ResolvedModuleArtifact),
		allOK:       true,
	}
	if !r.req.BypassCache {
		r.stampCache = newPersistentStampCache(ctx, r.store)
	}
	defer func() {
		if r.opts.stampObserver != nil {
			snap := r.metrics
			r.stampCache.snapshotInto(&snap)
			r.opts.stampObserver(snap)
		}
	}()

	rip := rippleState{
		targets:   append([]string(nil), r.vin.targets...),
		baselines: workspace.NewBaselineStoreWithContext(ctx),
		promoted:  make(map[string]bool),
	}
	for wave := 0; ; wave++ {
		if !r.runWave(ctx, wave, &rip, &prog) {
			break
		}
	}
	if prog.allOK && prog.firstFailure == nil {
		rip.commitBaselines()
		if f := failureFromContext(ctx); f != nil {
			prog.fail(f)
		}
	}

	if r.vin.exportOleanDir != "" && prog.allOK && prog.firstFailure == nil {
		if expFail := exportResolvedArtifactsOrdered(ctx, r.vin.exportOleanDir, prog.resolvedAll, prog.exportDeps, r.req.CheckAll); expFail != nil {
			prog.fail(expFail)
		}
	}

	// Reclaim scratch and unpublished staging directories before enforcing cache
	// disk budget so temporary artifacts are removed immediately on return.
	r.temps.cleanup()

	evictedUnder24h := r.enforceDiskBudget(ctx, prog.wroteCache || prog.firstFailure == nil)

	if prog.modules == nil {
		prog.modules = []abstract.ModuleResult{}
	}
	return abstract.CheckResult{
		Passed:          prog.allOK && prog.firstFailure == nil,
		Modules:         prog.modules,
		QueueWait:       r.qBudget.totalWait(),
		EvictedUnder24h: evictedUnder24h,
		Failure:         prog.firstFailure,
	}
}

// runWave plans and runs one wave. Wave 0 checks the requested targets; each
// later wave checks the reverse dependencies whose inputs the previous wave
// changed. runWave reports whether another wave should run.
func (r *checkRun) runWave(ctx context.Context, wave int, rip *rippleState, prog *checkProgress) bool {
	if f := failureFromContext(ctx); f != nil {
		prog.fail(f)
		return false
	}
	plan, f := r.planWave(ctx, wave, rip.targets)
	if f != nil {
		prog.fail(f)
		return false
	}
	if wave == 0 {
		if f := r.adoptFirstPlan(ctx, plan, rip.promoted); f != nil {
			prog.fail(f)
			return false
		}
	}
	if len(plan.Levels) == 0 {
		r.flushStamps(ctx, prog)
		return false
	}
	if f := validatePlannedLocalFiles(r.vin.canonProj, plan); f != nil {
		prog.fail(f)
		return false
	}

	shouldRipple := !r.req.CheckAll && !r.req.SkipReverseDeps && !r.vin.isStdin
	var preBaseline map[string]workspace.ModuleBaseline
	if shouldRipple {
		preBaseline = rip.baselines.Load(plan.Layout)
	}
	r.flushStamps(ctx, prog)
	if !r.req.BypassCache {
		syncPlanFileStamps(ctx, r.store, plan, &r.metrics)
	}

	waveResolved, waveFail := r.executeWave(ctx, wave, plan, shouldRipple, preBaseline, rip, prog)
	if waveFail != nil {
		prog.fail(waveFail)
		return false
	}
	if !prog.allOK || !shouldRipple || len(waveResolved) == 0 {
		return false
	}

	revStore := r.store
	if r.req.BypassCache {
		revStore = nil
	}
	more, f := rip.advance(ctx, revStore, plan, preBaseline, waveResolved, &r.metrics)
	if f != nil {
		prog.fail(f)
		return false
	}
	return more
}

// planWave plans one wave's modules. A lakefile evaluation that could not be
// admitted or exceeded its RAM limit fails the plan.
func (r *checkRun) planWave(ctx context.Context, wave int, targets []string) (*workspace.CheckPlan, *abstract.Failure) {
	r.evalErr.clear()
	var digCache fsutil.FileDigestCache
	var olCache workspace.OleanImportsCache
	if r.stampCache != nil {
		digCache = r.stampCache
		olCache = r.stampCache
	}
	var stdinOv *workspace.StdinOverlay
	if r.vin.isStdin {
		stdinOv = &workspace.StdinOverlay{
			Target:  r.vin.stdinTarget,
			Content: r.req.StdinContent,
		}
	}
	plan, pErr := workspace.PlanCheck(ctx, r.vin.cacheDir, workspace.CheckPlanInput{
		WorktreeDir:       r.vin.canonProj,
		Targets:           targets,
		All:               r.req.CheckAll && wave == 0,
		Stdin:             stdinOv,
		DonorOverride:     r.vin.canonSharedDeps,
		NoCache:           r.req.BypassCache,
		RequireUnstubbed:  r.vin.exportOleanDir != "",
		ClientEnv:         r.clientEnv,
		EvalHooks:         r.lakefileEvalHooks(),
		DigestCache:       digCache,
		OleanImportsCache: olCache,
	})
	// Prefer the structured failure recorded by lakefile admission or RAM hooks.
	if ef := r.evalErr.get(); ef != nil {
		return nil, ef
	}
	if pErr != nil {
		return nil, classifyPlanError(ctx, pErr)
	}
	return plan, nil
}

// adoptFirstPlan checks the export directory and refines the per-file RAM
// limit against the first plan's layout, records the worktree, and marks the
// requested targets as promoted.
func (r *checkRun) adoptFirstPlan(ctx context.Context, plan *workspace.CheckPlan, promoted map[string]bool) *abstract.Failure {
	if eFail := validateExportOleanDirWithLayout(r.vin.exportOleanDir, r.vin.canonProj, plan.Layout); eFail != nil {
		return eFail
	}
	refinedLimit, rFail := refinePerFileLimit(r.req.MaxRamPerFileMiB, r.budget, plan.Layout)
	if rFail != nil {
		return rFail
	}
	r.limitAnonBytes = refinedLimit

	if plan.Layout != nil {
		wtDir := plan.Layout.WorktreeKeyDir
		if wtDir != "" && filepath.IsAbs(wtDir) {
			_ = r.store.RecordWorktree(ctx, workspace.WorktreeKey(wtDir), wtDir)
		}
	}
	for _, lvl := range plan.Levels {
		for _, pm := range lvl {
			if pm.IsTarget {
				promoted[pm.Module] = true
			}
		}
	}
	return nil
}

// verifiedRippleBaselineMods filters okMods during partial checks to modules whose
// reverse dependencies are covered by this wave (explicit targets or modules already
// present in preBaseline). Cold non-target dependencies are omitted so checking C
// cannot record A's baseline without ever checking A's other importers.
func verifiedRippleBaselineMods(
	plan *workspace.CheckPlan,
	preBaseline map[string]workspace.ModuleBaseline,
	okMods map[string]bool,
) map[string]bool {
	out := make(map[string]bool, len(okMods))
	for _, lvl := range plan.Levels {
		for _, pm := range lvl {
			if !okMods[pm.Module] {
				continue
			}
			if pm.IsTarget {
				out[pm.Module] = true
				continue
			}
			if _, hasPrev := preBaseline[pm.Module]; hasPrev {
				out[pm.Module] = true
			}
		}
	}
	return out
}

// executeWave runs the plan's modules and folds the results into prog and the
// ripple baselines. It returns the wave's resolved artifacts and any failure
// that aborts the run.
func (r *checkRun) executeWave(
	ctx context.Context,
	wave int,
	plan *workspace.CheckPlan,
	shouldRipple bool,
	preBaseline map[string]workspace.ModuleBaseline,
	rip *rippleState,
	prog *checkProgress,
) (map[string]workspace.ResolvedModuleArtifact, *abstract.Failure) {
	if !r.hasDispRoot || r.dispRoot.root != projectDisplayRoot(plan.Layout, r.vin.canonProj) {
		r.dispRoot = resolveDisplayRoot(plan.Layout, r.vin.canonProj)
		r.hasDispRoot = true
	}
	runner := waveExecContext{
		store:            r.store,
		gate:             r.gate,
		cacheDir:         r.vin.cacheDir,
		canonProj:        r.vin.canonProj,
		dispRoot:         r.dispRoot,
		hasDispRoot:      true,
		baseEnv:          r.baseEnv,
		clientEnv:        r.clientEnv,
		req:              r.req,
		fixedCapMiB:      abstract.MiB(r.limitAnonBytes / mibBytes),
		dynamicMult:      r.budget.dynamicMult,
		ensureScratchLib: r.temps.ensureScratchLib,
		addCleanupDir:    r.temps.addCleanupDir,
		opts:             r.opts,
	}
	waveMods, okMods, waveResolved, waveOK, waveWrote, waveFail := runner.executePlan(ctx, plan)
	if waveWrote {
		prog.wroteCache = true
	}
	if !r.vin.isStdin && !r.req.SkipReverseDeps && len(waveResolved) > 0 && len(okMods) > 0 {
		stageMods := okMods
		if shouldRipple {
			stageMods = verifiedRippleBaselineMods(plan, preBaseline, okMods)
		}
		rip.stageBaseline(plan, stageMods, waveResolved)
	}
	if r.vin.exportOleanDir != "" {
		if prog.exportDeps == nil {
			prog.exportDeps = make(map[string][]string, len(waveResolved))
		}
		for _, lvl := range plan.Levels {
			for _, pm := range lvl {
				if _, ok := waveResolved[pm.Module]; ok {
					prog.exportDeps[pm.Module] = append([]string(nil), pm.LocalDeps...)
				}
			}
		}
		for mod, art := range waveResolved {
			prog.resolvedAll[mod] = art
		}
	}
	if !waveOK {
		prog.allOK = false
	}
	prog.merge(waveMods, wave > 0, rip.wavePromoted)
	return waveResolved, waveFail
}

// advance computes the next wave's targets from the reverse dependencies of
// the modules this wave resolved. It reports whether another wave is needed.
func (rip *rippleState) advance(
	ctx context.Context,
	revStore *store.Store,
	plan *workspace.CheckPlan,
	preBaseline map[string]workspace.ModuleBaseline,
	waveResolved map[string]workspace.ResolvedModuleArtifact,
	metrics *stampMetrics,
) (bool, *abstract.Failure) {
	if f := failureFromContext(ctx); f != nil {
		return false, f
	}
	var scanErr error
	nextTargets, nextMods, nErr := workspace.NextRippleTargets(
		plan,
		preBaseline,
		waveResolved,
		&rip.revDeps,
		rip.promoted,
		func(layout *workspace.ProjectLayout) (*workspace.WorkspaceReverseDeps, error) {
			rd, err := buildWorkspaceReverseDepsCached(ctx, revStore, layout, metrics)
			if err != nil {
				scanErr = err
				return nil, err
			}
			return rd, nil
		},
	)
	if nErr != nil {
		if f := failureFromContext(ctx); f != nil {
			return false, f
		}
		if scanErr != nil {
			return false, makeFailure(abstract.ErrOther, false, "scan reverse dependencies: %v", scanErr)
		}
		return false, makeFailure(abstract.ErrOther, false, "compute reverse-dep ripple targets: %v", nErr)
	}
	if len(nextTargets) == 0 {
		return false, nil
	}
	rip.wavePromoted = make(map[string]bool, len(nextMods))
	for _, m := range nextMods {
		rip.promoted[m] = true
		rip.wavePromoted[m] = true
	}
	rip.targets = nextTargets
	return true, nil
}

func (r *checkRun) flushStamps(ctx context.Context, prog *checkProgress) {
	if r.stampCache != nil && ctx.Err() == nil {
		if wrote := r.stampCache.flush(ctx); wrote > 0 {
			prog.wroteCache = true
		}
	}
}

// enforceDiskBudget evicts cache entries over the disk budget when eligible and
// returns how many evicted entries were used within the last 24 hours. Module
// bundles are evicted only when the active session atomically upgrades to an
// exclusive lease so concurrent check readers never race with module deletion.
func (r *checkRun) enforceDiskBudget(ctx context.Context, eligible bool) int {
	if r.budget.limits.MaxCacheDiskMiB <= 0 || ctx.Err() != nil || !eligible {
		return 0
	}
	maxBytes := int64(r.budget.limits.MaxCacheDiskMiB) * mibBytes
	opts := store.BudgetOptions{
		SkipModules: r.session == nil,
	}
	if r.session != nil {
		opts.PrepareModuleEviction = func(evictCtx context.Context) bool {
			excl, f := r.session.TryUpgradeExclusive(evictCtx)
			if f != nil || excl == nil {
				return false
			}
			r.exclLease = excl
			return true
		}
	}
	rep, err := r.store.EnforceBudgetWithOptions(ctx, maxBytes, r.opts.nowFn(), opts)
	if err != nil {
		return 0
	}
	return rep.EvictedUnder24h
}

// lakefileEvalHooks admits each dynamic lakefile evaluation through the
// subprocess gate and watches its RAM against limitAnonBytes. evalViaLean runs
// AcquireSlot, WrapCommand, and release in order on one goroutine, so the
// current admission's scope wrapper passes through evalWrap.
func (r *checkRun) lakefileEvalHooks() *lakefile.EvalHooks {
	return &lakefile.EvalHooks{
		AcquireSlot: func(evalCtx context.Context) (func(), error) {
			claim := r.budget.claimMiB
			if r.limitAnonBytes > 0 {
				claim = abstract.MiB(r.limitAnonBytes / mibBytes)
			}
			adm, acqFail := r.gate.acquire(evalCtx, claim, "lean-fast lakefile")
			if acqFail != nil {
				r.evalErr.set(acqFail)
				return nil, errors.New(acqFail.Message)
			}
			r.evalWrap = adm.wrap
			return func() {
				r.evalWrap = nil
				adm.release()
			}, nil
		},
		WrapCommand: func(bin string, args, env []string) (string, []string, []string) {
			if r.evalWrap == nil {
				return bin, args, env
			}
			return r.evalWrap(bin, args, env)
		},
		TrackProcess: func(pid, pgid int, dispFile string) func() error {
			exited := make(chan struct{})
			mon := startMemWatchdog(pid, pgid, r.limitAnonBytes, r.opts.sampleInterval, r.opts.memSampleFn, killPGID, exited)
			return func() error {
				close(exited)
				peak, killed := mon.stop(false)
				if killed || (r.limitAnonBytes > 0 && peak > r.limitAnonBytes) {
					f := makeFailure(
						abstract.ErrFileRamExceeded,
						false,
						"lakefile evaluation for %s exceeded per-file RAM limit (%d MiB peak > %d MiB limit)",
						dispFile, bytesToMiB(peak), bytesToMiB(r.limitAnonBytes),
					)
					r.evalErr.set(f)
					return errors.New(f.Message)
				}
				return nil
			}
		},
	}
}

// failureSlot keeps the first failure recorded since the last clear. Lakefile
// hooks may record from other goroutines.
type failureSlot struct {
	mu sync.Mutex
	f  *abstract.Failure
}

func (s *failureSlot) clear() {
	s.mu.Lock()
	s.f = nil
	s.mu.Unlock()
}

func (s *failureSlot) set(f *abstract.Failure) {
	s.mu.Lock()
	if s.f == nil {
		s.f = f
	}
	s.mu.Unlock()
}

func (s *failureSlot) get() *abstract.Failure {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.f
}

// runTempDirs owns one Check invocation's temporary directories: a lazily
// created scratch overlay for modules that skip the CAS, and staging
// directories kept for downstream imports after a failed CAS publish.
type runTempDirs struct {
	cacheDir   string
	scratchDir string
	extra      []string
}

func (t *runTempDirs) ensureScratchLib() (string, error) {
	if t.scratchDir == "" {
		seq := runScratchSeq.Add(1)
		dir := filepath.Join(t.cacheDir, store.WorktreesDirName, fmt.Sprintf("run.%d.%d", os.Getpid(), seq))
		libDir := filepath.Join(dir, "lib", "lean")
		if mkErr := os.MkdirAll(libDir, 0o700); mkErr != nil {
			return "", mkErr
		}
		t.scratchDir = dir
	}
	return filepath.Join(t.scratchDir, "lib", "lean"), nil
}

func (t *runTempDirs) addCleanupDir(dir string) {
	if dir != "" {
		t.extra = append(t.extra, dir)
	}
}

func (t *runTempDirs) cleanup() {
	if t.scratchDir != "" {
		_ = os.RemoveAll(t.scratchDir)
		t.scratchDir = ""
	}
	for _, dir := range t.extra {
		_ = os.RemoveAll(dir)
	}
	t.extra = nil
}

type waveExecContext struct {
	store            *store.Store
	gate             *subprocessGate
	cacheDir         string
	canonProj        string
	dispRoot         displayRoot
	hasDispRoot      bool
	baseEnv          []string
	clientEnv        map[string]string
	req              abstract.CheckRequest
	fixedCapMiB      abstract.MiB
	dynamicMult      float64
	ensureScratchLib func() (string, error)
	addCleanupDir    func(string)
	opts             checkOptions
}

func (w *waveExecContext) executePlan(
	ctx context.Context,
	plan *workspace.CheckPlan,
) (
	mods []abstract.ModuleResult,
	okMods map[string]bool,
	resolved map[string]workspace.ResolvedModuleArtifact,
	allOK bool,
	wroteCache bool,
	firstFail *abstract.Failure,
) {
	dispRoot := w.dispRoot
	if !w.hasDispRoot || dispRoot.root != projectDisplayRoot(plan.Layout, w.canonProj) {
		dispRoot = resolveDisplayRoot(plan.Layout, w.canonProj)
		w.dispRoot = dispRoot
		w.hasDispRoot = true
	}

	totalMods := 0
	for _, lvl := range plan.Levels {
		totalMods += len(lvl)
	}

	depHeaders := make(map[string]workspace.ParsedHeader, totalMods)
	for _, lvl := range plan.Levels {
		for i := range lvl {
			pm := &lvl[i]
			depHeaders[pm.Module] = pm.Header
		}
	}

	// Propagate requireUnstubbed inductively in reverse topological order so
	// every transitive dependency of an axiom-inspecting module is marked in
	// O(V + E) rather than scanning TransitiveDeps per module.
	var requireUnstubbed map[string]bool
	for li := len(plan.Levels) - 1; li >= 0; li-- {
		lvl := plan.Levels[li]
		for i := range lvl {
			pm := &lvl[i]
			if requireUnstubbed[pm.Module] || moduleInspectsAxioms(pm) {
				deps := pm.LocalDeps
				if len(deps) == 0 && len(pm.TransitiveDeps) > 0 {
					deps = pm.TransitiveDeps
				}
				for _, d := range deps {
					if requireUnstubbed == nil {
						requireUnstubbed = make(map[string]bool, totalMods)
					}
					requireUnstubbed[d] = true
				}
			}
		}
	}

	tracker := newDonorTracker(plan, totalMods)
	preTracker := newPreResolvedTracker(plan, totalMods)
	var hitCASKeys []string
	if w.store != nil && totalMods > 0 {
		hitCASKeys = make([]string, 0, totalMods)
	}
	mods = make([]abstract.ModuleResult, 0, totalMods)
	resolved = make(map[string]workspace.ResolvedModuleArtifact, totalMods)
	okMods = make(map[string]bool, totalMods)
	allOK = true

	for _, lvl := range plan.Levels {
		if firstFail != nil {
			break
		}
		for i := range lvl {
			pm := &lvl[i]
			if f := failureFromContext(ctx); f != nil {
				firstFail = f
				allOK = false
				break
			}
			dispFile := dispRoot.filePath(pm.AbsFile)

			depsOK := true
			if len(pm.TransitiveDeps) > 0 {
				deps := pm.LocalDeps
				if len(deps) == 0 {
					deps = pm.TransitiveDeps
				}
				for _, d := range deps {
					if _, ok := resolved[d]; !ok {
						depsOK = false
						break
					}
				}
			}
			if !depsOK {
				allOK = false
				mods = append(mods, abstract.ModuleResult{
					Module:  abstract.ModuleName(pm.Module),
					File:    abstract.FilePath(dispFile),
					Passed:  false,
					Skipped: true,
					Diagnostics: []abstract.Diagnostic{{
						File:     abstract.FilePath(dispFile),
						Line:     1,
						Col:      0,
						Severity: abstract.SeverityError,
						Message:  "skipped because an upstream dependency failed",
					}},
				})
				continue
			}

			needUnstubbed := w.req.ExportOleanDir != "" || requireUnstubbed[pm.Module]
			out := w.executeModule(ctx, plan, pm, depHeaders, resolved, tracker, preTracker, dispRoot, dispFile, needUnstubbed)
			if out.wroteCache {
				wroteCache = true
			}
			if out.matchedCASKey != "" && w.store != nil {
				hitCASKeys = append(hitCASKeys, out.matchedCASKey)
			}
			if out.hasArt {
				resolved[pm.Module] = out.art
				tracker.record(pm, out.art)
				preTracker.record(pm, out.art)
			}
			if out.result.Passed && out.result.Failure == nil {
				okMods[pm.Module] = true
			} else {
				allOK = false
			}
			mods = append(mods, out.result)
			if out.infraFail != nil {
				firstFail = out.infraFail
				allOK = false
				break
			}
		}
	}
	if w.flushTouchedCASKeys(ctx, hitCASKeys) {
		wroteCache = true
	}
	return mods, okMods, resolved, allOK, wroteCache, firstFail
}

func (w *waveExecContext) flushTouchedCASKeys(ctx context.Context, keys []string) bool {
	if w.store == nil || len(keys) == 0 || ctx.Err() != nil {
		return false
	}
	missing, err := w.store.TouchModules(ctx, keys)
	if err != nil {
		return false
	}
	registeredAny := false
	for _, key := range missing {
		if ctx.Err() != nil {
			break
		}
		if w.registerCASBundle(ctx, key) {
			registeredAny = true
		}
	}
	return registeredAny
}

// moduleOutcome is the result of checking one planned module.
type moduleOutcome struct {
	result        abstract.ModuleResult
	art           workspace.ResolvedModuleArtifact
	hasArt        bool
	wroteCache    bool
	matchedCASKey string
	// infraFail stops the run's remaining modules.
	infraFail *abstract.Failure
}

// moduleJob checks one planned module. It reuses a valid donor or CAS
// artifact, else runs a one-shot worker (retrying once at the fixed RAM cap
// after a RAM kill at a shrunk claim) and publishes the result to the CAS.
type moduleJob struct {
	w             *waveExecContext
	plan          *workspace.CheckPlan
	layout        *workspace.ProjectLayout
	pm            *workspace.PlannedModule
	depHeaders    map[string]workspace.ParsedHeader
	resolved      map[string]workspace.ResolvedModuleArtifact
	dispRoot      displayRoot
	needUnstubbed bool
	start         time.Time
	dispFile      string
	canPersistCAS bool
	setupSpec     workspace.ModuleSetupSpec
	casKey        string
	ramKey        string

	// emitBase is where the worker writes artifacts. For a CAS entry it lies
	// under stageLib inside stageRoot, which the job removes on return unless
	// publishing consumed it or handed it to run cleanup.
	emitBase         string
	stageRoot        string
	stageLib         string
	targetOverlayLib workspace.OverlayLibDir

	wroteCache bool
}

func (w *waveExecContext) executeModule(
	ctx context.Context,
	plan *workspace.CheckPlan,
	pm *workspace.PlannedModule,
	depHeaders map[string]workspace.ParsedHeader,
	resolved map[string]workspace.ResolvedModuleArtifact,
	tracker *donorTracker,
	preTracker *preResolvedTracker,
	dispRoot displayRoot,
	dispFile string,
	needUnstubbed bool,
) moduleOutcome {
	layout := plan.Layout
	m := moduleJob{
		w:             w,
		plan:          plan,
		layout:        layout,
		pm:            pm,
		depHeaders:    depHeaders,
		resolved:      resolved,
		dispRoot:      dispRoot,
		needUnstubbed: needUnstubbed,
		start:         time.Now(),
		dispFile:      dispFile,
		canPersistCAS: !plan.NoCache && !pm.IsVolatile && !pm.NeedsFailClosedNoCache && !pm.NeedsExclusiveWorker,
	}

	if mustElab, donorArt := donorMustElaborateWithTracker(plan, pm, resolved, tracker, w.req.FailOnWarning, w.req.DenySorry, needUnstubbed); !mustElab && donorArt != nil {
		return m.cacheHit(*donorArt, "")
	}

	if m.canPersistCAS {
		if art, matchedKey, ok := m.tryTrustedPreResolvedCAS(preTracker); ok {
			return m.cacheHit(art, matchedKey)
		}
	}

	m.setupSpec = layout.SetupSpecForFile(pm.AbsFile)
	if m.canPersistCAS {
		m.casKey = workspace.ComputeModuleCASKeyForModule(layout.Toolchain.Digest, m.setupSpec.PackageName, *pm, resolved)
		if art, matchedKey, ok := m.findCASMatch(true); ok {
			return m.cacheHit(art, matchedKey)
		}
		if m.needUnstubbed && !pm.RequireUnstubbed {
			m.casKey = workspace.ComputeModuleCASKeyForModule(layout.Toolchain.Digest, m.setupSpec.PackageName, m.casPlannedModule(), resolved)
		}
	}
	// Only a worker run reads RAM history, so cache hits skip the symlink
	// and Git metadata walks behind the key.
	m.ramKey = moduleRamHistoryKey(layout, w.canonProj, *pm)

	defer func() {
		if m.stageRoot != "" {
			_ = os.RemoveAll(m.stageRoot)
		}
	}()
	spec, f := m.workerSpec()
	if f != nil {
		return m.failed(f, 0, time.Since(m.start), false)
	}
	att, f := m.runWorker(ctx, spec)
	if f != nil {
		return m.failed(f, bytesToMiB(att.outcome.PeakAnonBytes), time.Since(m.start), false)
	}
	return m.finishWorker(ctx, att)
}

func (m *moduleJob) cacheHit(art workspace.ResolvedModuleArtifact, matchedCASKey string) moduleOutcome {
	diags := rehydrateDiagnosticsWithRoot(m.layout, m.dispRoot, m.pm.AbsFile, art.Diagnostics)
	passed := !hasFailureGate(false, diags, art.WarningCount, art.SorryCount, art.SorryDecls, m.w.req.FailOnWarning, m.w.req.DenySorry)
	return moduleOutcome{
		result: abstract.ModuleResult{
			Module:         abstract.ModuleName(m.pm.Module),
			File:           abstract.FilePath(m.dispFile),
			Passed:         passed,
			ModuleCacheHit: true,
			Elapsed:        time.Since(m.start),
			Diagnostics:    diags,
		},
		art:           art,
		hasArt:        true,
		matchedCASKey: matchedCASKey,
	}
}

// failed reports a module whose check could not complete; f stops the run.
func (m *moduleJob) failed(f *abstract.Failure, peakMiB abstract.MiB, elapsed time.Duration, withDiag bool) moduleOutcome {
	mr := abstract.ModuleResult{
		Module:     abstract.ModuleName(m.pm.Module),
		File:       abstract.FilePath(m.dispFile),
		PeakRamMiB: peakMiB,
		Elapsed:    elapsed,
		Failure:    f,
	}
	if withDiag {
		mr.Diagnostics = []abstract.Diagnostic{{
			File:     abstract.FilePath(m.dispFile),
			Line:     1,
			Severity: abstract.SeverityError,
			Message:  f.Message,
		}}
	}
	return moduleOutcome{result: mr, wroteCache: m.wroteCache, infraFail: f}
}

func (m *moduleJob) casPlannedModule() workspace.PlannedModule {
	pm := *m.pm
	if m.needUnstubbed {
		pm.RequireUnstubbed = true
	}
	return pm
}

func (m *moduleJob) tryTrustedPreResolvedCAS(preTracker *preResolvedTracker) (workspace.ResolvedModuleArtifact, string, bool) {
	pm := m.pm
	if m.layout == nil || m.w.cacheDir == "" {
		return workspace.ResolvedModuleArtifact{}, "", false
	}
	if !pm.PreResolvedCASKeyTrusted(m.w.cacheDir, m.layout.PackageName, m.layout.Toolchain.Digest) {
		return workspace.ResolvedModuleArtifact{}, "", false
	}
	if !preTracker.depsUnchanged(pm, m.resolved) {
		return workspace.ResolvedModuleArtifact{}, "", false
	}
	art := *pm.PreResolved
	if m.needUnstubbed && (!art.Unstubbed || art.HasStubbedTheorems) {
		return workspace.ResolvedModuleArtifact{}, "", false
	}
	if !preResolvedPartsExist(pm, &art) {
		return workspace.ResolvedModuleArtifact{}, "", false
	}
	return art, pm.PreResolvedCASKey, true
}

func (m *moduleJob) findCASMatch(allowPreResolved bool) (art workspace.ResolvedModuleArtifact, matchedKey string, ok bool) {
	checkPM := m.casPlannedModule()
	if allowPreResolved {
		art, matchedKey, ok = m.preResolvedCASArtifact()
	}
	if !ok {
		if m.needUnstubbed && !m.pm.RequireUnstubbed {
			if a, hit := workspace.MatchCASArtifactWithKey(m.w.cacheDir, m.casKey, checkPM, m.resolved); hit {
				art, matchedKey, ok = a, m.casKey, true
			} else {
				art, matchedKey, ok = workspace.MatchCASArtifact(
					m.w.cacheDir, m.layout.Toolchain.Digest, m.setupSpec.PackageName, checkPM, m.resolved, "",
				)
			}
		} else {
			art, matchedKey, ok = workspace.MatchCASArtifact(
				m.w.cacheDir, m.layout.Toolchain.Digest, m.setupSpec.PackageName, *m.pm, m.resolved, m.casKey,
			)
		}
	}
	if !ok || (m.needUnstubbed && (!art.Unstubbed || art.HasStubbedTheorems)) {
		return workspace.ResolvedModuleArtifact{}, "", false
	}
	return art, matchedKey, true
}

func (m *moduleJob) matchCAS(ctx context.Context, allowPreResolved bool) (art workspace.ResolvedModuleArtifact, registered, ok bool) {
	art, matchedKey, ok := m.findCASMatch(allowPreResolved)
	if !ok {
		return workspace.ResolvedModuleArtifact{}, false, false
	}
	if m.w.store != nil {
		if touched, tErr := m.w.store.TouchModule(ctx, matchedKey); tErr == nil && !touched {
			registered = m.w.registerCASBundle(ctx, matchedKey)
		}
	}
	return art, registered, true
}

func (m *moduleJob) preResolvedCASArtifact() (workspace.ResolvedModuleArtifact, string, bool) {
	pm := m.pm
	if pm.InitialPlan != workspace.PlanSkipOverlay || pm.PreResolved == nil || pm.PreResolvedCASKey == "" {
		return workspace.ResolvedModuleArtifact{}, "", false
	}
	if m.layout == nil || m.w.cacheDir == "" || len(pm.PreResolvedCASKey) < 2 {
		return workspace.ResolvedModuleArtifact{}, "", false
	}
	if m.layout.CacheRoot == "" || (m.layout.CacheRoot != m.w.cacheDir && filepath.Clean(m.layout.CacheRoot) != filepath.Clean(m.w.cacheDir)) {
		return workspace.ResolvedModuleArtifact{}, "", false
	}
	if pm.PreResolvedCASKey != m.casKey && !workspace.IsCompatibleStrongerModuleCASKey(
		m.layout.Toolchain.Digest, m.setupSpec.PackageName, *pm, m.resolved, pm.PreResolvedCASKey,
	) {
		return workspace.ResolvedModuleArtifact{}, "", false
	}
	art := *pm.PreResolved
	if exp, priv, ax, ok := pm.PlannedPreResolvedHashes(); ok {
		if art.OleanExportHash != exp || art.PrivateExportHash != priv || art.AxiomDigest != ax {
			return workspace.ResolvedModuleArtifact{}, "", false
		}
	}
	if m.needUnstubbed && (!art.Unstubbed || art.HasStubbedTheorems) {
		return workspace.ResolvedModuleArtifact{}, "", false
	}
	if !preResolvedPartsExist(pm, &art) {
		return workspace.ResolvedModuleArtifact{}, "", false
	}
	return art, pm.PreResolvedCASKey, true
}

func preResolvedPartsExist(pm *workspace.PlannedModule, art *workspace.ResolvedModuleArtifact) bool {
	if len(art.OleanParts) == 0 {
		return false
	}
	if pm.Header.IsModule && len(art.OleanParts) < 3 {
		return false
	}
	if pm.Header.IsModule && pm.NeedsRuntimeIR && len(art.IRParts) < 2 {
		return false
	}
	for _, p := range art.OleanParts {
		if !regularFileExists(p) {
			return false
		}
	}
	for _, p := range art.IRParts {
		if !regularFileExists(p) {
			return false
		}
	}
	return true
}

func regularFileExists(p string) bool {
	if p == "" {
		return false
	}
	st, err := os.Stat(p)
	return err == nil && !st.IsDir()
}

// workerSpec prepares the artifact emit location and the worker inputs.
func (m *moduleJob) workerSpec() (workerRunSpec, *abstract.Failure) {
	pm, layout := m.pm, m.layout
	localArts, err := workspace.BuildLocalArtsForModule(pm.Header, m.depHeaders, m.resolved)
	if err != nil {
		return workerRunSpec{}, makeFailure(abstract.ErrOther, false, "build local artifacts for %s: %v", pm.Module, err)
	}

	allUpHashes := exportHashMap(pm.TransitiveDeps, m.resolved, pm)
	localAutoDigest := workspace.ComputeLocalAutoDigest(pm.TransitiveDeps, m.resolved)
	exportedUpDeps := exportedUpstreamDepNames(pm.Header, m.depHeaders)
	exportedAutoDigest := workspace.ComputeLocalAutoDigest(exportedUpDeps, m.resolved)
	exportedUpHashes := exportHashMap(exportedUpDeps, m.resolved, pm)

	if f := m.prepareEmitDir(); f != nil {
		return workerRunSpec{}, f
	}

	extDigest := pm.ExternalEnvDigest
	if extDigest == (workspace.Hash256{}) {
		extDigest = layout.ExternalEnvDigest
	}
	projRoot := layout.ProjectRoot
	if projRoot == "" {
		projRoot = m.w.canonProj
	}

	return workerRunSpec{
		CacheDir:                m.w.cacheDir,
		Store:                   m.w.store,
		WorkerBinOverride:       m.w.opts.workerBin,
		BaseEnv:                 m.w.baseEnv,
		ClientEnv:               m.w.clientEnv,
		Toolchain:               layout.Toolchain,
		SearchDirs:              layout.PackageSearchDirs,
		ProjectRoot:             projRoot,
		ExternalEnvDigest:       extDigest,
		Header:                  pm.Header,
		HeaderRootStatus:        pm.HeaderRootStatus,
		LocalArts:               localArts,
		AxiomArts:               buildAxiomArts(pm, m.resolved),
		SemanticOpts:            pm.SemanticOpts,
		Dynlibs:                 m.setupSpec.Dynlibs,
		Plugins:                 m.setupSpec.Plugins,
		Module:                  pm.Module,
		PackageName:             m.setupSpec.PackageName,
		FileName:                pm.AbsFile,
		Content:                 pm.Source,
		LocalModules:            pm.TransitiveDeps,
		LocalModAutoDigest:      localAutoDigest,
		ExportedModAutoDigest:   exportedAutoDigest,
		TrackedInputsDigest:     pm.TrackedInputsDigest,
		UpstreamExportHashes:    exportedUpHashes,
		AllUpstreamExportHashes: allUpHashes,
		NoCache:                 !m.canPersistCAS || m.needUnstubbed,
		WriteIR:                 pm.NeedsRuntimeIR || pm.NeedsBackendCompile,
		EmitOleanBase:           m.emitBase,
		Timeout:                 m.w.req.ModuleTimeout,
		BuildTimeout:            m.w.opts.workerBuildTimeout,
		TimeoutCtxFn:            m.w.opts.moduleTimeoutCtx,
		SampleInterval:          m.w.opts.sampleInterval,
		MemSampleFn:             m.w.opts.memSampleFn,
	}, nil
}

// prepareEmitDir picks where the worker emits artifacts: a fresh staging dir
// for a CAS entry, else the run's scratch overlay. Volatile modules emit none.
func (m *moduleJob) prepareEmitDir() *abstract.Failure {
	if m.pm.IsVolatile {
		return nil
	}
	if m.canPersistCAS {
		m.targetOverlayLib = workspace.ModuleCASOverlayLib(m.w.cacheDir, m.casKey)
		// Stage inside <cacheDir>/modules/tmp.<pid>.<seq> so a same-FS rename
		// publishes atomically without touching live <prefix>/<casKey> entries,
		// and any crashed orphan is swept by store.SweepDeadWorktrees after grace.
		seq := runScratchSeq.Add(1)
		m.stageRoot = filepath.Join(m.w.cacheDir, store.ModulesDirName, fmt.Sprintf("tmp.%d.%d", os.Getpid(), seq))
		m.stageLib = filepath.Join(m.stageRoot, "lib", "lean")
		m.emitBase = workspace.ModuleArtifactBase(m.stageLib, m.pm.Module)
	} else {
		scratchLib, sErr := m.w.ensureScratchLib()
		if sErr != nil {
			return makeFailure(abstract.ErrOther, false, "prepare scratch overlay for %s: %v", m.pm.Module, sErr)
		}
		m.emitBase = workspace.ModuleArtifactBase(scratchLib, m.pm.Module)
	}
	if mkErr := os.MkdirAll(filepath.Dir(m.emitBase), 0o700); mkErr != nil {
		return makeFailure(abstract.ErrOther, false, "create artifact dir for %s: %v", m.pm.Module, mkErr)
	}
	return nil
}

// workerAttempt is a module's final worker run, after at most one RAM retry.
type workerAttempt struct {
	outcome workerRunOutcome
	// capMiB is the RAM cap of the final run.
	capMiB abstract.MiB
	// softKilled is true when a first run at a shrunk claim was killed for RAM.
	softKilled bool
	softCapMiB abstract.MiB
}

// runWorker runs the worker at the module's RAM claim. Historical peaks may
// shrink the claim below fixedCapMiB; a RAM kill at a shrunk claim retries
// once at fixedCapMiB. On a failure the attempt still carries the first run's
// peak.
func (m *moduleJob) runWorker(ctx context.Context, spec workerRunSpec) (workerAttempt, *abstract.Failure) {
	claimMiB, isShrunk := m.initialClaim(ctx)
	att := workerAttempt{capMiB: claimMiB}
	first, acqFail := m.runAttempt(ctx, spec, claimMiB, false)
	if acqFail != nil {
		return att, acqFail
	}
	att.outcome = first
	if first.StoredProofs > 0 {
		m.wroteCache = true
	}
	if !first.KilledByRAM || !isShrunk || m.w.fixedCapMiB <= claimMiB {
		return att, nil
	}

	att.softKilled = true
	att.softCapMiB = claimMiB
	m.recordRamEstimate(ctx, max(bytesToMiB(first.PeakAnonBytes), claimMiB), false)
	if f := m.resetEmitDir(); f != nil {
		return att, f
	}
	att.capMiB = m.w.fixedCapMiB
	retry, retryAcqFail := m.runAttempt(ctx, spec, m.w.fixedCapMiB, true)
	if retryAcqFail != nil {
		return att, retryAcqFail
	}
	if retry.StoredProofs > 0 {
		m.wroteCache = true
	}
	if first.PeakAnonBytes > retry.PeakAnonBytes {
		retry.PeakAnonBytes = first.PeakAnonBytes
	}
	retry.Elapsed += first.Elapsed
	att.outcome = retry
	return att, nil
}

// initialClaim sizes the first run's RAM claim from historical peak estimates
// when supported, clamped strictly to [256 MiB, fixedCapMiB].
func (m *moduleJob) initialClaim(ctx context.Context) (claimMiB abstract.MiB, isShrunk bool) {
	if m.w.req.BypassCache || m.ramKey == "" {
		return m.w.fixedCapMiB, false
	}
	estMiB, ok := loadModuleRamEstimate(ctx, m.w.store, m.ramKey)
	if !ok {
		return m.w.fixedCapMiB, false
	}
	return computeDynamicClaimMiB(m.w.fixedCapMiB, estMiB, m.w.dynamicMult, dynamicRamSizingSupported(m.w.opts))
}

// runAttempt runs the worker once under a subprocess admission of capMiB.
func (m *moduleJob) runAttempt(ctx context.Context, spec workerRunSpec, capMiB abstract.MiB, isRetry bool) (workerRunOutcome, *abstract.Failure) {
	adm, acqFail := m.w.gate.acquire(ctx, capMiB, "lean-fast check "+m.pm.Module)
	if acqFail != nil {
		return workerRunOutcome{}, acqFail
	}
	// runOneShotWorker reaps the worker and its process group before it
	// returns, so the claim is released only after the subprocess is gone.
	defer adm.release()
	if m.w.opts.claimObserver != nil {
		m.w.opts.claimObserver(m.pm.Module, capMiB, isRetry)
	}
	spec.WrapCommand = adm.wrap
	if capMiB > 0 {
		spec.LimitAnonBytes = int64(capMiB) * mibBytes
	}
	return runOneShotWorker(ctx, spec), nil
}

// resetEmitDir wipes any partial artifacts and orphaned .tmp.mod.* staging
// dirs left by a SIGKILLed worker before retrying at the fixed cap.
func (m *moduleJob) resetEmitDir() *abstract.Failure {
	if m.stageRoot == "" {
		if m.emitBase != "" {
			cleanPartialEmittedArtifacts(m.emitBase)
		}
		return nil
	}
	if rmErr := os.RemoveAll(m.stageRoot); rmErr != nil {
		return makeFailure(abstract.ErrOther, false, "reset staging dir for %s retry: %v", m.pm.Module, rmErr)
	}
	if mkErr := os.MkdirAll(filepath.Dir(m.emitBase), 0o700); mkErr != nil {
		return makeFailure(abstract.ErrOther, false, "recreate staging dir for %s retry: %v", m.pm.Module, mkErr)
	}
	return nil
}

// recordRamEstimate records a peak in the module's RAM history; allowDecay
// lets a successful run lower the estimate.
func (m *moduleJob) recordRamEstimate(ctx context.Context, peakMiB abstract.MiB, allowDecay bool) {
	if m.w.req.BypassCache || m.ramKey == "" || peakMiB <= 0 {
		return
	}
	if recordModuleRamEstimate(ctx, m.w.store, m.ramKey, peakMiB, allowDecay) {
		m.wroteCache = true
	}
}

// finishWorker records the run's RAM peak and turns the final worker run into
// the module result.
func (m *moduleJob) finishWorker(ctx context.Context, att workerAttempt) moduleOutcome {
	outcome := att.outcome
	peakMiB := bytesToMiB(outcome.PeakAnonBytes)
	if !outcome.Canceled {
		switch {
		case !outcome.KilledByRAM && !outcome.TimedOut && outcome.Err == nil && !outcome.InitRejected:
			m.recordRamEstimate(ctx, max(peakMiB, att.softCapMiB), true)
		case outcome.KilledByRAM:
			m.recordRamEstimate(ctx, max(peakMiB, att.capMiB), false)
		case att.softKilled:
			m.recordRamEstimate(ctx, max(peakMiB, att.softCapMiB), false)
		}
	}
	elapsed := outcome.Elapsed
	if elapsed <= 0 {
		elapsed = time.Since(m.start)
	}

	pmName := m.pm.Module
	switch {
	case outcome.KilledByRAM:
		return m.failed(makeFailure(
			abstract.ErrFileRamExceeded, false,
			"module %s exceeded per-file RAM limit (%d MiB peak > %d MiB limit)",
			pmName, peakMiB, att.capMiB,
		), peakMiB, elapsed, true)
	case outcome.Canceled:
		return m.failed(makeFailure(abstract.ErrCanceled, false, "module %s canceled", pmName), peakMiB, elapsed, false)
	case outcome.TimedOut:
		msg := fmt.Sprintf("module %s timed out", pmName)
		if outcome.BuildTimedOut {
			msg = fmt.Sprintf("worker binary build for %s timed out after %s", pmName, outcome.BuildTimeout)
		} else if m.w.req.ModuleTimeout > 0 && ctx.Err() == nil {
			msg = fmt.Sprintf("module %s timed out after %s", pmName, m.w.req.ModuleTimeout)
		}
		return m.failed(makeFailure(abstract.ErrTimedOut, true, "%s", msg), peakMiB, elapsed, true)
	case outcome.Err != nil:
		return m.failed(makeFailure(abstract.ErrOther, false, "worker execution for %s failed: %v", pmName, outcome.Err), peakMiB, elapsed, false)
	case outcome.InitRejected:
		normDiags, _ := normalizeWorkerDiagsWithRoot(m.dispRoot, m.pm.AbsFile, outcome.InitDiags)
		return moduleOutcome{
			result: abstract.ModuleResult{
				Module:      abstract.ModuleName(pmName),
				File:        abstract.FilePath(m.dispFile),
				PeakRamMiB:  peakMiB,
				Elapsed:     elapsed,
				Diagnostics: normDiags,
			},
			wroteCache: m.wroteCache,
		}
	}
	return m.finishChecked(ctx, outcome.Resp, peakMiB, elapsed)
}

// finishChecked turns the worker's check response into the module result and
// publishes staged artifacts to the module CAS.
func (m *moduleJob) finishChecked(ctx context.Context, resp workerCheckResp, peakMiB abstract.MiB, elapsed time.Duration) moduleOutcome {
	normDiags, warnCount := normalizeWorkerDiagsWithRoot(m.dispRoot, m.pm.AbsFile, resp.Diags)

	var savedArt workspace.ResolvedModuleArtifact
	hasSavedArt := false
	if resp.OK && !resp.Cancelled && len(resp.OleanParts) > 0 {
		checked := checkedModule{
			pm:         *m.pm,
			resp:       resp,
			diags:      normDiags,
			warnCount:  warnCount,
			hasStubbed: resp.TheoremHits > 0 || hasStubbedDep(m.pm.TransitiveDeps, m.resolved),
			layout:     m.layout,
			canonProj:  m.w.canonProj,
		}
		savedArt = checked.resolvedArtifact()
		hasSavedArt = true
		if m.canPersistCAS && m.stageRoot != "" {
			savedArt = m.publishCAS(ctx, checked, savedArt)
		}
	}

	failedWorker := !resp.OK || resp.Cancelled || (!m.pm.IsVolatile && m.emitBase != "" && !hasSavedArt)
	passed := !hasFailureGate(failedWorker, normDiags, warnCount, resp.SorryCount, resp.SorryDecls, m.w.req.FailOnWarning, m.w.req.DenySorry)

	return moduleOutcome{
		result: abstract.ModuleResult{
			Module:         abstract.ModuleName(m.pm.Module),
			File:           abstract.FilePath(m.dispFile),
			Passed:         passed,
			ModuleCacheHit: false,
			TheoremsTotal:  resp.TheoremsTotal,
			TheoremsReused: resp.TheoremHits,
			PeakRamMiB:     peakMiB,
			Elapsed:        elapsed,
			Diagnostics:    normDiags,
		},
		art:        savedArt,
		hasArt:     hasSavedArt,
		wroteCache: m.wroteCache,
	}
}

// publishCAS publishes the staged artifacts and returns the artifact that
// downstream modules import.
func (m *moduleJob) publishCAS(ctx context.Context, checked checkedModule, stagedArt workspace.ResolvedModuleArtifact) workspace.ResolvedModuleArtifact {
	publishedArt, published, registered, consumedStage := m.publishStagedCAS(ctx, checked, stagedArt)
	if !published {
		// Keep the staged artifacts until Check returns so downstream
		// modules in this run can import them even if publishing failed.
		if m.w.addCleanupDir != nil {
			m.w.addCleanupDir(m.stageRoot)
			m.stageRoot = ""
		}
		return stagedArt
	}
	if registered {
		m.wroteCache = true
	}
	if consumedStage {
		m.stageRoot = ""
	}
	return publishedArt
}

// publishStagedCAS moves the staged module into its CAS bundle by rename, or,
// when the bundle already exists, reuses a valid concurrent winner or replaces
// a corrupt or incomplete bundle atomically.
func (m *moduleJob) publishStagedCAS(
	ctx context.Context,
	checked checkedModule,
	stagedArt workspace.ResolvedModuleArtifact,
) (art workspace.ResolvedModuleArtifact, published, registered, consumedStage bool) {
	targetLib := string(m.targetOverlayLib)
	meta := checked.fastModuleMeta(m.resolved)
	meta.OleanParts = relocateOverlayPaths(m.stageLib, targetLib, meta.OleanParts)
	meta.IRParts = relocateOverlayPaths(m.stageLib, targetLib, meta.IRParts)
	if err := workspace.SaveFastModuleMeta(workspace.OverlayLibDir(m.stageLib), meta); err != nil {
		return stagedArt, false, false, false
	}
	bundleDir := filepath.Join(m.w.cacheDir, store.ModulesDirName, m.casKey[:2], m.casKey)
	if err := os.MkdirAll(filepath.Dir(bundleDir), 0o700); err != nil {
		return stagedArt, false, false, false
	}
	unlock, err := fsutil.AcquireDirLock(ctx, filepath.Dir(bundleDir))
	if err != nil {
		return stagedArt, false, false, false
	}
	defer unlock()

	if err := os.Rename(m.stageRoot, bundleDir); err == nil {
		reloc := relocateResolvedArtifact(m.stageLib, targetLib, stagedArt)
		return reloc, true, m.w.registerCASBundle(ctx, m.casKey), true
	}
	if existing, reg, ok := m.matchCAS(ctx, false); ok {
		return existing, true, reg, false
	}
	if _, live := workspace.MatchCASArtifactWithKey(m.w.cacheDir, m.casKey, *m.pm, m.resolved); live {
		return stagedArt, false, false, false
	}
	trashDir := filepath.Join(m.w.cacheDir, store.ModulesDirName, fmt.Sprintf("tmp.stale.%d.%d", os.Getpid(), runScratchSeq.Add(1)))
	if err := os.Rename(bundleDir, trashDir); err == nil {
		defer func() { _ = os.RemoveAll(trashDir) }()
	} else if !errors.Is(err, os.ErrNotExist) {
		return stagedArt, false, false, false
	}
	if err := os.Rename(m.stageRoot, bundleDir); err == nil {
		reloc := relocateResolvedArtifact(m.stageLib, targetLib, stagedArt)
		return reloc, true, m.w.registerCASBundle(ctx, m.casKey), true
	}
	return stagedArt, false, false, false
}

func (w *waveExecContext) registerCASBundle(ctx context.Context, casKey string) bool {
	if w.store == nil {
		return false
	}
	relDir := moduleCASRelDir(casKey)
	bundleDir, err := w.store.ModuleDir(relDir)
	if err != nil {
		return false
	}
	allocBytes, err := store.ComputeAllocBytes(bundleDir)
	if err != nil {
		return false
	}
	return w.store.RegisterModule(ctx, casKey, relDir, allocBytes) == nil
}

func exportHashMap(names []string, resolved map[string]workspace.ResolvedModuleArtifact, pm *workspace.PlannedModule) map[string]string {
	out := make(map[string]string, len(names))
	for _, td := range names {
		if r, ok := resolved[td]; ok {
			if uh := workspace.EffectiveUpstreamExportHash(pm, td, r); uh != "" {
				out[td] = uh
			}
		}
	}
	return out
}

func failureFromContext(ctx context.Context) *abstract.Failure {
	err := ctx.Err()
	if err == nil {
		return nil
	}
	if errors.Is(err, context.DeadlineExceeded) {
		return makeFailure(abstract.ErrTimedOut, true, "check timed out: context deadline exceeded")
	}
	return makeFailure(abstract.ErrCanceled, false, "check canceled")
}

func classifyStoreError(err error) *abstract.Failure {
	if errors.Is(err, store.ErrInvalidPath) || errors.Is(err, store.ErrPathEscape) || errors.Is(err, store.ErrInvalidKey) {
		return makeFailure(abstract.ErrInvalidInput, false, "%v", err)
	}
	return makeFailure(abstract.ErrOther, false, "open cache store: %v", err)
}

func classifyPlanError(ctx context.Context, err error) *abstract.Failure {
	if f := failureFromContext(ctx); f != nil {
		return f
	}
	if errors.Is(err, context.Canceled) {
		return makeFailure(abstract.ErrCanceled, false, "check canceled: %v", err)
	}
	if errors.Is(err, context.DeadlineExceeded) {
		return makeFailure(abstract.ErrTimedOut, true, "check timed out: %v", err)
	}
	msg := err.Error()
	if strings.Contains(msg, "has no built artifacts in search paths") ||
		strings.Contains(msg, "does not exist") && strings.Contains(msg, "donor") ||
		strings.Contains(msg, "missing lean-toolchain") {
		return makeFailure(abstract.ErrMissingDep, false, "%s", msg)
	}
	if strings.Contains(msg, "uses toolchain") && strings.Contains(msg, "donor") ||
		strings.Contains(msg, "not a .lean source file") ||
		strings.Contains(msg, "cannot be combined with") ||
		strings.Contains(msg, "invalid donor directory") ||
		strings.Contains(msg, "import cycle") ||
		strings.Contains(msg, "max_private_mb") {
		return makeFailure(abstract.ErrInvalidInput, false, "%s", msg)
	}
	return makeFailure(abstract.ErrOther, false, "%s", msg)
}
