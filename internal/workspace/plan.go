package workspace

import (
	"bytes"
	"context"
	"crypto/sha256"
	"errors"
	"fmt"
	"io/fs"
	"math/bits"
	"os"
	"os/exec"
	"path/filepath"
	"sort"
	"strings"
	"time"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/lakefile"
	"github.com/orbitingflea/lean-fast/internal/leanlex"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

// StdinOverlay represents an unsaved buffer verified in memory without mutating disk.
type StdinOverlay struct {
	Target  string `json:"target"`
	Content []byte `json:"content"`
}

// CheckPlanInput specifies targets, environment, and fail-closed verification flags for PlanCheck.
type CheckPlanInput struct {
	WorktreeDir                  string
	Targets                      []string
	All                          bool
	DefaultTargetsOnly           bool
	Stdin                        *StdinOverlay
	DonorOverride                string
	DenySorry                    bool
	NoCache                      bool
	RequireUnstubbed             bool
	ClientEnv                    map[string]string
	IncludeConfigAndAssetChanges bool
	EvalHooks                    *lakefile.EvalHooks
	DigestCache                  fsutil.FileDigestCache
	OleanImportsCache            OleanImportsCache
}

// ModulePlanKind describes how PlanCheck resolved a module's initial action.
type ModulePlanKind uint8

const (
	PlanElaborate ModulePlanKind = iota
	PlanSkipOverlay
	PlanLinkDonor
)

func (k ModulePlanKind) String() string {
	switch k {
	case PlanElaborate:
		return "elaborate"
	case PlanSkipOverlay:
		return "skip_overlay"
	case PlanLinkDonor:
		return "link_donor"
	default:
		return "unknown"
	}
}

// PlannedModule holds the complete planned check inputs for one module node in the topological DAG.
type PlannedModule struct {
	Module                 string                       `json:"module"`
	AbsFile                string                       `json:"abs_file"`
	SrcDir                 string                       `json:"src_dir"`
	Source                 []byte                       `json:"-"`
	SourceHash             Hash256                      `json:"-"`
	Header                 ParsedHeader                 `json:"header"`
	HeaderRootStatus       HeaderRootStatus             `json:"header_root_status"`
	HeaderRootHash         string                       `json:"header_root_hash,omitempty"`
	SemanticOpts           []LeanOption                 `json:"semantic_opts,omitempty"`
	ExternalEnvDigest      Hash256                      `json:"-"`
	OptsHash               Hash256                      `json:"-"`
	LocalDeps              []string                     `json:"local_deps,omitempty"`
	TransitiveDeps         []string                     `json:"transitive_deps,omitempty"`
	PrivateExportDeps      map[string]bool              `json:"private_export_deps,omitempty"`
	IsTarget               bool                         `json:"is_target"`
	IsVolatile             bool                         `json:"is_volatile"`
	InspectsAxioms         bool                         `json:"inspects_axioms,omitempty"`
	NeedsFailClosedNoCache bool                         `json:"needs_fail_closed_no_cache,omitempty"`
	NeedsExclusiveWorker   bool                         `json:"needs_exclusive_worker,omitempty"`
	HasAnalysis            bool                         `json:"-"`
	Analysis               leanlex.SourceAnalysis       `json:"-"`
	NeedsRuntimeIR         bool                         `json:"needs_runtime_ir"`
	NeedsBackendCompile    bool                         `json:"needs_backend_compile,omitempty"`
	RequireUnstubbed       bool                         `json:"require_unstubbed,omitempty"`
	TrackedAssets          map[string]TrackedAssetStamp `json:"tracked_assets,omitempty"`
	TrackedEnvVars         map[string]string            `json:"tracked_env_vars,omitempty"`
	HasDynamicEnv          bool                         `json:"has_dynamic_env,omitempty"`
	TrackedInputsDigest    string                       `json:"tracked_inputs_digest,omitempty"`
	EmitOleanBase          string                       `json:"emit_olean_base,omitempty"`
	InitialPlan            ModulePlanKind               `json:"initial_plan"`
	PreResolved            *ResolvedModuleArtifact      `json:"pre_resolved,omitempty"`
	PreResolvedCASKey      string                       `json:"pre_resolved_cas_key,omitempty"`
}

// CheckPlan is the topologically leveled module check plan produced by PlanCheck.
type CheckPlan struct {
	Layout    *ProjectLayout
	Levels    [][]PlannedModule
	DenySorry bool
	NoCache   bool
}

type discoveredTarget struct {
	mod        string
	absFile    string
	srcDir     string
	inMemBytes []byte
	volatile   bool
}

// PlanCheck discovers the project, builds the transitive local module DAG, propagates IR/ambient/axiom
// constraints, and classifies each module as PlanElaborate, PlanSkipOverlay (_cas hit), or PlanLinkDonor.
func PlanCheck(ctx context.Context, cacheRoot string, in CheckPlanInput) (*CheckPlan, error) {
	var digestCache fsutil.FileDigestCache
	var oleanCache OleanImportsCache
	if !in.NoCache {
		digestCache = in.DigestCache
		oleanCache = in.OleanImportsCache
	}
	layout, targets, err := discoverPlanTargets(ctx, cacheRoot, in, digestCache)
	if err != nil {
		return nil, err
	}
	plan := &CheckPlan{
		Layout:    layout,
		DenySorry: in.DenySorry,
		NoCache:   in.NoCache,
	}
	if len(targets) == 0 {
		return plan, nil
	}

	nodes, err := buildModuleGraph(layout, targets, in.ClientEnv)
	if err != nil {
		return nil, err
	}
	levelNames, err := levelModuleGraph(nodes)
	if err != nil {
		return nil, err
	}
	var donorLoader *donorContextLoader
	if !in.NoCache && layout.DonorRoot != "" && layout.DonorLocalBuildDir != "" && layout.ProjectRoot != "" {
		donorLoader = &donorContextLoader{}
	}
	extCache := newExternalImportCache(layout.Toolchain, layout.PackageSearchDirs, digestCache, oleanCache, in.NoCache)
	extCache.skipPartMTime = donorLoader == nil
	extMaxMTime, err := computeModuleKeys(layout, nodes, levelNames, extCache)
	if err != nil {
		return nil, err
	}
	propagateRuntimeIR(nodes, levelNames)
	propagateAmbientTaint(nodes, in.RequireUnstubbed)

	if !in.NoCache {
		resolved := make(map[string]ResolvedModuleArtifact)
		donorMTime := make(map[string]time.Time)
		for _, names := range levelNames {
			for _, mod := range names {
				pm := nodes[mod]
				if pm.NeedsFailClosedNoCache {
					continue
				}
				classifyCachedOrDonor(ctx, layout, in, donorLoader, pm, nodes, resolved, extMaxMTime, donorMTime)
			}
		}
	}

	plan.Levels = make([][]PlannedModule, len(levelNames))
	for lv, names := range levelNames {
		plan.Levels[lv] = make([]PlannedModule, 0, len(names))
		for _, mod := range names {
			plan.Levels[lv] = append(plan.Levels[lv], *nodes[mod])
		}
	}
	return plan, nil
}

// discoverPlanTargets discovers the project layout from the worktree (or the first
// stdin/positional target) and resolves the requested target files.
func discoverPlanTargets(
	ctx context.Context,
	cacheRoot string,
	in CheckPlanInput,
	digestCache fsutil.FileDigestCache,
) (*ProjectLayout, []discoveredTarget, error) {
	startPath := in.WorktreeDir
	if strings.TrimSpace(startPath) == "" && in.Stdin != nil && strings.TrimSpace(in.Stdin.Target) != "" {
		startPath = in.Stdin.Target
	}
	if strings.TrimSpace(startPath) == "" && len(in.Targets) > 0 {
		startPath = in.Targets[0]
	}
	layout, err := discoverProjectWithOptions(ctx, cacheRoot, startPath, in.DonorOverride, discoverOptions{
		ClientEnv:   in.ClientEnv,
		EvalHooks:   in.EvalHooks,
		DigestCache: digestCache,
		NoCache:     in.NoCache,
	})
	if err != nil {
		return nil, nil, err
	}

	baseWD := in.WorktreeDir
	if strings.TrimSpace(baseWD) == "" {
		baseWD, err = os.Getwd()
		if err != nil {
			return nil, nil, err
		}
	} else {
		baseWD, err = toolchain.CanonicalPathAllowMissingTail(baseWD)
		if err != nil {
			return nil, nil, err
		}
	}

	targets, err := resolveTargets(ctx, layout, baseWD, in)
	if err != nil {
		return nil, nil, err
	}
	return layout, targets, nil
}

// buildModuleGraph walks imports breadth-first from targets, loading every reachable
// local module into a node and recording its sorted direct local dependencies.
func buildModuleGraph(
	layout *ProjectLayout,
	targets []discoveredTarget,
	clientEnv map[string]string,
) (map[string]*PlannedModule, error) {
	nodes := make(map[string]*PlannedModule)
	rootHdrCache := make(map[string]cachedRootHeader)
	var queue []string

	enqueue := func(dt discoveredTarget, isTarget bool) error {
		if existing, ok := nodes[dt.mod]; ok {
			if filepath.Clean(existing.AbsFile) != filepath.Clean(dt.absFile) {
				return fmt.Errorf("duplicate module %q: both %s and %s resolve to the same module name", dt.mod, existing.AbsFile, dt.absFile)
			}
			if isTarget {
				existing.IsTarget = true
			}
			return nil
		}
		pm, err := loadPlannedModule(layout, dt, isTarget, rootHdrCache, clientEnv)
		if err != nil {
			return err
		}
		nodes[dt.mod] = pm
		queue = append(queue, dt.mod)
		return nil
	}

	for _, t := range targets {
		if err := enqueue(t, true); err != nil {
			return nil, err
		}
	}

	for len(queue) > 0 {
		curMod := queue[0]
		queue = queue[1:]
		pm := nodes[curMod]
		seenLocal := make(map[string]bool)
		for _, imp := range pm.Header.Imports {
			if imp.Module == curMod {
				return nil, fmt.Errorf("import cycle: %s -> %s", curMod, curMod)
			}
			if existingDep, ok := nodes[imp.Module]; ok {
				if !seenLocal[existingDep.Module] {
					seenLocal[existingDep.Module] = true
					pm.LocalDeps = append(pm.LocalDeps, existingDep.Module)
				}
				continue
			}
			if depFile, depSrcDir, ok := findLocalModuleFile(layout, pm, imp.Module); ok {
				if err := enqueue(discoveredTarget{
					mod:     imp.Module,
					absFile: depFile,
					srcDir:  depSrcDir,
				}, false); err != nil {
					return nil, err
				}
				if !seenLocal[imp.Module] {
					seenLocal[imp.Module] = true
					pm.LocalDeps = append(pm.LocalDeps, imp.Module)
				}
				continue
			}
			if err := checkMissingExternalPackage(layout, imp.Module); err != nil {
				return nil, err
			}
		}
		sort.Strings(pm.LocalDeps)
	}
	return nodes, nil
}

// loadPlannedModule reads and analyzes one module source into a PlanElaborate node.
func loadPlannedModule(
	layout *ProjectLayout,
	dt discoveredTarget,
	isTarget bool,
	rootHdrCache map[string]cachedRootHeader,
	clientEnv map[string]string,
) (*PlannedModule, error) {
	var src []byte
	if dt.volatile {
		src = append([]byte(nil), dt.inMemBytes...)
	} else {
		var rErr error
		src, rErr = os.ReadFile(dt.absFile)
		if rErr != nil {
			return nil, rErr
		}
	}
	hdr, hErr := leanlex.ScanHeader(src)
	if hErr != nil {
		return nil, fmt.Errorf("%s: %w", dt.absFile, hErr)
	}
	hdrRootStatus, hdrRootHash := classifyHeaderRootCached(dt.absFile, dt.mod, rootHdrCache)
	setupSpec := layout.SetupSpecForFile(dt.absFile)
	emitBase := ""
	if !dt.volatile {
		emitBase = ModuleArtifactBase(string(layout.OverlayLib), dt.mod)
	}
	an := leanlex.AnalyzeSource(src)
	trackedAssets, trackedEnv, hasDynEnv, trackedDigest := collectTrackedModuleInputsWithAnalysis(
		layout.ProjectRoot, dt.absFile, an, setupSpec.Dynlibs, setupSpec.Plugins, clientEnv,
	)
	return &PlannedModule{
		Module:                 dt.mod,
		AbsFile:                dt.absFile,
		SrcDir:                 dt.srcDir,
		Source:                 src,
		SourceHash:             Hash256(sha256.Sum256(src)),
		Header:                 hdr,
		HeaderRootStatus:       hdrRootStatus,
		HeaderRootHash:         hdrRootHash,
		SemanticOpts:           setupSpec.SemanticOpts,
		IsTarget:               isTarget,
		IsVolatile:             dt.volatile,
		InspectsAxioms:         an.InspectsAxioms,
		NeedsFailClosedNoCache: an.NeedsDirectNoCache(),
		NeedsExclusiveWorker:   an.ExecutesAmbientIO(),
		HasAnalysis:            true,
		Analysis:               an,
		TrackedAssets:          trackedAssets,
		TrackedEnvVars:         trackedEnv,
		HasDynamicEnv:          hasDynEnv,
		TrackedInputsDigest:    trackedDigest,
		EmitOleanBase:          emitBase,
		InitialPlan:            PlanElaborate,
	}, nil
}

// levelModuleGraph groups nodes into sorted topological levels (rejecting cycles) and
// fills each node's sorted TransitiveDeps and PrivateExportDeps.
func levelModuleGraph(nodes map[string]*PlannedModule) ([][]string, error) {
	levelsMap, err := computeTopoLevelsAndDetectCycles(nodes)
	if err != nil {
		return nil, err
	}

	maxLvl := 0
	for _, lv := range levelsMap {
		if lv > maxLvl {
			maxLvl = lv
		}
	}
	levelNames := make([][]string, maxLvl+1)
	for mod, lv := range levelsMap {
		levelNames[lv] = append(levelNames[lv], mod)
	}
	for lv := range levelNames {
		sort.Strings(levelNames[lv])
	}

	n := len(nodes)
	if n == 0 {
		return levelNames, nil
	}

	// Assign alphabetical dense IDs so ascending bitset scans emit sorted TransitiveDeps
	// without per-node maps or sorts.
	allNames := make([]string, 0, n)
	for _, names := range levelNames {
		allNames = append(allNames, names...)
	}
	sort.Strings(allNames)

	idByName := make(map[string]int, n)
	nodeByID := make([]*PlannedModule, n)
	for id, mod := range allNames {
		idByName[mod] = id
		nodeByID[id] = nodes[mod]
	}

	topoOrder := make([]int, 0, n)
	for _, names := range levelNames {
		for _, mod := range names {
			topoOrder = append(topoOrder, idByName[mod])
		}
	}

	words := (n + 63) / 64
	transBits := make([]uint64, n*words)
	transCounts := make([]int, n)
	totalTrans := 0

	// Verify whether Header.Imports restricted to nodes equals LocalDeps so
	// PrivateExportDeps can reuse the topological bitset DP.
	hdrMatchesLocal := true
	anyIsModule := false
	hasAnyImportAll := false
	seenStamp := make([]int, n)
	var importAllEdges [][]int

	for step, uid := range topoOrder {
		pm := nodeByID[uid]
		if pm.Header.IsModule {
			anyIsModule = true
		}

		dst := transBits[uid*words : (uid+1)*words]
		localStamp := 2*step + 1
		matchedStamp := 2*step + 2
		uniqueLocal := 0
		for _, d := range pm.LocalDeps {
			did, ok := idByName[d]
			if !ok {
				hdrMatchesLocal = false
				continue
			}
			if seenStamp[did] != localStamp {
				seenStamp[did] = localStamp
				uniqueLocal++
			}
			dst[did>>6] |= uint64(1) << (uint(did) & 63)
			orBitset(dst, transBits[did*words:(did+1)*words])
		}

		cnt := countBitset(dst)
		transCounts[uid] = cnt
		totalTrans += cnt

		if hdrMatchesLocal {
			matched := 0
			for _, imp := range pm.Header.Imports {
				vid, ok := idByName[imp.Module]
				if !ok {
					continue
				}
				if st := seenStamp[vid]; st == localStamp {
					seenStamp[vid] = matchedStamp
					matched++
				} else if st != matchedStamp {
					hdrMatchesLocal = false
					break
				}
				if imp.ImportAll {
					if !hasAnyImportAll {
						hasAnyImportAll = true
						importAllEdges = make([][]int, n)
					}
					importAllEdges[uid] = append(importAllEdges[uid], vid)
				}
			}
			if matched != uniqueLocal {
				hdrMatchesLocal = false
			}
		}
	}

	transSlab := make([]string, totalTrans)
	off := 0
	for uid, pm := range nodeByID {
		cnt := transCounts[uid]
		if cnt == 0 {
			pm.TransitiveDeps = []string{}
			continue
		}
		out := transSlab[off : off+cnt : off+cnt]
		off += cnt
		fillBitsetNames(out, transBits[uid*words:(uid+1)*words], allNames)
		pm.TransitiveDeps = out
	}

	if !hdrMatchesLocal {
		populatePrivateExportDepsFallback(nodes)
		return levelNames, nil
	}

	// Non-`module` nodes access private exports of every reachable local dep (transBits);
	// `module` nodes access private exports only along non-empty ImportAll paths (privBits).
	var privBits []uint64
	if anyIsModule && hasAnyImportAll {
		privBits = make([]uint64, n*words)
		for _, uid := range topoOrder {
			if len(importAllEdges[uid]) == 0 {
				continue
			}
			dst := privBits[uid*words : (uid+1)*words]
			for _, vid := range importAllEdges[uid] {
				dst[vid>>6] |= uint64(1) << (uint(vid) & 63)
				orBitset(dst, privBits[vid*words:(vid+1)*words])
			}
		}
	}

	for uid, pm := range nodeByID {
		if !pm.Header.IsModule {
			if cnt := transCounts[uid]; cnt > 0 {
				if pm.PrivateExportDeps == nil {
					pm.PrivateExportDeps = make(map[string]bool, cnt)
				}
				for _, td := range pm.TransitiveDeps {
					pm.PrivateExportDeps[td] = true
				}
			}
			continue
		}
		if privBits == nil {
			continue
		}
		bitsRow := privBits[uid*words : (uid+1)*words]
		if cnt := countBitset(bitsRow); cnt > 0 {
			if pm.PrivateExportDeps == nil {
				pm.PrivateExportDeps = make(map[string]bool, cnt)
			}
			for wi, w := range bitsRow {
				for base := wi << 6; w != 0; w &= w - 1 {
					pm.PrivateExportDeps[allNames[base+bits.TrailingZeros64(w)]] = true
				}
			}
		}
	}
	return levelNames, nil
}

func orBitset(dst, src []uint64) {
	if len(dst) == 0 {
		return
	}
	_ = src[len(dst)-1]
	for i := range dst {
		dst[i] |= src[i]
	}
}

func countBitset(bs []uint64) int {
	total := 0
	for _, w := range bs {
		total += bits.OnesCount64(w)
	}
	return total
}

func fillBitsetNames(out []string, bs []uint64, allNames []string) {
	k := 0
	for wi, w := range bs {
		for base := wi << 6; w != 0; w &= w - 1 {
			out[k] = allNames[base+bits.TrailingZeros64(w)]
			k++
		}
	}
}

func populatePrivateExportDepsFallback(nodes map[string]*PlannedModule) {
	depHeaders := make(map[string]ParsedHeader, len(nodes))
	for mod, pm := range nodes {
		depHeaders[mod] = pm.Header
	}
	for _, pm := range nodes {
		access := computeImportAccess(pm.Header, depHeaders)
		for td, st := range access {
			if st.ImportAll {
				if pm.PrivateExportDeps == nil {
					pm.PrivateExportDeps = make(map[string]bool)
				}
				pm.PrivateExportDeps[td] = true
			}
		}
	}
}

// computeModuleKeys sets each node's ExternalEnvDigest and OptsHash.
//
// Per-module transitive external import digests are scoped strictly to each module's own
// transitive local dependency closure so adding unrelated targets in multi-target or --all
// plans never shifts digests or skips shadowed external modules.
func computeModuleKeys(
	layout *ProjectLayout,
	nodes map[string]*PlannedModule,
	levelNames [][]string,
	extCache *externalImportCache,
) (map[string]time.Time, error) {
	extMaxMTime := make(map[string]time.Time, len(nodes))
	for _, names := range levelNames {
		for _, mod := range names {
			pm := nodes[mod]
			var modLocal map[string]bool
			if len(pm.TransitiveDeps) > 0 {
				modLocal = make(map[string]bool, len(pm.TransitiveDeps))
				for _, td := range pm.TransitiveDeps {
					modLocal[td] = true
				}
			}
			seeds := collectExternalSeedsForModule(pm, nodes, modLocal)
			extDig, extMTime, eErr := extCache.computeDigestWithMTime(layout.Toolchain, seeds, modLocal)
			if eErr != nil {
				return nil, fmt.Errorf("%s: external import hash: %w", pm.AbsFile, eErr)
			}
			pm.ExternalEnvDigest = extDig
			if !extMTime.IsZero() {
				extMaxMTime[mod] = extMTime
			}
			oHash, oErr := lakefile.SemanticOptionsHash(pm.SemanticOpts, extDig)
			if oErr != nil {
				return nil, fmt.Errorf("%s: %w", pm.AbsFile, oErr)
			}
			pm.OptsHash = oHash
		}
	}
	return extMaxMTime, nil
}

// propagateRuntimeIR marks local imports whose runtime IR their importers load, walking the
// DAG from the top level down per Lean 4.36 `Environment.lean:2515-2556`.
func propagateRuntimeIR(nodes map[string]*PlannedModule, levelNames [][]string) {
	needsIRTrans := make(map[string]bool)
	for lv := len(levelNames) - 1; lv >= 0; lv-- {
		for _, mod := range levelNames[lv] {
			u := nodes[mod]
			for _, imp := range u.Header.Imports {
				v, isLocal := nodes[imp.Module]
				if !isLocal {
					continue
				}
				if !u.Header.IsModule || imp.IsMeta || needsIRTrans[mod] {
					v.NeedsRuntimeIR = true
					needsIRTrans[v.Module] = true
				} else if imp.ImportAll {
					v.NeedsRuntimeIR = true
				}
			}
		}
	}
}

// propagateAmbientTaint pushes ambient/exec taint and unstubbed-axiom requirements from each
// node's transitive deps so it carries its fail-closed constraints.
func propagateAmbientTaint(nodes map[string]*PlannedModule, requireUnstubbed bool) {
	hasAmbientSrc := make(map[string]bool, len(nodes))
	hasTrackedInput := make(map[string]bool, len(nodes))
	definesIOMeta := make(map[string]bool, len(nodes))
	hasEvalOrCmd := make(map[string]bool, len(nodes))
	hasNativeDec := make(map[string]bool, len(nodes))
	hasPureInit := make(map[string]bool, len(nodes))
	hasOpaqueInit := make(map[string]bool, len(nodes))
	shadowsInit := make(map[string]bool, len(nodes))
	for mod, pm := range nodes {
		an := pm.Analysis
		if !pm.HasAnalysis {
			an = leanlex.AnalyzeSource(pm.Source)
		}
		hasAmbientSrc[mod] = an.HasAmbientSource()
		hasTrackedInput[mod] = len(an.LiteralGetEnvKeys) > 0 || len(an.LiteralIncludePaths) > 0
		definesIOMeta[mod] = an.DefinesIOMetaprogram
		hasEvalOrCmd[mod] = an.HasEvalOrRunCmd
		hasNativeDec[mod] = an.HasNativeDecide
		hasPureInit[mod] = an.HasPureInit
		hasOpaqueInit[mod] = an.HasOpaqueInit
		shadowsInit[mod] = an.ShadowsInitAlloc
	}
	// If a module with an otherwise-pure `initialize` imports a dep shadowing `IO`/`Std`/`Mutex`
	// or `mkRef`/`Mutex.new`, promote it fail-closed (cross-module shadowing safety).
	for mod, pm := range nodes {
		if !hasPureInit[mod] || hasOpaqueInit[mod] {
			continue
		}
		for _, td := range pm.TransitiveDeps {
			if shadowsInit[td] {
				hasOpaqueInit[mod] = true
				pm.NeedsFailClosedNoCache = true
				pm.NeedsExclusiveWorker = true
				break
			}
		}
	}
	// In Lean 4, `import M` runs M's `initialize` actions during `importModules`, and macro/elab
	// invocations run M's metaprograms inside downstream importers. Only propagate taint from
	// IO-capable metaprograms and non-pure `initialize` bindings; ordinary runtime `def ... : IO`
	// and pure in-memory `IO.Ref`/`Std.Mutex` initializers stay cacheable unless executed via an
	// elaboration-time site.
	ambientMacroDep := make(map[string]bool, len(nodes))
	execMacroDep := make(map[string]bool, len(nodes))
	for mod, pm := range nodes {
		if hasOpaqueInit[mod] {
			ambientMacroDep[mod] = true
			continue
		}
		if !definesIOMeta[mod] {
			continue
		}
		if hasAmbientSrc[mod] {
			ambientMacroDep[mod] = true
			continue
		}
		for _, td := range pm.TransitiveDeps {
			if hasAmbientSrc[td] {
				ambientMacroDep[mod] = true
				break
			}
		}
		if ambientMacroDep[mod] {
			continue
		}
		if hasEvalOrCmd[mod] || hasTrackedInput[mod] {
			execMacroDep[mod] = true
			continue
		}
		for _, td := range pm.TransitiveDeps {
			if hasTrackedInput[td] {
				execMacroDep[mod] = true
				break
			}
		}
	}
	reqUnstub := make(map[string]bool)
	for _, pm := range nodes {
		if pm.InspectsAxioms {
			for _, td := range pm.TransitiveDeps {
				reqUnstub[td] = true
			}
		}
		canRunDep := definesIOMeta[pm.Module] || hasEvalOrCmd[pm.Module] || hasNativeDec[pm.Module]
		for _, td := range pm.TransitiveDeps {
			if ambientMacroDep[td] || (canRunDep && hasAmbientSrc[td]) {
				pm.NeedsFailClosedNoCache = true
				pm.NeedsExclusiveWorker = true
				break
			}
			if execMacroDep[td] || (definesIOMeta[pm.Module] && hasTrackedInput[td]) {
				pm.NeedsFailClosedNoCache = true
			}
		}
	}
	for mod, pm := range nodes {
		pm.RequireUnstubbed = requireUnstubbed || reqUnstub[mod]
		pm.NeedsBackendCompile = true
	}
}

func classifyCachedOrDonor(
	ctx context.Context,
	layout *ProjectLayout,
	in CheckPlanInput,
	donorLoader *donorContextLoader,
	pm *PlannedModule,
	nodes map[string]*PlannedModule,
	resolved map[string]ResolvedModuleArtifact,
	extMaxMTime map[string]time.Time,
	donorMTime map[string]time.Time,
) {
	if pm.IsVolatile {
		return
	}
	allDepsResolved := true
	allDepsDonor := true
	for _, d := range pm.TransitiveDeps {
		dp := nodes[d]
		if dp.InitialPlan == PlanElaborate {
			allDepsResolved = false
			allDepsDonor = false
			break
		}
		if dp.InitialPlan != PlanLinkDonor {
			allDepsDonor = false
		}
	}
	if !allDepsResolved {
		return
	}

	if layout.CacheRoot != "" {
		if art, matchedKey, ok := MatchCASArtifactAndKey(layout.CacheRoot, layout.Toolchain.Digest, layout.PackageName, *pm, resolved); ok {
			pm.InitialPlan = PlanSkipOverlay
			pm.PreResolved = &art
			pm.PreResolvedCASKey = matchedKey
			resolved[pm.Module] = art
			return
		}
	}

	if !allDepsDonor || donorLoader == nil || donorLoader.unusable() {
		return
	}

	relFromRoot, rErr := filepath.Rel(layout.ProjectRoot, pm.AbsFile)
	if rErr != nil || !IsCleanSubpath(relFromRoot) {
		return
	}
	donorLean := filepath.Join(layout.DonorRoot, relFromRoot)
	donorStat, sErr := os.Stat(donorLean)
	if sErr != nil || donorStat.IsDir() {
		return
	}
	donorBytes, bErr := os.ReadFile(donorLean)
	if bErr != nil || sha256.Sum256(donorBytes) != [32]byte(pm.SourceHash) {
		return
	}

	donorCtx := donorLoader.get(ctx, layout, in)
	if donorCtx == nil || donorCtx.Disabled || donorCtx.Layout == nil {
		return
	}
	wtSpec := layout.SetupSpecForFile(pm.AbsFile)
	donorSpec := donorCtx.Layout.SetupSpecForFile(donorLean)
	if !setupSpecsEqual(wtSpec, donorSpec) {
		return
	}
	donorBase := ModuleArtifactBase(string(layout.DonorLocalBuildDir), pm.Module)
	if !donorTrackedInputsFresh(layout.ProjectRoot, donorCtx.Layout.ProjectRoot, pm, donorLean, donorBase) {
		return
	}
	minFreshMTime := donorCtx.MaxCfgMTime
	if t := extMaxMTime[pm.Module]; t.After(minFreshMTime) {
		minFreshMTime = t
	}
	for _, d := range pm.LocalDeps {
		if t := donorMTime[d]; t.After(minFreshMTime) {
			minFreshMTime = t
		}
	}
	oParts, iParts, maxPartMTime, ok := checkDonorFreshParts(donorBase, pm.Header.IsModule, pm.NeedsRuntimeIR, donorStat, minFreshMTime)
	if !ok {
		return
	}
	traceInfo := parseDonorLakeTraceInfo(donorTraceSpec{
		donorBase:     donorBase,
		projectRoot:   layout.ProjectRoot,
		donorRoot:     layout.DonorRoot,
		modAbsFile:    pm.AbsFile,
		wantIsModule:  pm.Header.IsModule,
		minFreshMTime: minFreshMTime,
		srcDirs:       layout.SrcDirs,
	})
	if traceInfo.RejectPlan {
		return
	}
	expHash, autoHash, hErr := hashDonorExportedOlean(pm, oParts, iParts, resolved)
	if hErr != nil {
		return
	}
	mayHaveSilentSorry := oleanPartsMentionSorryAx(oParts) && (!traceInfo.TraceOK || traceInfo.SorryCount == 0)
	pm.InitialPlan = PlanLinkDonor
	art := ResolvedModuleArtifact{
		Module:                  pm.Module,
		IsModule:                pm.Header.IsModule,
		HeaderRootStatus:        pm.HeaderRootStatus,
		HeaderRootHash:          pm.HeaderRootHash,
		BaseOleanPath:           donorBase,
		OleanParts:              oParts,
		IRParts:                 iParts,
		OleanExportHash:         expHash,
		PrivateExportHash:       expHash,
		ModuleAutomationHash:    autoHash,
		AxiomDigest:             expHash,
		Unstubbed:               !mayHaveSilentSorry,
		BackendCompiled:         true,
		DonorTraceLoaded:        traceInfo.TraceOK,
		DonorRemoteCacheLoaded:  traceInfo.RemoteCacheOK,
		DonorMayHaveSilentSorry: mayHaveSilentSorry,
		SorryCount:              traceInfo.SorryCount,
		WarningCount:            traceInfo.WarnCount,
		Diagnostics:             traceInfo.Diags,
	}
	pm.PreResolved = &art
	resolved[pm.Module] = art
	donorMTime[pm.Module] = maxPartMTime
}

// computeTopoLevelsAndDetectCycles assigns 0-based topological wave levels and rejects import cycles.
func computeTopoLevelsAndDetectCycles(nodes map[string]*PlannedModule) (map[string]int, error) {
	const (
		unvisited uint8 = 0
		visiting  uint8 = 1
		visited   uint8 = 2
	)
	color := make(map[string]uint8, len(nodes))
	level := make(map[string]int, len(nodes))
	var stack []string

	allMods := make([]string, 0, len(nodes))
	for m := range nodes {
		allMods = append(allMods, m)
	}
	sort.Strings(allMods)

	var dfs func(u string) (int, error)
	dfs = func(u string) (int, error) {
		color[u] = visiting
		stack = append(stack, u)
		lv := 0
		for _, dep := range nodes[u].LocalDeps {
			switch color[dep] {
			case visiting:
				idx := 0
				for i, s := range stack {
					if s == dep {
						idx = i
						break
					}
				}
				cyc := append([]string(nil), stack[idx:]...)
				cyc = append(cyc, dep)
				return 0, fmt.Errorf("import cycle detected: %s", strings.Join(cyc, " -> "))
			case unvisited:
				dl, err := dfs(dep)
				if err != nil {
					return 0, err
				}
				if dl+1 > lv {
					lv = dl + 1
				}
			case visited:
				if level[dep]+1 > lv {
					lv = level[dep] + 1
				}
			}
		}
		stack = stack[:len(stack)-1]
		color[u] = visited
		level[u] = lv
		return lv, nil
	}

	for _, m := range allMods {
		if color[m] == unvisited {
			if _, err := dfs(m); err != nil {
				return nil, err
			}
		}
	}
	return level, nil
}

func resolveTargets(ctx context.Context, layout *ProjectLayout, baseWD string, in CheckPlanInput) ([]discoveredTarget, error) {
	if in.Stdin != nil {
		if in.All {
			return nil, errors.New("--stdin cannot be combined with --all")
		}
		if strings.TrimSpace(in.Stdin.Target) == "" {
			return nil, errors.New("stdin target file path is required")
		}
		absT, err := resolvePathFrom(baseWD, in.Stdin.Target)
		if err != nil {
			return nil, err
		}
		if len(in.Targets) > 1 {
			return nil, errors.New("--stdin allows at most one matching target")
		}
		if len(in.Targets) == 1 {
			t0, err := resolvePathFrom(baseWD, in.Targets[0])
			if err != nil || t0 != absT {
				return nil, fmt.Errorf("--stdin target %q does not match positional target %q", absT, in.Targets[0])
			}
		}
		mod, sd := MapFileToModule(layout, absT)
		return []discoveredTarget{{
			mod:        mod,
			absFile:    absT,
			srcDir:     sd,
			inMemBytes: in.Stdin.Content,
			volatile:   true,
		}}, nil
	}

	var out []discoveredTarget
	seenFile := make(map[string]bool)
	addFile := func(absFile string) {
		clean := filepath.Clean(absFile)
		if seenFile[clean] {
			return
		}
		if filepath.Base(clean) == "lakefile.lean" {
			return
		}
		seenFile[clean] = true
		mod, sd := MapFileToModule(layout, clean)
		out = append(out, discoveredTarget{mod: mod, absFile: clean, srcDir: sd})
	}

	if in.All || in.DefaultTargetsOnly {
		files, err := EnumerateWorkspaceLeanFiles(layout, baseWD, in.DefaultTargetsOnly && !in.All)
		if err != nil {
			return nil, err
		}
		for _, f := range files {
			addFile(f)
		}
		return sortTargets(out), nil
	}

	if len(in.Targets) > 0 {
		for _, raw := range in.Targets {
			cand, err := resolvePathFrom(baseWD, raw)
			if err == nil {
				if st, sErr := os.Stat(cand); sErr == nil {
					if st.IsDir() {
						files, wErr := walkLeanDir(cand)
						if wErr != nil {
							return nil, wErr
						}
						for _, f := range files {
							addFile(f)
						}
						continue
					}
					if filepath.Ext(cand) != ".lean" {
						return nil, fmt.Errorf("target file %s is not a .lean source file", cand)
					}
					addFile(cand)
					continue
				}
			}
			modName := strings.TrimSuffix(strings.TrimSpace(raw), ".lean")
			if mf, _, ok := findLocalModuleInDirs(layout.SrcDirs, modName); ok {
				addFile(mf)
				continue
			}
			return nil, fmt.Errorf("target %q not found as .lean file, directory, or workspace module", raw)
		}
		return sortTargets(out), nil
	}

	gitDir := layout.ProjectRoot
	if gitDir == "" {
		gitDir = baseWD
	}
	changes, err := discoverGitWorkspaceChanges(ctx, gitDir)
	if err != nil {
		return nil, err
	}
	for _, f := range changes.dirtyLean {
		addFile(f)
	}
	if in.IncludeConfigAndAssetChanges && (len(changes.deletedLean) > 0 || len(changes.dirtyNonLean) > 0) {
		if err := promoteConfigAssetAndDeletedTargets(layout, baseWD, changes, addFile); err != nil {
			return nil, err
		}
	}
	return sortTargets(out), nil
}

func sortTargets(ts []discoveredTarget) []discoveredTarget {
	sort.Slice(ts, func(i, j int) bool {
		if ts[i].mod != ts[j].mod {
			return ts[i].mod < ts[j].mod
		}
		return ts[i].absFile < ts[j].absFile
	})
	return ts
}

func resolvePathFrom(baseWD, p string) (string, error) {
	if !filepath.IsAbs(p) {
		p = filepath.Join(baseWD, p)
	}
	return toolchain.CanonicalPathAllowMissingTail(p)
}

// MapFileToModule maps absFile to its Lean module name and owning source root.
func MapFileToModule(layout *ProjectLayout, absFile string) (string, string) {
	clean := filepath.Clean(absFile)
	if bestLib, ok := selectBestMatchingLib(clean, layout.Libs); ok {
		if m, mOK := matchFileToLib(clean, bestLib); mOK {
			return m.mod, bestLib.SrcDir
		}
	}

	bestLen := -1
	bestMod := ""
	bestSrc := ""
	for _, sd := range layout.SrcDirs {
		rel, err := filepath.Rel(sd, clean)
		if err != nil || !IsCleanSubpath(rel) {
			continue
		}
		if len(sd) > bestLen {
			bestLen = len(sd)
			bestSrc = sd
			bestMod = leanlex.SlashPathToModule(filepath.ToSlash(strings.TrimSuffix(rel, ".lean")))
		}
	}
	if bestMod != "" {
		return bestMod, bestSrc
	}
	dir := filepath.Dir(clean)
	stem := strings.TrimSuffix(filepath.Base(clean), ".lean")
	return leanlex.FormatModuleSegments([]string{stem}), dir
}

func findLocalModuleFile(layout *ProjectLayout, requester *PlannedModule, mod string) (string, string, bool) {
	dirs := layout.SrcDirs
	if requester.SrcDir != "" {
		has := false
		for _, d := range dirs {
			if d == requester.SrcDir {
				has = true
				break
			}
		}
		if !has {
			dirs = append([]string{requester.SrcDir}, dirs...)
		}
	}
	return findLocalModuleInDirs(dirs, mod)
}

// findLocalModuleInDirs searches srcDirs for mod's `.lean` file.
func findLocalModuleInDirs(srcDirs []string, mod string) (string, string, bool) {
	segs := leanlex.SplitModuleSegments(mod)
	if len(segs) == 0 {
		return "", "", false
	}
	for _, sd := range srcDirs {
		elems := make([]string, 0, 1+len(segs))
		elems = append(elems, sd)
		elems = append(elems, segs...)
		cand := filepath.Join(elems...) + ".lean"
		if st, err := os.Stat(cand); err == nil && !st.IsDir() {
			return filepath.Clean(cand), sd, true
		}
	}
	return "", "", false
}

func checkMissingExternalPackage(layout *ProjectLayout, mod string) error {
	if len(layout.MissingPackages) == 0 {
		return nil
	}
	segs := leanlex.SplitModuleSegments(mod)
	if len(segs) == 0 {
		return nil
	}
	root := segs[0]
	switch root {
	case "Init", "Std", "Lean", "Lake":
		return nil
	}
	allDirs := make([]ReadOnlySearchDir, 0, len(layout.PackageSearchDirs)+1)
	allDirs = append(allDirs, layout.PackageSearchDirs...)
	allDirs = append(allDirs, layout.Toolchain.Sysroot.LibLeanDir())
	for _, d := range allDirs {
		dirPath := filepath.Join(string(d), root)
		oleanPath := dirPath + ".olean"
		if isDir(dirPath) {
			return nil
		}
		if st, err := os.Stat(oleanPath); err == nil && !st.IsDir() {
			return nil
		}
	}
	matchedMissing := len(layout.PackageSearchDirs) == 0
	if !matchedMissing {
		normRoot := strings.ReplaceAll(strings.ReplaceAll(strings.ToLower(root), "-", ""), "_", "")
		for _, mp := range layout.MissingPackages {
			normMP := strings.ReplaceAll(strings.ReplaceAll(strings.ToLower(mp), "-", ""), "_", "")
			if normRoot == normMP {
				matchedMissing = true
				break
			}
		}
	}
	if !matchedMissing {
		return nil
	}
	return fmt.Errorf(
		"external module %q (root %q) has no built artifacts in search paths (missing packages: %s); set CheckRequest.SharedDepsDir or LEAN_FAST_DONOR, or use a linked git worktree created via `git worktree add`",
		mod, root, strings.Join(layout.MissingPackages, ", "),
	)
}

// EnumerateWorkspaceLeanFiles returns `.lean` source files belonging to configured libraries/targets.
func EnumerateWorkspaceLeanFiles(layout *ProjectLayout, baseWD string, defaultOnly bool) ([]string, error) {
	if len(layout.Libs) == 0 {
		if defaultOnly && len(layout.DefaultTargets) > 0 {
			return nil, fmt.Errorf("defaultTargets %v configured, but no Lean library or executable targets were found", layout.DefaultTargets)
		}
		root := layout.ProjectRoot
		if root == "" {
			root = baseWD
		}
		return walkLeanDir(root)
	}
	var selected []LibTargetSpec
	if defaultOnly && len(layout.DefaultTargets) > 0 {
		byName := make(map[string][]LibTargetSpec, len(layout.Libs))
		for _, lib := range layout.Libs {
			if n := lakefile.CleanTargetName(lib.Name); n != "" {
				byName[n] = append(byName[n], lib)
			}
		}
		for _, dt := range layout.DefaultTargets {
			n := lakefile.CleanTargetName(dt)
			matched := byName[n]
			if len(matched) == 0 {
				return nil, fmt.Errorf("defaultTargets entry %q did not match any configured Lean library or executable", dt)
			}
			selected = append(selected, matched...)
		}
	} else if defaultOnly {
		for _, lib := range layout.Libs {
			if !lib.IsExe {
				selected = append(selected, lib)
			}
		}
		if len(selected) == 0 {
			selected = append(selected, layout.Libs...)
		}
	} else {
		defSet := make(map[string]bool, len(layout.DefaultTargets))
		for _, dt := range layout.DefaultTargets {
			if n := lakefile.CleanTargetName(dt); n != "" {
				defSet[n] = true
			}
		}
		for _, lib := range layout.Libs {
			if !lib.IsExe || defSet[lakefile.CleanTargetName(lib.Name)] {
				selected = append(selected, lib)
			}
		}
		if len(selected) == 0 {
			selected = append(selected, layout.Libs...)
		}
	}

	var out []string
	appendRootDirs := func(lib LibTargetSpec) error {
		for _, r := range lib.Roots {
			segs := leanlex.SplitModuleSegments(r)
			base := filepath.Join(append([]string{lib.SrcDir}, segs...)...)
			if st, err := os.Stat(base + ".lean"); err == nil && !st.IsDir() {
				out = append(out, base+".lean")
			}
			if isDir(base) {
				sub, err := walkLeanDir(base)
				if err != nil {
					return err
				}
				out = append(out, sub...)
			}
		}
		return nil
	}
	appendGlobs := func(lib LibTargetSpec) error {
		for _, g := range lib.Globs {
			prefix := strings.TrimSuffix(strings.TrimSuffix(g, ".*"), ".+")
			segs := leanlex.SplitModuleSegments(prefix)
			base := filepath.Join(append([]string{lib.SrcDir}, segs...)...)
			if !strings.HasSuffix(g, ".+") {
				if st, err := os.Stat(base + ".lean"); err == nil && !st.IsDir() {
					out = append(out, base+".lean")
				}
			}
			if (strings.HasSuffix(g, ".*") || strings.HasSuffix(g, ".+")) && isDir(base) {
				sub, err := walkLeanDir(base)
				if err != nil {
					return err
				}
				out = append(out, sub...)
			}
		}
		return nil
	}

	for _, lib := range selected {
		if lib.IsExe {
			for _, r := range lib.Roots {
				segs := leanlex.SplitModuleSegments(r)
				base := filepath.Join(append([]string{lib.SrcDir}, segs...)...)
				if st, err := os.Stat(base + ".lean"); err == nil && !st.IsDir() {
					out = append(out, base+".lean")
				}
			}
			continue
		}
		if !defaultOnly {
			if err := appendRootDirs(lib); err != nil {
				return nil, err
			}
			if err := appendGlobs(lib); err != nil {
				return nil, err
			}
			continue
		}
		if len(lib.Globs) > 0 {
			for _, r := range lib.Roots {
				segs := leanlex.SplitModuleSegments(r)
				base := filepath.Join(append([]string{lib.SrcDir}, segs...)...)
				if st, err := os.Stat(base + ".lean"); err == nil && !st.IsDir() {
					out = append(out, base+".lean")
				}
			}
			if err := appendGlobs(lib); err != nil {
				return nil, err
			}
			continue
		}
		if len(lib.Roots) > 0 {
			var rootFiles []string
			for _, r := range lib.Roots {
				segs := leanlex.SplitModuleSegments(r)
				base := filepath.Join(append([]string{lib.SrcDir}, segs...)...)
				if st, err := os.Stat(base + ".lean"); err == nil && !st.IsDir() {
					rootFiles = append(rootFiles, base+".lean")
				}
			}
			if len(rootFiles) > 0 {
				out = append(out, rootFiles...)
				continue
			}
			if err := appendRootDirs(lib); err != nil {
				return nil, err
			}
		}
	}
	if len(selected) > 0 && len(out) == 0 {
		return nil, fmt.Errorf("no workspace Lean source files matched selected targets")
	}
	return out, nil
}

func shouldSkipWorkspaceDir(name string) bool {
	return name == ".git" || name == ".lake" || name == ".worktrees" || name == ".github"
}

func walkLeanDir(root string) ([]string, error) {
	var files []string
	err := filepath.WalkDir(root, func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.IsDir() {
			if path != root && shouldSkipWorkspaceDir(d.Name()) {
				return filepath.SkipDir
			}
			return nil
		}
		if filepath.Ext(d.Name()) == ".lean" && d.Name() != "lakefile.lean" {
			files = append(files, path)
		}
		return nil
	})
	return files, err
}

type gitWorkspaceChanges struct {
	dirtyLean    []string
	deletedLean  []string
	dirtyNonLean []string
}

func isIgnoredGitStatusPath(slash string) bool {
	return slash == "" ||
		strings.HasSuffix(slash, "/") ||
		strings.HasPrefix(slash, ".lake/") ||
		strings.HasPrefix(slash, ".worktrees/") ||
		strings.HasPrefix(slash, ".git/")
}

func discoverGitWorkspaceChanges(ctx context.Context, dir string) (gitWorkspaceChanges, error) {
	topCmd := exec.CommandContext(ctx, "git", "--no-optional-locks", "-C", dir, "rev-parse", "--show-toplevel")
	topOut, err := topCmd.Output()
	if err != nil {
		return gitWorkspaceChanges{}, fmt.Errorf("no explicit targets given and %q is not a git repository", dir)
	}
	repoTop := strings.TrimSpace(string(topOut))
	realTop, err := toolchain.CanonicalPathAllowMissingTail(repoTop)
	if err != nil {
		realTop = repoTop
	}

	cmd := exec.CommandContext(ctx, "git", "--no-optional-locks", "-C", realTop, "status", "--porcelain=v1", "-z", "--untracked-files=all")
	out, err := cmd.Output()
	if err != nil {
		return gitWorkspaceChanges{}, fmt.Errorf("git status failed in %s: %w", realTop, err)
	}

	var ch gitWorkspaceChanges
	seenDirtyLean := make(map[string]bool)
	seenDelLean := make(map[string]bool)
	seenNonLean := make(map[string]bool)
	recordPath := func(relPath string, deleted bool) {
		slash := filepath.ToSlash(relPath)
		if isIgnoredGitStatusPath(slash) {
			return
		}
		absP := filepath.Join(realTop, filepath.FromSlash(relPath))
		if strings.HasSuffix(slash, ".lean") && filepath.Base(slash) != "lakefile.lean" {
			if deleted {
				if !seenDelLean[absP] {
					seenDelLean[absP] = true
					ch.deletedLean = append(ch.deletedLean, absP)
				}
				return
			}
			if st, sErr := os.Stat(absP); sErr == nil && !st.IsDir() {
				if !seenDirtyLean[absP] {
					seenDirtyLean[absP] = true
					ch.dirtyLean = append(ch.dirtyLean, absP)
				}
			} else if os.IsNotExist(sErr) && !seenDelLean[absP] {
				seenDelLean[absP] = true
				ch.deletedLean = append(ch.deletedLean, absP)
			}
			return
		}
		if deleted {
			if !seenNonLean[absP] {
				seenNonLean[absP] = true
				ch.dirtyNonLean = append(ch.dirtyNonLean, absP)
			}
			return
		}
		if st, sErr := os.Stat(absP); sErr == nil && !st.IsDir() && !seenNonLean[absP] {
			seenNonLean[absP] = true
			ch.dirtyNonLean = append(ch.dirtyNonLean, absP)
		}
	}

	entries := bytes.Split(out, []byte{0})
	for i := 0; i < len(entries); i++ {
		e := entries[i]
		if len(e) < 4 {
			continue
		}
		x, y := e[0], e[1]
		relPath := string(e[3:])
		isRenameOrCopy := x == 'R' || x == 'C' || y == 'R' || y == 'C'
		isDeleted := x == 'D' || y == 'D'
		recordPath(relPath, isDeleted)
		if isRenameOrCopy && i+1 < len(entries) {
			i++
			oldPath := string(entries[i])
			if x == 'R' || y == 'R' {
				recordPath(oldPath, true)
			}
		}
	}
	return ch, nil
}

func isWorkspaceWideTriggerFile(layout *ProjectLayout, absP string) bool {
	base := filepath.Base(absP)
	switch base {
	case "lean-toolchain", "lakefile.lean", "lakefile.toml", "lake-manifest.json":
		return true
	}
	if len(layout.ExternLibs) > 0 {
		switch strings.ToLower(filepath.Ext(absP)) {
		case ".c", ".cpp", ".cc", ".cxx", ".h", ".hpp", ".hh", ".s", ".o", ".a", ".so", ".dylib", ".dll":
			return true
		}
	}
	return false
}

func promoteConfigAssetAndDeletedTargets(
	layout *ProjectLayout,
	baseWD string,
	changes gitWorkspaceChanges,
	addFile func(string),
) error {
	rootDir := layout.ProjectRoot
	if rootDir == "" {
		rootDir = baseWD
	}
	for _, absP := range changes.dirtyNonLean {
		if isWorkspaceWideTriggerFile(layout, absP) {
			files, err := EnumerateWorkspaceLeanFiles(layout, baseWD, false)
			if err != nil {
				return err
			}
			for _, f := range files {
				addFile(f)
			}
			return nil
		}
	}

	deletedMods := make(map[string]bool, len(changes.deletedLean))
	for _, delAbs := range changes.deletedLean {
		if rootDir != "" {
			if rel, rErr := filepath.Rel(rootDir, delAbs); rErr == nil && !IsCleanSubpath(rel) {
				continue
			}
		}
		if mod, _ := MapFileToModule(layout, delAbs); mod != "" {
			deletedMods[mod] = true
		}
	}

	dirtyNonLeanAbs := make(map[string]bool, len(changes.dirtyNonLean)*2)
	dirtyNonLeanKeys := make(map[string]bool, len(changes.dirtyNonLean)*2)
	for _, absP := range changes.dirtyNonLean {
		cleanAbs := filepath.Clean(absP)
		dirtyNonLeanAbs[cleanAbs] = true
		dirtyNonLeanKeys[trackedAssetKey(rootDir, cleanAbs, cleanAbs)] = true
		if canon, cErr := toolchain.CanonicalPathAllowMissingTail(cleanAbs); cErr == nil && canon != cleanAbs {
			dirtyNonLeanAbs[canon] = true
			dirtyNonLeanKeys[trackedAssetKey(rootDir, canon, canon)] = true
		}
	}
	matchesDirtyNonLean := func(resolved, rawKey string) bool {
		cleanRes := filepath.Clean(resolved)
		if dirtyNonLeanAbs[cleanRes] || dirtyNonLeanKeys[rawKey] {
			return true
		}
		if canon, cErr := toolchain.CanonicalPathAllowMissingTail(cleanRes); cErr == nil && canon != cleanRes {
			return dirtyNonLeanAbs[canon] || dirtyNonLeanKeys[trackedAssetKey(rootDir, canon, rawKey)]
		}
		return false
	}

	wsFiles, err := EnumerateWorkspaceLeanFiles(layout, baseWD, false)
	if err != nil {
		return err
	}
	for _, f := range wsFiles {
		cleanF := filepath.Clean(f)
		src, rErr := os.ReadFile(cleanF)
		if rErr != nil {
			continue
		}
		promoted := false
		if len(deletedMods) > 0 {
			if hdr, hErr := leanlex.ScanHeader(src); hErr == nil {
				for _, imp := range hdr.Imports {
					if deletedMods[imp.Module] {
						addFile(cleanF)
						promoted = true
						break
					}
				}
			}
		}
		if promoted || len(changes.dirtyNonLean) == 0 {
			continue
		}
		for _, rawRel := range leanlex.AnalyzeSource(src).LiteralIncludePaths {
			resolved := resolveTrackedAssetPath(rootDir, cleanF, rawRel)
			key := trackedAssetKey(rootDir, resolved, rawRel)
			if matchesDirtyNonLean(resolved, key) {
				addFile(cleanF)
				promoted = true
				break
			}
		}
		if promoted {
			continue
		}
		setupSpec := layout.SetupSpecForFile(cleanF)
		for _, binList := range [][]string{setupSpec.Dynlibs, setupSpec.Plugins} {
			for _, binPath := range binList {
				resolved := ResolveProjectBinaryPath(rootDir, binPath)
				key := trackedAssetKey(rootDir, resolved, binPath)
				if matchesDirtyNonLean(resolved, key) {
					addFile(cleanF)
					promoted = true
					break
				}
			}
			if promoted {
				break
			}
		}
	}
	return nil
}
