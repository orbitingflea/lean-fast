package workspace

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"os"
	"path/filepath"
	"slices"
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
	WorktreeDir       string
	Targets           []string
	All               bool
	Stdin             *StdinOverlay
	DonorOverride     string
	NoCache           bool
	RequireUnstubbed  bool
	ClientEnv         map[string]string
	EvalHooks         *lakefile.EvalHooks
	DigestCache       fsutil.FileDigestCache
	OleanImportsCache OleanImportsCache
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
	PrintsProofs           bool                         `json:"prints_proofs,omitempty"`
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
	InitialPlan            ModulePlanKind               `json:"initial_plan"`
	PreResolved            *ResolvedModuleArtifact      `json:"pre_resolved,omitempty"`
	PreResolvedCASKey      string                       `json:"pre_resolved_cas_key,omitempty"`
	preResolvedProof       *preResolvedCASProof
	plannedPreResolved     *preResolvedArtHashes
	derivedPrivateExact    bool
	derivedAllPrivate      bool
	derivedIsModule        bool
	derivedLocalLen        int
	derivedTransLen        int
	derivedPrivLen         int
}

type preResolvedArtHashes struct {
	oleanExportHash   string
	privateExportHash string
	axiomDigest       string
}

// PlannedPreResolvedHashes returns the immutable artifact export/axiom hashes
// captured by PlanCheck when pre-resolving pm, or ok=false if pm was not
// pre-resolved by PlanCheck.
func (pm *PlannedModule) PlannedPreResolvedHashes() (oleanExportHash, privateExportHash, axiomDigest string, ok bool) {
	if pm == nil || pm.plannedPreResolved == nil {
		return "", "", "", false
	}
	h := pm.plannedPreResolved
	return h.oleanExportHash, h.privateExportHash, h.axiomDigest, true
}

type preResolvedCASProof struct {
	casKey      string
	cacheRoot   string
	pkgName     string
	module      string
	preResolved *ResolvedModuleArtifact
	tcDigest    Hash256
	sourceHash  Hash256
	optsHash    Hash256
	depsDigest  [32]byte
	isModule    bool
	prelude     bool
	rootStatus  HeaderRootStatus
	rootHash    string
	trackedDig  string
	inspectsAx  bool
	needsIR     bool
	needsBack   bool
	reqUnstub   bool
}

func preResolvedDepsDigest(pm *PlannedModule) [32]byte {
	fw := fsutil.AcquireFramedSHA256()
	defer fw.Release()

	fw.WriteFramedInt(len(pm.Header.Imports))
	for _, imp := range pm.Header.Imports {
		fw.WriteFramedString(imp.Module)
		var flags byte
		if imp.ImportAll {
			flags |= 1
		}
		if imp.IsExported {
			flags |= 2
		}
		if imp.IsMeta {
			flags |= 4
		}
		fw.WriteRawByte(flags)
	}
	fw.WriteFramedInt(len(pm.TransitiveDeps))
	matchedPriv := 0
	sortedUnique := true
	for i, d := range pm.TransitiveDeps {
		if i > 0 && d <= pm.TransitiveDeps[i-1] {
			sortedUnique = false
		}
		fw.WriteFramedString(d)
		if pm.PrivateExportDeps[d] {
			fw.WriteRawByte(1)
			matchedPriv++
		} else {
			fw.WriteRawByte(0)
		}
	}
	truePriv := 0
	for _, v := range pm.PrivateExportDeps {
		if v {
			truePriv++
		}
	}
	if !sortedUnique || truePriv != matchedPriv {
		inTrans := make(map[string]struct{}, len(pm.TransitiveDeps))
		for _, d := range pm.TransitiveDeps {
			inTrans[d] = struct{}{}
		}
		var extras []string
		for d, v := range pm.PrivateExportDeps {
			if v {
				if _, ok := inTrans[d]; !ok {
					extras = append(extras, d)
				}
			}
		}
		sort.Strings(extras)
		fw.WriteFramedInt(len(extras))
		for _, d := range extras {
			fw.WriteFramedString(d)
		}
	} else {
		fw.WriteFramedInt(0)
	}
	return fw.Sum256()
}

// PreResolvedCASKeyTrusted reports whether pm.PreResolvedCASKey was verified by
// PlanCheck for the same cache root, package name, toolchain, and module inputs.
func (pm *PlannedModule) PreResolvedCASKeyTrusted(cacheRoot, pkgName string, tcDigest Hash256) bool {
	if pm == nil || pm.preResolvedProof == nil || pm.InitialPlan != PlanSkipOverlay || pm.PreResolved == nil || len(pm.PreResolvedCASKey) < 2 {
		return false
	}
	p := pm.preResolvedProof
	h := pm.plannedPreResolved
	return h != nil &&
		pm.PreResolvedCASKey == p.casKey &&
		filepath.Clean(cacheRoot) == p.cacheRoot &&
		pkgName == p.pkgName &&
		pm.Module == p.module &&
		pm.PreResolved == p.preResolved &&
		pm.PreResolved.OleanExportHash == h.oleanExportHash &&
		pm.PreResolved.PrivateExportHash == h.privateExportHash &&
		pm.PreResolved.AxiomDigest == h.axiomDigest &&
		tcDigest == p.tcDigest &&
		pm.SourceHash == p.sourceHash &&
		pm.OptsHash == p.optsHash &&
		pm.Header.IsModule == p.isModule &&
		pm.Header.Prelude == p.prelude &&
		pm.HeaderRootStatus == p.rootStatus &&
		pm.HeaderRootHash == p.rootHash &&
		pm.TrackedInputsDigest == p.trackedDig &&
		pm.InspectsAxioms == p.inspectsAx &&
		pm.NeedsRuntimeIR == p.needsIR &&
		pm.NeedsBackendCompile == p.needsBack &&
		pm.RequireUnstubbed == p.reqUnstub &&
		preResolvedDepsDigest(pm) == p.depsDigest
}

// CheckPlan is the topologically leveled module check plan produced by PlanCheck.
type CheckPlan struct {
	Layout  *ProjectLayout
	Levels  [][]PlannedModule
	NoCache bool
	All     bool
}

type discoveredTarget struct {
	mod        string
	absFile    string
	srcDir     string
	inMemBytes []byte
	volatile   bool
}

// PlanCheck discovers the project, builds the transitive local module DAG, propagates IR/ambient/axiom
// constraints, and classifies each module as PlanElaborate, PlanSkipOverlay, or PlanLinkDonor.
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
		Layout:  layout,
		NoCache: in.NoCache,
		All:     in.All,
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
	propagateAmbientTaint(nodes, levelNames, in.RequireUnstubbed)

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
		PrintsProofs:           an.PrintsProofs,
		NeedsFailClosedNoCache: an.NeedsDirectNoCache(),
		NeedsExclusiveWorker:   an.ExecutesAmbientIO(),
		HasAnalysis:            true,
		Analysis:               an,
		TrackedAssets:          trackedAssets,
		TrackedEnvVars:         trackedEnv,
		HasDynamicEnv:          hasDynEnv,
		TrackedInputsDigest:    trackedDigest,
		InitialPlan:            PlanElaborate,
	}, nil
}

func computeModuleKeys(
	layout *ProjectLayout,
	nodes map[string]*PlannedModule,
	levelNames [][]string,
	extCache *externalImportCache,
) (map[string]time.Time, error) {
	extMaxMTime, err := extCache.computePlanExternalDigests(layout.Toolchain, nodes, levelNames)
	if err != nil {
		return nil, err
	}
	var (
		hasLastOpts bool
		lastOpts    []LeanOption
		lastExtDig  Hash256
		lastOHash   Hash256
	)
	for _, names := range levelNames {
		for _, mod := range names {
			pm := nodes[mod]
			if hasLastOpts && pm.ExternalEnvDigest == lastExtDig && slices.Equal(pm.SemanticOpts, lastOpts) {
				pm.OptsHash = lastOHash
				continue
			}
			oHash, oErr := lakefile.SemanticOptionsHash(pm.SemanticOpts, pm.ExternalEnvDigest)
			if oErr != nil {
				return nil, fmt.Errorf("%s: %w", pm.AbsFile, oErr)
			}
			pm.OptsHash = oHash
			hasLastOpts = true
			lastOpts = pm.SemanticOpts
			lastExtDig = pm.ExternalEnvDigest
			lastOHash = oHash
		}
	}
	return extMaxMTime, nil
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
		if art, matchedKey, ok := MatchCASArtifact(layout.CacheRoot, layout.Toolchain.Digest, layout.PackageName, *pm, resolved, ""); ok {
			pm.InitialPlan = PlanSkipOverlay
			pm.PreResolved = &art
			pm.PreResolvedCASKey = matchedKey
			pm.plannedPreResolved = &preResolvedArtHashes{
				oleanExportHash:   art.OleanExportHash,
				privateExportHash: art.PrivateExportHash,
				axiomDigest:       art.AxiomDigest,
			}
			pm.preResolvedProof = &preResolvedCASProof{
				casKey:      matchedKey,
				cacheRoot:   filepath.Clean(layout.CacheRoot),
				pkgName:     layout.PackageName,
				module:      pm.Module,
				preResolved: pm.PreResolved,
				tcDigest:    layout.Toolchain.Digest,
				sourceHash:  pm.SourceHash,
				optsHash:    pm.OptsHash,
				depsDigest:  preResolvedDepsDigest(pm),
				isModule:    pm.Header.IsModule,
				prelude:     pm.Header.Prelude,
				rootStatus:  pm.HeaderRootStatus,
				rootHash:    pm.HeaderRootHash,
				trackedDig:  pm.TrackedInputsDigest,
				inspectsAx:  pm.InspectsAxioms,
				needsIR:     pm.NeedsRuntimeIR,
				needsBack:   pm.NeedsBackendCompile,
				reqUnstub:   pm.RequireUnstubbed,
			}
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
	var donorSourceHash string
	if pm.SourceHash != (Hash256{}) {
		donorSourceHash = pm.SourceHash.Hex()
	}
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
		SourceHash:              donorSourceHash,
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
	pm.plannedPreResolved = &preResolvedArtHashes{
		oleanExportHash:   art.OleanExportHash,
		privateExportHash: art.PrivateExportHash,
		axiomDigest:       art.AxiomDigest,
	}
	resolved[pm.Module] = art
	donorMTime[pm.Module] = maxPartMTime
}

func donorPartFreshMTime(partPath string, st os.FileInfo) time.Time {
	mtime := st.ModTime()
	if hSt, err := os.Stat(partPath + ".hash"); err == nil && !hSt.IsDir() && hSt.Size() > 0 && hSt.ModTime().After(mtime) {
		return hSt.ModTime()
	}
	return mtime
}

func checkDonorFreshParts(baseOlean string, isModule, wantIR bool, srcStat os.FileInfo, minFreshMTime time.Time) ([]string, []string, time.Time, bool) {
	oParts, iParts, ok := checkModuleDiskParts(baseOlean, isModule, wantIR)
	if !ok {
		return nil, nil, time.Time{}, false
	}
	srcTime := srcStat.ModTime()
	maxPartTime := srcTime
	if minFreshMTime.After(maxPartTime) {
		maxPartTime = minFreshMTime
	}
	for _, group := range [2][]string{oParts, iParts} {
		for _, p := range group {
			st, err := os.Stat(p)
			if err != nil {
				return nil, nil, time.Time{}, false
			}
			partTime := donorPartFreshMTime(p, st)
			if partTime.Before(srcTime) {
				return nil, nil, time.Time{}, false
			}
			if !minFreshMTime.IsZero() && partTime.Before(minFreshMTime) {
				return nil, nil, time.Time{}, false
			}
			if partTime.After(maxPartTime) {
				maxPartTime = partTime
			}
		}
	}
	return oParts, iParts, maxPartTime, true
}

func hashDonorExportedOlean(pm *PlannedModule, oParts, iParts []string, resolved map[string]ResolvedModuleArtifact) (string, string, error) {
	h := fsutil.AcquireFramedSHA256()
	defer h.Release()

	h.WriteFramedString("LFDONOREXP2")
	h.WriteFramedString(pm.Module)
	if pm.Header.IsModule {
		h.WriteRawByte(1)
	} else {
		h.WriteRawByte(0)
	}
	h.WriteRawByte(byte(pm.HeaderRootStatus))
	h.WriteFramedString(pm.HeaderRootHash)
	h.WriteFramed(pm.OptsHash[:])

	hashParts := func(tag byte, parts []string) error {
		h.WriteRawByte(tag)
		h.WriteFramedInt(len(parts))
		for _, p := range parts {
			st, err := os.Stat(p)
			if err != nil {
				return err
			}
			h.WriteFramedString(p)
			h.WriteStatStamp(st)
		}
		return nil
	}
	if err := hashParts('O', oParts); err != nil {
		return "", "", err
	}
	if err := hashParts('I', iParts); err != nil {
		return "", "", err
	}
	for _, td := range pm.TransitiveDeps {
		h.WriteFramedString(td)
		h.WriteFramedString(EffectiveUpstreamExportHash(pm, td, resolved[td]))
	}
	exp := h.SumHex()
	var autoBuf [len("LFDONORAUTO2:") + 64]byte
	copy(autoBuf[:], "LFDONORAUTO2:")
	copy(autoBuf[len("LFDONORAUTO2:"):], exp)
	ah := sha256.Sum256(autoBuf[:])
	return exp, hex.EncodeToString(ah[:]), nil
}
