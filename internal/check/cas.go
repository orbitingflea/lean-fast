package check

import (
	"os"
	"path/filepath"
	"sort"
	"strings"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/workspace"
)

func moduleCASRelDir(casKey string) string {
	return casKey[:2] + "/" + casKey
}

func relocateOverlayPath(oldLib, newLib, p string) string {
	cleanOld := filepath.Clean(oldLib)
	cleanP := filepath.Clean(p)
	rel, err := filepath.Rel(cleanOld, cleanP)
	if err != nil || !workspace.IsCleanSubpath(rel) {
		return p
	}
	return filepath.Join(filepath.Clean(newLib), rel)
}

func relocateOverlayPaths(oldLib, newLib string, paths []string) []string {
	if len(paths) == 0 {
		return nil
	}
	out := make([]string, len(paths))
	for i, p := range paths {
		out[i] = relocateOverlayPath(oldLib, newLib, p)
	}
	return out
}

func relocateResolvedArtifact(oldLib, newLib string, art workspace.ResolvedModuleArtifact) workspace.ResolvedModuleArtifact {
	out := art
	if out.BaseOleanPath != "" {
		out.BaseOleanPath = relocateOverlayPath(oldLib, newLib, out.BaseOleanPath)
	}
	out.OleanParts = relocateOverlayPaths(oldLib, newLib, out.OleanParts)
	out.IRParts = relocateOverlayPaths(oldLib, newLib, out.IRParts)
	return out
}

func cleanupEmittedArtifacts(oleanParts, irParts []string) {
	for _, p := range oleanParts {
		if s := strings.TrimSpace(p); s != "" {
			_ = os.Remove(s)
		}
	}
	for _, p := range irParts {
		if s := strings.TrimSpace(p); s != "" {
			_ = os.Remove(s)
		}
	}
}

func projectDisplayRoot(layout *workspace.ProjectLayout, canonProj string) string {
	if layout != nil && layout.ProjectRoot != "" {
		return layout.ProjectRoot
	}
	return canonProj
}

// displayRoot caches the canonicalized project root so formatting file paths
// across modules and diagnostics avoids repeated EvalSymlinks syscalls.
type displayRoot struct {
	root      string
	canonRoot string
}

func resolveDisplayRoot(layout *workspace.ProjectLayout, canonProj string) displayRoot {
	root := projectDisplayRoot(layout, canonProj)
	canonRoot := root
	if root != "" {
		if resolved, err := filepath.EvalSymlinks(root); err == nil {
			canonRoot = filepath.Clean(resolved)
		}
	}
	return displayRoot{root: root, canonRoot: canonRoot}
}

func (dr displayRoot) filePath(absFile string) string {
	if absFile == "" {
		return ""
	}
	if absFile[0] == '<' {
		return absFile
	}
	clean := filepath.Clean(absFile)
	if dr.root != "" && filepath.IsAbs(clean) {
		if rel, ok := relativeUnderProject(dr.root, dr.canonRoot, clean); ok {
			return filepath.ToSlash(rel)
		}
	}
	return clean
}

func displayFilePath(layout *workspace.ProjectLayout, canonProj, absFile string) string {
	if absFile == "" {
		return ""
	}
	if absFile[0] == '<' {
		return absFile
	}
	return resolveDisplayRoot(layout, canonProj).filePath(absFile)
}

func mapWorkerSeverity(raw string) abstract.Severity {
	switch strings.ToLower(strings.TrimSpace(raw)) {
	case "error":
		return abstract.SeverityError
	case "warning", "warn":
		return abstract.SeverityWarning
	default:
		return abstract.SeverityInfo
	}
}

func cachedSeverityString(s abstract.Severity) string {
	switch s {
	case abstract.SeverityError:
		return "error"
	case abstract.SeverityWarning:
		return "warning"
	default:
		return "info"
	}
}

func normalizeWorkerDiags(layout *workspace.ProjectLayout, canonProj, modAbsFile string, raw []workerDiagJSON) ([]abstract.Diagnostic, int) {
	if len(raw) == 0 {
		return nil, 0
	}
	return normalizeWorkerDiagsWithRoot(resolveDisplayRoot(layout, canonProj), modAbsFile, raw)
}

func normalizeWorkerDiagsWithRoot(dr displayRoot, modAbsFile string, raw []workerDiagJSON) ([]abstract.Diagnostic, int) {
	if len(raw) == 0 {
		return nil, 0
	}
	out := make([]abstract.Diagnostic, len(raw))
	warnCount := 0
	var modDispFile string
	modDispResolved := false
	for i, d := range raw {
		file := d.File
		if file == "" {
			if !modDispResolved {
				modDispFile = dr.filePath(modAbsFile)
				modDispResolved = true
			}
			file = modDispFile
		} else if file[0] != '<' && dr.root != "" {
			clean := file
			if !filepath.IsAbs(clean) {
				clean = filepath.Join(dr.root, clean)
			}
			if rel, ok := relativeUnderProject(dr.root, dr.canonRoot, filepath.Clean(clean)); ok {
				file = filepath.ToSlash(rel)
			}
		}
		sev := mapWorkerSeverity(d.Severity)
		if sev == abstract.SeverityWarning {
			warnCount++
		}
		out[i] = abstract.Diagnostic{
			File:     abstract.FilePath(file),
			Line:     d.Line,
			Col:      d.Col,
			Severity: sev,
			IsSorry:  d.IsSorry,
			Message:  d.Message,
		}
	}
	sort.SliceStable(out, func(i, j int) bool {
		if out[i].File != out[j].File {
			return out[i].File < out[j].File
		}
		if out[i].Line != out[j].Line {
			return out[i].Line < out[j].Line
		}
		return out[i].Col < out[j].Col
	})
	return out, warnCount
}

func dehydrateDiagnostics(layout *workspace.ProjectLayout, canonProj, modAbsFile string, diags []abstract.Diagnostic) []workspace.CachedModuleDiag {
	if len(diags) == 0 {
		return nil
	}
	root := projectDisplayRoot(layout, canonProj)
	var srcDirs []string
	if layout != nil {
		srcDirs = layout.SrcDirs
	}
	out := make([]workspace.CachedModuleDiag, len(diags))
	for i, d := range diags {
		out[i] = workspace.CachedModuleDiag{
			RelFile:  workspace.DehydrateCachedDiagFile(string(d.File), modAbsFile, root, srcDirs...),
			Line:     d.Line,
			Col:      d.Col,
			EndLine:  d.Line,
			EndCol:   d.Col,
			Severity: cachedSeverityString(d.Severity),
			IsSorry:  d.IsSorry,
			Message:  d.Message,
		}
	}
	return out
}

func rehydrateDiagnostics(layout *workspace.ProjectLayout, canonProj, modAbsFile string, cached []workspace.CachedModuleDiag) []abstract.Diagnostic {
	if len(cached) == 0 {
		return nil
	}
	return rehydrateDiagnosticsWithRoot(layout, resolveDisplayRoot(layout, canonProj), modAbsFile, cached)
}

func rehydrateDiagnosticsWithRoot(layout *workspace.ProjectLayout, dr displayRoot, modAbsFile string, cached []workspace.CachedModuleDiag) []abstract.Diagnostic {
	if len(cached) == 0 {
		return nil
	}
	var srcDirs []string
	if layout != nil {
		srcDirs = layout.SrcDirs
	}
	out := make([]abstract.Diagnostic, len(cached))
	for i, cd := range cached {
		abs := workspace.RehydrateCachedDiagAbsFile(cd.RelFile, modAbsFile, dr.root, srcDirs...)
		out[i] = abstract.Diagnostic{
			File:     abstract.FilePath(dr.filePath(abs)),
			Line:     cd.Line,
			Col:      cd.Col,
			Severity: mapWorkerSeverity(cd.Severity),
			IsSorry:  cd.IsSorry,
			Message:  cd.Message,
		}
	}
	return out
}

func hasFailureGate(failedWorker bool, diags []abstract.Diagnostic, warnCount, sorryCount int, sorryDecls []string, failOnWarning, denySorry bool) bool {
	if failedWorker {
		return true
	}
	if denySorry && (sorryCount > 0 || len(sorryDecls) > 0) {
		return true
	}
	if failOnWarning && warnCount > 0 {
		return true
	}
	for _, d := range diags {
		if d.Severity == abstract.SeverityError ||
			(failOnWarning && d.Severity == abstract.SeverityWarning) ||
			(denySorry && d.IsSorry) {
			return true
		}
	}
	return false
}

// checkedModule is one module's successful worker response with its
// normalized diagnostics, ready to describe as a CAS or resolved artifact.
type checkedModule struct {
	pm         workspace.PlannedModule
	resp       workerCheckResp
	diags      []abstract.Diagnostic
	warnCount  int
	hasStubbed bool
	layout     *workspace.ProjectLayout
	canonProj  string
}

func (c checkedModule) fastModuleMeta(
	resolved map[string]workspace.ResolvedModuleArtifact,
) workspace.FastModuleMeta {
	pm, resp := c.pm, c.resp
	upstreamExportsDigest, _ := workspace.ComputeUpstreamExportsDigest(pm, resolved)
	var upstreamAxiomsDigest string
	if pm.InspectsAxioms {
		upstreamAxiomsDigest, _ = workspace.ComputeUpstreamAxiomsDigest(pm.TransitiveDeps, resolved)
	}
	return workspace.FastModuleMeta{
		SchemaVersion:         workspace.FastMetaSchemaVersion,
		Module:                pm.Module,
		IsModule:              pm.Header.IsModule,
		HeaderPrelude:         pm.Header.Prelude,
		DirectImports:         pm.Header.Imports,
		HeaderRootStatus:      pm.HeaderRootStatus,
		HeaderRootHash:        pm.HeaderRootHash,
		WroteIR:               pm.NeedsRuntimeIR || pm.NeedsBackendCompile || len(resp.IRParts) > 0,
		SourceHash:            pm.SourceHash.Hex(),
		SemanticOptsHash:      pm.OptsHash.Hex(),
		UpstreamExportsDigest: upstreamExportsDigest,
		OleanExportHash:       resp.OleanExportHash,
		PrivateExportHash:     resp.PrivateExportHash,
		ModuleAutomationHash:  resp.ModuleAutomationHash,
		AxiomDigest:           resp.AxiomDigest,
		UpstreamAxiomsDigest:  upstreamAxiomsDigest,
		Unstubbed:             !c.hasStubbed,
		BackendCompiled:       pm.NeedsBackendCompile,
		HasStubbedTheorems:    c.hasStubbed,
		TrackedAssets:         pm.TrackedAssets,
		TrackedEnvVars:        pm.TrackedEnvVars,
		TrackedInputsDigest:   pm.TrackedInputsDigest,
		OleanParts:            append([]string(nil), resp.OleanParts...),
		IRParts:               append([]string(nil), resp.IRParts...),
		SorryCount:            resp.SorryCount,
		SorryDecls:            append([]string(nil), resp.SorryDecls...),
		WarningCount:          c.warnCount,
		Diagnostics:           dehydrateDiagnostics(c.layout, c.canonProj, pm.AbsFile, c.diags),
	}
}

func (c checkedModule) resolvedArtifact() workspace.ResolvedModuleArtifact {
	pm, resp := c.pm, c.resp
	var baseOlean string
	if len(resp.OleanParts) > 0 {
		baseOlean = resp.OleanParts[0]
	}
	var sourceHash string
	if pm.SourceHash != (workspace.Hash256{}) {
		sourceHash = pm.SourceHash.Hex()
	}
	return workspace.ResolvedModuleArtifact{
		Module:               pm.Module,
		IsModule:             pm.Header.IsModule,
		HeaderRootStatus:     pm.HeaderRootStatus,
		HeaderRootHash:       pm.HeaderRootHash,
		BaseOleanPath:        baseOlean,
		OleanParts:           append([]string(nil), resp.OleanParts...),
		IRParts:              append([]string(nil), resp.IRParts...),
		OleanExportHash:      resp.OleanExportHash,
		PrivateExportHash:    resp.PrivateExportHash,
		ModuleAutomationHash: resp.ModuleAutomationHash,
		AxiomDigest:          resp.AxiomDigest,
		SourceHash:           sourceHash,
		Unstubbed:            !c.hasStubbed,
		BackendCompiled:      pm.NeedsBackendCompile,
		HasStubbedTheorems:   c.hasStubbed,
		SorryCount:           resp.SorryCount,
		SorryDecls:           append([]string(nil), resp.SorryDecls...),
		WarningCount:         c.warnCount,
		Diagnostics:          dehydrateDiagnostics(c.layout, c.canonProj, pm.AbsFile, c.diags),
	}
}

func hasStubbedDep(transDeps []string, resolved map[string]workspace.ResolvedModuleArtifact) bool {
	for _, td := range transDeps {
		if resolved[td].HasStubbedTheorems {
			return true
		}
	}
	return false
}

func exportedUpstreamDepNames(hdr workspace.ParsedHeader, depHeaders map[string]workspace.ParsedHeader) []string {
	seen := make(map[string]bool)
	var visit func(cur workspace.ParsedHeader)
	visit = func(cur workspace.ParsedHeader) {
		for _, imp := range cur.Imports {
			if cur.IsModule && !imp.IsExported {
				continue
			}
			if seen[imp.Module] {
				continue
			}
			subHdr, isLocal := depHeaders[imp.Module]
			if !isLocal {
				continue
			}
			seen[imp.Module] = true
			visit(subHdr)
		}
	}
	visit(hdr)
	out := make([]string, 0, len(seen))
	for m := range seen {
		out = append(out, m)
	}
	sort.Strings(out)
	return out
}

type donorModValidity struct {
	valid          bool
	unstubbedValid bool
}

// preResolvedTracker tracks inductively over direct LocalDeps whether every
// upstream dependency resolved to the exact export/axiom hashes PlanCheck used
// when pre-resolving CAS artifacts.
type preResolvedTracker struct {
	preByMod map[string]*workspace.ResolvedModuleArtifact
	matched  map[string]bool
}

func newPreResolvedTracker(plan *workspace.CheckPlan, totalMods int) *preResolvedTracker {
	t := &preResolvedTracker{
		matched: make(map[string]bool, totalMods),
	}
	if plan == nil {
		return t
	}
	for _, lvl := range plan.Levels {
		for i := range lvl {
			dep := &lvl[i]
			if dep.InitialPlan != workspace.PlanElaborate && dep.PreResolved != nil {
				if t.preByMod == nil {
					t.preByMod = make(map[string]*workspace.ResolvedModuleArtifact, totalMods)
				}
				t.preByMod[dep.Module] = dep.PreResolved
			}
		}
	}
	return t
}

func preResolvedArtHashesMatch(pre *workspace.ResolvedModuleArtifact, got workspace.ResolvedModuleArtifact) bool {
	if pre == nil {
		return false
	}
	return got.OleanExportHash == pre.OleanExportHash &&
		got.PrivateExportHash == pre.PrivateExportHash &&
		got.AxiomDigest == pre.AxiomDigest
}

func (t *preResolvedTracker) record(pm *workspace.PlannedModule, art workspace.ResolvedModuleArtifact) {
	if t == nil || len(t.preByMod) == 0 {
		return
	}
	if !preResolvedArtHashesMatch(t.preByMod[pm.Module], art) {
		t.matched[pm.Module] = false
		return
	}
	deps := pm.LocalDeps
	if len(deps) == 0 && len(pm.TransitiveDeps) > 0 {
		deps = pm.TransitiveDeps
	}
	for _, d := range deps {
		if !t.matched[d] {
			t.matched[pm.Module] = false
			return
		}
	}
	t.matched[pm.Module] = true
}

func (t *preResolvedTracker) depsUnchanged(pm *workspace.PlannedModule, resolved map[string]workspace.ResolvedModuleArtifact) bool {
	if len(pm.TransitiveDeps) == 0 && len(pm.LocalDeps) == 0 {
		return true
	}
	if t == nil || len(t.preByMod) == 0 {
		return false
	}
	if len(pm.LocalDeps) > 0 {
		for _, d := range pm.LocalDeps {
			if !t.matched[d] {
				return false
			}
		}
		return true
	}
	for _, d := range pm.TransitiveDeps {
		got, ok := resolved[d]
		if !ok || !preResolvedArtHashesMatch(t.preByMod[d], got) {
			return false
		}
	}
	return true
}

// donorTracker precomputes donor plan metadata once per CheckPlan and tracks
// transitive donor-link validity inductively over direct LocalDeps as modules
// resolve in topological level order.
type donorTracker struct {
	preByMod      map[string]*workspace.ResolvedModuleArtifact
	donorBuildDir string
	status        map[string]donorModValidity
}

func newDonorTracker(plan *workspace.CheckPlan, totalMods int) *donorTracker {
	t := &donorTracker{
		status: make(map[string]donorModValidity, totalMods),
	}
	if plan == nil {
		return t
	}
	if plan.Layout != nil && plan.Layout.DonorLocalBuildDir != "" {
		t.donorBuildDir = filepath.Clean(string(plan.Layout.DonorLocalBuildDir))
	}
	for _, lvl := range plan.Levels {
		for i := range lvl {
			dep := &lvl[i]
			if dep.InitialPlan == workspace.PlanLinkDonor && dep.PreResolved != nil {
				if t.preByMod == nil {
					t.preByMod = make(map[string]*workspace.ResolvedModuleArtifact, totalMods)
				}
				t.preByMod[dep.Module] = dep.PreResolved
			}
		}
	}
	return t
}

func donorDepSelfValid(
	mod string,
	r workspace.ResolvedModuleArtifact,
	preByMod map[string]*workspace.ResolvedModuleArtifact,
	donorBuildDir string,
) (valid, unstubbed bool) {
	if r.OleanExportHash == "" || r.HasStubbedTheorems {
		return false, false
	}
	var cleanBase string
	if pre, hasPre := preByMod[mod]; hasPre {
		if r.OleanExportHash != pre.OleanExportHash {
			return false, false
		}
		if pre.BaseOleanPath != "" {
			cleanBase = filepath.Clean(r.BaseOleanPath)
			if cleanBase != filepath.Clean(pre.BaseOleanPath) {
				return false, false
			}
		}
	}
	if donorBuildDir != "" {
		if cleanBase == "" {
			cleanBase = filepath.Clean(r.BaseOleanPath)
		}
		wantBase := filepath.Clean(workspace.ModuleArtifactBase(donorBuildDir, mod))
		if cleanBase != wantBase {
			return false, false
		}
	}
	return true, r.Unstubbed
}

func (t *donorTracker) record(pm *workspace.PlannedModule, art workspace.ResolvedModuleArtifact) {
	selfValid, selfUnstubbed := donorDepSelfValid(pm.Module, art, t.preByMod, t.donorBuildDir)
	if !selfValid {
		t.status[pm.Module] = donorModValidity{}
		return
	}
	allValid := true
	allUnstubbed := selfUnstubbed
	deps := pm.LocalDeps
	if len(deps) == 0 && len(pm.TransitiveDeps) > 0 {
		deps = pm.TransitiveDeps
	}
	for _, d := range deps {
		st := t.status[d]
		if !st.valid {
			allValid = false
			allUnstubbed = false
			break
		}
		if !st.unstubbedValid {
			allUnstubbed = false
		}
	}
	t.status[pm.Module] = donorModValidity{
		valid:          allValid,
		unstubbedValid: allValid && allUnstubbed,
	}
}

func donorModuleEligible(
	plan *workspace.CheckPlan,
	pm *workspace.PlannedModule,
	failOnWarning, denySorry, needUnstubbed bool,
) (*workspace.ResolvedModuleArtifact, bool) {
	if pm.InitialPlan != workspace.PlanLinkDonor || pm.PreResolved == nil {
		return nil, false
	}
	if (plan != nil && plan.NoCache) || pm.IsVolatile || pm.NeedsFailClosedNoCache || pm.NeedsExclusiveWorker {
		return nil, false
	}
	art := pm.PreResolved
	if (!art.DonorTraceLoaded && (pm.IsTarget || ((failOnWarning || denySorry) && !art.DonorRemoteCacheLoaded))) ||
		((denySorry || needUnstubbed) && art.DonorMayHaveSilentSorry) ||
		(needUnstubbed && (!art.Unstubbed || art.HasStubbedTheorems)) {
		return nil, false
	}
	if pm.NeedsBackendCompile && !art.BackendCompiled {
		return nil, false
	}
	return art, true
}

func donorMustElaborateWithTracker(
	plan *workspace.CheckPlan,
	pm *workspace.PlannedModule,
	resolved map[string]workspace.ResolvedModuleArtifact,
	tracker *donorTracker,
	failOnWarning, denySorry, needUnstubbed bool,
) (bool, *workspace.ResolvedModuleArtifact) {
	art, ok := donorModuleEligible(plan, pm, failOnWarning, denySorry, needUnstubbed)
	if !ok {
		return true, nil
	}
	if tracker != nil {
		if len(pm.LocalDeps) > 0 {
			for _, d := range pm.LocalDeps {
				st, seen := tracker.status[d]
				if !seen || !st.valid || (needUnstubbed && !st.unstubbedValid) {
					return true, nil
				}
			}
			return false, art
		}
		if len(pm.TransitiveDeps) == 0 {
			return false, art
		}
		for _, d := range pm.TransitiveDeps {
			r, hasRes := resolved[d]
			if !hasRes {
				return true, nil
			}
			valid, unstubbed := donorDepSelfValid(d, r, tracker.preByMod, tracker.donorBuildDir)
			if !valid || (needUnstubbed && !unstubbed) {
				return true, nil
			}
		}
		return false, art
	}
	return donorMustElaborate(plan, pm, resolved, failOnWarning, denySorry, needUnstubbed)
}

func donorMustElaborate(
	plan *workspace.CheckPlan,
	pm *workspace.PlannedModule,
	resolved map[string]workspace.ResolvedModuleArtifact,
	failOnWarning, denySorry, needUnstubbed bool,
) (bool, *workspace.ResolvedModuleArtifact) {
	art, ok := donorModuleEligible(plan, pm, failOnWarning, denySorry, needUnstubbed)
	if !ok {
		return true, nil
	}
	deps := pm.TransitiveDeps
	if len(deps) == 0 && len(pm.LocalDeps) > 0 {
		deps = pm.LocalDeps
	}
	if len(deps) == 0 {
		return false, art
	}
	var preByMod map[string]*workspace.ResolvedModuleArtifact
	if plan != nil && len(pm.TransitiveDeps) > 0 {
		preByMod = make(map[string]*workspace.ResolvedModuleArtifact, len(pm.TransitiveDeps))
		for _, lvl := range plan.Levels {
			for i := range lvl {
				dep := &lvl[i]
				if dep.InitialPlan == workspace.PlanLinkDonor && dep.PreResolved != nil {
					preByMod[dep.Module] = dep.PreResolved
				}
			}
		}
	}
	var donorBuildDir string
	if plan != nil && plan.Layout != nil && plan.Layout.DonorLocalBuildDir != "" {
		donorBuildDir = filepath.Clean(string(plan.Layout.DonorLocalBuildDir))
	}
	for _, d := range deps {
		r, hasRes := resolved[d]
		if !hasRes {
			return true, nil
		}
		valid, unstubbed := donorDepSelfValid(d, r, preByMod, donorBuildDir)
		if !valid || (needUnstubbed && !unstubbed) {
			return true, nil
		}
	}
	return false, art
}

func resolveWorkerBinaryPaths(projectRoot string, paths []string) []string {
	if len(paths) == 0 {
		return nil
	}
	out := make([]string, 0, len(paths))
	for _, p := range paths {
		s := strings.TrimSpace(p)
		if s == "" {
			continue
		}
		out = append(out, workspace.ResolveProjectBinaryPath(projectRoot, s))
	}
	return out
}
