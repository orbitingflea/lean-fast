package check

import (
	"encoding/json"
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

// mergeStagedOverlay renames staged module artifacts into targetOverlayLib,
// publishing the .fastmeta descriptor last so concurrent readers scanning
// .fastmeta never observe partial or missing .olean/.ir files.
func mergeStagedOverlay(stageLib, targetLib string, mod string, oleanParts, irParts []string) error {
	base := workspace.ModuleArtifactBase(targetLib, mod)
	if err := os.MkdirAll(filepath.Dir(base), 0o700); err != nil {
		return err
	}
	moveOne := func(src string) error {
		cleanSrc := filepath.Clean(strings.TrimSpace(src))
		if cleanSrc == "" {
			return nil
		}
		dst := relocateOverlayPath(stageLib, targetLib, cleanSrc)
		if dst == cleanSrc {
			return nil
		}
		if err := os.MkdirAll(filepath.Dir(dst), 0o700); err != nil {
			return err
		}
		return os.Rename(cleanSrc, dst)
	}
	for _, p := range oleanParts {
		if err := moveOne(p); err != nil {
			return err
		}
	}
	for _, p := range irParts {
		if err := moveOne(p); err != nil {
			return err
		}
	}
	stageMeta := workspace.ModuleMetaPath(workspace.OverlayLibDir(stageLib), mod)
	targetMeta := workspace.ModuleMetaPath(workspace.OverlayLibDir(targetLib), mod)
	return os.Rename(stageMeta, targetMeta)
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

func displayFilePath(layout *workspace.ProjectLayout, canonProj, absFile string) string {
	if absFile == "" {
		return ""
	}
	if absFile[0] == '<' {
		return absFile
	}
	root := projectDisplayRoot(layout, canonProj)
	clean := filepath.Clean(absFile)
	if root != "" && filepath.IsAbs(clean) {
		canonRoot := root
		if resolved, err := filepath.EvalSymlinks(root); err == nil {
			canonRoot = filepath.Clean(resolved)
		}
		if rel, ok := relativeUnderProject(root, canonRoot, clean); ok {
			return filepath.ToSlash(rel)
		}
	}
	return clean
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
	root := projectDisplayRoot(layout, canonProj)
	canonRoot := root
	if root != "" {
		if resolved, err := filepath.EvalSymlinks(root); err == nil {
			canonRoot = filepath.Clean(resolved)
		}
	}
	out := make([]abstract.Diagnostic, len(raw))
	warnCount := 0
	for i, d := range raw {
		file := d.File
		if file == "" {
			file = displayFilePath(layout, canonProj, modAbsFile)
		} else if file[0] != '<' && root != "" {
			clean := file
			if !filepath.IsAbs(clean) {
				clean = filepath.Join(root, clean)
			}
			if rel, ok := relativeUnderProject(root, canonRoot, filepath.Clean(clean)); ok {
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
	root := projectDisplayRoot(layout, canonProj)
	var srcDirs []string
	if layout != nil {
		srcDirs = layout.SrcDirs
	}
	out := make([]abstract.Diagnostic, len(cached))
	for i, cd := range cached {
		abs := workspace.RehydrateCachedDiagAbsFile(cd.RelFile, modAbsFile, root, srcDirs...)
		out[i] = abstract.Diagnostic{
			File:     abstract.FilePath(displayFilePath(layout, canonProj, abs)),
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
	upstreamExp map[string]string,
	resolved map[string]workspace.ResolvedModuleArtifact,
) workspace.FastModuleMeta {
	pm, resp := c.pm, c.resp
	return workspace.FastModuleMeta{
		SchemaVersion:        workspace.FastMetaSchemaVersion,
		Module:               pm.Module,
		IsModule:             pm.Header.IsModule,
		HeaderPrelude:        pm.Header.Prelude,
		DirectImports:        pm.Header.Imports,
		HeaderRootStatus:     pm.HeaderRootStatus,
		HeaderRootHash:       pm.HeaderRootHash,
		WroteIR:              pm.NeedsRuntimeIR || len(resp.IRParts) > 0,
		SourceHash:           pm.SourceHash.Hex(),
		SemanticOptsHash:     pm.OptsHash.Hex(),
		UpstreamExportHashes: upstreamExp,
		OleanExportHash:      resp.OleanExportHash,
		PrivateExportHash:    resp.PrivateExportHash,
		ModuleAutomationHash: resp.ModuleAutomationHash,
		AxiomDigest:          resp.AxiomDigest,
		UpstreamAxiomDigests: workspace.BuildUpstreamAxiomDigests(pm.TransitiveDeps, resolved),
		DetectedExclusive:    resp.DetectedExclusive,
		Notices:              append([]string(nil), resp.Notices...),
		Unstubbed:            !c.hasStubbed,
		BackendCompiled:      pm.NeedsBackendCompile,
		HasStubbedTheorems:   c.hasStubbed,
		StubbedAuxTracked:    c.hasStubbed,
		StubbedAuxDecls:      append([]json.RawMessage(nil), resp.StubbedAuxDecls...),
		TrackedAssets:        pm.TrackedAssets,
		TrackedEnvVars:       pm.TrackedEnvVars,
		TrackedInputsDigest:  pm.TrackedInputsDigest,
		OleanParts:           append([]string(nil), resp.OleanParts...),
		IRParts:              append([]string(nil), resp.IRParts...),
		SorryCount:           resp.SorryCount,
		SorryDecls:           append([]string(nil), resp.SorryDecls...),
		WarningCount:         c.warnCount,
		Diagnostics:          dehydrateDiagnostics(c.layout, c.canonProj, pm.AbsFile, c.diags),
	}
}

func (c checkedModule) resolvedArtifact() workspace.ResolvedModuleArtifact {
	pm, resp := c.pm, c.resp
	var baseOlean string
	if len(resp.OleanParts) > 0 {
		baseOlean = resp.OleanParts[0]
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
		DetectedExclusive:    resp.DetectedExclusive,
		Notices:              append([]string(nil), resp.Notices...),
		Unstubbed:            !c.hasStubbed,
		BackendCompiled:      pm.NeedsBackendCompile,
		HasStubbedTheorems:   c.hasStubbed,
		StubbedAuxTracked:    c.hasStubbed,
		StubbedAuxDecls:      append([]json.RawMessage(nil), resp.StubbedAuxDecls...),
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

func donorMustElaborate(
	plan *workspace.CheckPlan,
	pm *workspace.PlannedModule,
	resolved map[string]workspace.ResolvedModuleArtifact,
	failOnWarning, denySorry, needUnstubbed bool,
) (bool, *workspace.ResolvedModuleArtifact) {
	if pm.InitialPlan != workspace.PlanLinkDonor || pm.PreResolved == nil {
		return true, nil
	}
	if plan.NoCache || pm.IsVolatile || pm.NeedsFailClosedNoCache || pm.NeedsExclusiveWorker {
		return true, nil
	}
	art := *pm.PreResolved
	if (!art.DonorTraceLoaded && (pm.IsTarget || ((failOnWarning || denySorry) && !art.DonorRemoteCacheLoaded))) ||
		((denySorry || needUnstubbed) && art.DonorMayHaveSilentSorry) ||
		(needUnstubbed && (!art.Unstubbed || art.HasStubbedTheorems)) {
		return true, nil
	}
	if pm.NeedsBackendCompile && !art.BackendCompiled {
		return true, nil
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
	if plan != nil && plan.Layout != nil {
		donorBuildDir = string(plan.Layout.DonorLocalBuildDir)
	}
	deps := pm.TransitiveDeps
	if len(deps) == 0 && len(pm.LocalDeps) > 0 {
		deps = pm.LocalDeps
	}
	for _, d := range deps {
		r, ok := resolved[d]
		if !ok || r.OleanExportHash == "" || r.HasStubbedTheorems || (needUnstubbed && !r.Unstubbed) {
			return true, nil
		}
		if pre, hasPre := preByMod[d]; hasPre {
			if r.OleanExportHash != pre.OleanExportHash {
				return true, nil
			}
			if pre.BaseOleanPath != "" && filepath.Clean(r.BaseOleanPath) != filepath.Clean(pre.BaseOleanPath) {
				return true, nil
			}
		}
		if donorBuildDir != "" {
			wantBase := filepath.Clean(workspace.ModuleArtifactBase(donorBuildDir, d))
			if filepath.Clean(r.BaseOleanPath) != wantBase {
				return true, nil
			}
		}
	}
	return false, &art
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
