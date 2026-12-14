package workspace

import (
	"bytes"
	"crypto/sha256"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"time"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/leanlex"
)

// FastMetaSchemaVersion is the current `.fastmeta` JSON schema version.
const FastMetaSchemaVersion = 6

const fastMetaSchemaVersion = FastMetaSchemaVersion

const (
	cachedDiagModSrcPrefix = "@modsrc:"
	cachedDiagSrcDirPrefix = "@srcdir:"
)

// ModuleArtifactBase returns `<libDir>/<mod/path>.olean`.
func ModuleArtifactBase(libDir, mod string) string {
	segs := leanlex.SplitModuleSegments(mod)
	parts := make([]string, 0, 1+len(segs))
	parts = append(parts, libDir)
	parts = append(parts, segs...)
	return filepath.Join(parts...) + ".olean"
}

// ModuleMetaPath returns `<overlayLib>/<mod/path>.fastmeta`.
func ModuleMetaPath(overlayLib OverlayLibDir, mod string) string {
	base := ModuleArtifactBase(string(overlayLib), mod)
	return strings.TrimSuffix(base, ".olean") + ".fastmeta"
}

// CachedModuleDiag stores a diagnostic with worktree-relative file paths for cross-worktree reuse.
type CachedModuleDiag struct {
	RelFile  string `json:"rel_file,omitempty"`
	Line     int    `json:"line"`
	Col      int    `json:"col"`
	EndLine  int    `json:"end_line,omitempty"`
	EndCol   int    `json:"end_col,omitempty"`
	Severity string `json:"severity"`
	IsSorry  bool   `json:"is_sorry,omitempty"`
	Message  string `json:"message"`
}

// countCachedWarnings returns the number of warning diagnostics in diags.
func countCachedWarnings(diags []CachedModuleDiag) int {
	n := 0
	for _, d := range diags {
		if d.Severity == "warning" {
			n++
		}
	}
	return n
}

func longestContainingDir(absTarget string, dirs []string) (string, int, string) {
	bestDir := ""
	bestIdx := -1
	bestRel := ""
	for idx, d := range dirs {
		if strings.TrimSpace(d) == "" {
			continue
		}
		cd := filepath.Clean(d)
		rel, err := filepath.Rel(cd, absTarget)
		if err != nil || !IsCleanSubpath(rel) {
			continue
		}
		if len(cd) > len(bestDir) {
			bestDir = cd
			bestIdx = idx
			bestRel = rel
		}
	}
	return bestDir, bestIdx, bestRel
}

// DehydrateCachedDiagFile normalizes diagFile into a worktree-portable relative tag when possible.
func DehydrateCachedDiagFile(diagFile, modAbsFile, projectRoot string, srcDirs ...string) string {
	if diagFile == "" {
		return ""
	}
	cleanMod := filepath.Clean(modAbsFile)
	if filepath.Clean(diagFile) == cleanMod {
		return ""
	}
	absDiag := ""
	if filepath.IsAbs(diagFile) {
		absDiag = filepath.Clean(diagFile)
	} else if projectRoot != "" {
		cand := filepath.Clean(filepath.Join(projectRoot, filepath.FromSlash(diagFile)))
		if cand == cleanMod {
			return ""
		}
		absDiag = cand
	}
	if !filepath.IsAbs(diagFile) {
		for _, sd := range srcDirs {
			if strings.TrimSpace(sd) == "" {
				continue
			}
			if filepath.Clean(filepath.Join(sd, filepath.FromSlash(diagFile))) == cleanMod {
				return ""
			}
		}
	}
	if absDiag == cleanMod && absDiag != "" {
		return ""
	}
	if absDiag != "" {
		if projectRoot != "" {
			if rel, err := filepath.Rel(filepath.Clean(projectRoot), absDiag); err == nil && IsCleanSubpath(rel) {
				return filepath.ToSlash(rel)
			}
		}
		if modSrc, _, _ := longestContainingDir(cleanMod, srcDirs); modSrc != "" {
			if rel, err := filepath.Rel(modSrc, absDiag); err == nil && IsCleanSubpath(rel) {
				return cachedDiagModSrcPrefix + filepath.ToSlash(rel)
			}
		}
		if sd, idx, rel := longestContainingDir(absDiag, srcDirs); sd != "" {
			return fmt.Sprintf("%s%d:%s", cachedDiagSrcDirPrefix, idx, filepath.ToSlash(rel))
		}
	}
	if filepath.IsAbs(diagFile) {
		return filepath.Clean(diagFile)
	}
	return filepath.ToSlash(diagFile)
}

// RehydrateCachedDiagAbsFile expands a portable relFile tag back into an absolute path in projectRoot.
func RehydrateCachedDiagAbsFile(relFile, modAbsFile, projectRoot string, srcDirs ...string) string {
	if relFile == "" {
		return modAbsFile
	}
	cleanMod := filepath.Clean(modAbsFile)
	if strings.HasPrefix(relFile, cachedDiagModSrcPrefix) {
		sub := filepath.FromSlash(strings.TrimPrefix(relFile, cachedDiagModSrcPrefix))
		if modSrc, _, _ := longestContainingDir(cleanMod, srcDirs); modSrc != "" {
			return filepath.Join(modSrc, sub)
		}
		return filepath.Join(filepath.Dir(cleanMod), sub)
	}
	if strings.HasPrefix(relFile, cachedDiagSrcDirPrefix) {
		rest := strings.TrimPrefix(relFile, cachedDiagSrcDirPrefix)
		if colon := strings.IndexByte(rest, ':'); colon > 0 {
			if idx, err := strconv.Atoi(rest[:colon]); err == nil && idx >= 0 && idx < len(srcDirs) && strings.TrimSpace(srcDirs[idx]) != "" {
				return filepath.Join(filepath.Clean(srcDirs[idx]), filepath.FromSlash(rest[colon+1:]))
			}
		}
	}
	if filepath.IsAbs(relFile) {
		return relFile
	}
	if projectRoot != "" {
		cand := filepath.Join(projectRoot, filepath.FromSlash(relFile))
		if len(srcDirs) > 0 {
			if _, err := os.Stat(cand); err != nil {
				if modSrc, _, _ := longestContainingDir(cleanMod, srcDirs); modSrc != "" {
					alt := filepath.Join(modSrc, filepath.FromSlash(relFile))
					if st, aErr := os.Stat(alt); aErr == nil && !st.IsDir() {
						return alt
					}
				}
			}
		}
		return cand
	}
	return modAbsFile
}

// TrackedAssetStamp records file size and content digest for an included asset or native binary.
type TrackedAssetStamp struct {
	ModTimeUnixNano int64  `json:"mtime_ns"`
	Size            int64  `json:"size"`
	SHA256          string `json:"sha256"`
}

// FastModuleMeta stores CAS verification metadata next to `.olean*` / `.ir*` artifacts.
type FastModuleMeta struct {
	SchemaVersion        int                          `json:"v"`
	Module               string                       `json:"module"`
	IsModule             bool                         `json:"is_module"`
	HeaderPrelude        bool                         `json:"header_prelude,omitempty"`
	DirectImports        []ImportSpec                 `json:"direct_imports,omitempty"`
	HeaderRootStatus     HeaderRootStatus             `json:"header_root_status"`
	HeaderRootHash       string                       `json:"header_root_hash,omitempty"`
	WroteIR              bool                         `json:"wrote_ir"`
	SourceHash           string                       `json:"source_hash"`
	SemanticOptsHash     string                       `json:"opts_hash"`
	UpstreamExportHashes map[string]string            `json:"upstream_export_hashes,omitempty"`
	OleanExportHash      string                       `json:"olean_export_hash"`
	PrivateExportHash    string                       `json:"private_export_hash,omitempty"`
	ModuleAutomationHash string                       `json:"module_automation_hash"`
	AxiomDigest          string                       `json:"axiom_digest,omitempty"`
	UpstreamAxiomDigests map[string]string            `json:"upstream_axiom_digests,omitempty"`
	DetectedExclusive    bool                         `json:"detected_exclusive,omitempty"`
	Notices              []string                     `json:"notices,omitempty"`
	Unstubbed            bool                         `json:"unstubbed,omitempty"`
	BackendCompiled      bool                         `json:"backend_compiled,omitempty"`
	TrackedAssets        map[string]TrackedAssetStamp `json:"tracked_assets,omitempty"`
	TrackedEnvVars       map[string]string            `json:"tracked_env_vars,omitempty"`
	TrackedInputsDigest  string                       `json:"tracked_inputs_digest,omitempty"`
	OleanParts           []string                     `json:"olean_parts"`
	IRParts              []string                     `json:"ir_parts,omitempty"`
	HasStubbedTheorems   bool                         `json:"has_stubbed_theorems,omitempty"`
	StubbedAuxTracked    bool                         `json:"stubbed_own_aux_tracked,omitempty"`
	StubbedAuxDecls      []json.RawMessage            `json:"stubbed_aux_decls,omitempty"`
	SorryCount           int                          `json:"sorry_count"`
	SorryDecls           []string                     `json:"sorry_decls,omitempty"`
	WarningCount         int                          `json:"warning_count,omitempty"`
	Diagnostics          []CachedModuleDiag           `json:"diagnostics,omitempty"`
}

// loadFastModuleMeta reads and validates a `.fastmeta` JSON descriptor.
func loadFastModuleMeta(overlayLib OverlayLibDir, mod string) (*FastModuleMeta, error) {
	data, err := os.ReadFile(ModuleMetaPath(overlayLib, mod))
	if err != nil {
		return nil, err
	}
	var m FastModuleMeta
	if err := json.Unmarshal(data, &m); err != nil {
		return nil, err
	}
	if m.SchemaVersion != fastMetaSchemaVersion {
		return nil, fmt.Errorf("unsupported fastmeta schema v=%d", m.SchemaVersion)
	}
	if m.HeaderRootStatus > HeaderRootMalformed {
		return nil, fmt.Errorf("invalid header_root_status %d", m.HeaderRootStatus)
	}
	if m.HeaderRootStatus != HeaderRootMalformed && m.HeaderRootHash != "" {
		return nil, fmt.Errorf("unexpected header_root_hash for status %s", m.HeaderRootStatus)
	}
	if got := countCachedWarnings(m.Diagnostics); m.WarningCount != got {
		return nil, fmt.Errorf("fastmeta warning_count=%d mismatches diagnostics=%d", m.WarningCount, got)
	}
	return &m, nil
}

// SaveFastModuleMeta atomically writes a `.fastmeta` JSON descriptor under overlayLib.
func SaveFastModuleMeta(overlayLib OverlayLibDir, m FastModuleMeta) error {
	m.SchemaVersion = fastMetaSchemaVersion
	m.WarningCount = countCachedWarnings(m.Diagnostics)
	return fsutil.WriteJSONAtomic(ModuleMetaPath(overlayLib, m.Module), m)
}

// LocalArtSpec identifies an upstream local module's concrete `.olean*`/`.ir*` files needed by a check.
type LocalArtSpec struct {
	Module             string            `json:"module"`
	OleanParts         []string          `json:"olean_parts"`
	IRParts            []string          `json:"ir_parts"`
	HasStubbedTheorems bool              `json:"has_stubbed_theorems,omitempty"`
	ImportAll          bool              `json:"import_all,omitempty"`
	StubbedAuxDecls    []json.RawMessage `json:"stubbed_aux_decls,omitempty"`
}

// ResolvedModuleArtifact represents a cached, donor-linked, or freshly elaborated module output.
type ResolvedModuleArtifact struct {
	Module                  string             `json:"module"`
	IsModule                bool               `json:"is_module"`
	HeaderRootStatus        HeaderRootStatus   `json:"header_root_status"`
	HeaderRootHash          string             `json:"header_root_hash,omitempty"`
	BaseOleanPath           string             `json:"base_olean_path"`
	OleanParts              []string           `json:"olean_parts"`
	IRParts                 []string           `json:"ir_parts,omitempty"`
	OleanExportHash         string             `json:"olean_export_hash"`
	PrivateExportHash       string             `json:"private_export_hash,omitempty"`
	ModuleAutomationHash    string             `json:"module_automation_hash"`
	AxiomDigest             string             `json:"axiom_digest,omitempty"`
	DetectedExclusive       bool               `json:"detected_exclusive,omitempty"`
	Notices                 []string           `json:"notices,omitempty"`
	Unstubbed               bool               `json:"unstubbed,omitempty"`
	BackendCompiled         bool               `json:"backend_compiled,omitempty"`
	HasStubbedTheorems      bool               `json:"has_stubbed_theorems,omitempty"`
	StubbedAuxTracked       bool               `json:"stubbed_own_aux_tracked,omitempty"`
	StubbedAuxDecls         []json.RawMessage  `json:"stubbed_aux_decls,omitempty"`
	DonorTraceLoaded        bool               `json:"donor_trace_loaded,omitempty"`
	DonorRemoteCacheLoaded  bool               `json:"donor_remote_cache_loaded,omitempty"`
	DonorMayHaveSilentSorry bool               `json:"donor_may_have_silent_sorry,omitempty"`
	SorryCount              int                `json:"sorry_count"`
	SorryDecls              []string           `json:"sorry_decls,omitempty"`
	WarningCount            int                `json:"warning_count,omitempty"`
	Diagnostics             []CachedModuleDiag `json:"diagnostics,omitempty"`
}

// effectivePrivateExportHash returns the full/private export hash when present, falling back to
// OleanExportHash for non-module files and legacy test fixtures.
func (r ResolvedModuleArtifact) effectivePrivateExportHash() string {
	if r.PrivateExportHash != "" {
		return r.PrivateExportHash
	}
	return r.OleanExportHash
}

// EffectiveUpstreamExportHash returns the export hash of depMod relevant to consumer pm:
// private/full hash when pm accesses depMod via `import all` or is non-`module`, else public hash.
func EffectiveUpstreamExportHash(pm *PlannedModule, depMod string, art ResolvedModuleArtifact) string {
	if pm != nil && (!pm.Header.IsModule || pm.PrivateExportDeps[depMod]) {
		return art.effectivePrivateExportHash()
	}
	return art.OleanExportHash
}

// importAccessState describes how a root module accesses a transitive dependency under Lean 4.36's
// module visibility rules (`Environment.lean:2489-2609`).
type importAccessState struct {
	visited      bool
	ImportAll    bool
	IsExported   bool
	NeedsData    bool
	needsIRTrans bool
	NeedsIR      bool
}

// computeImportAccess walks rootHeader's transitive local import graph to compute the effective
// visibility (import all, exported, data, and runtime IR requirements) of each local dependency.
func computeImportAccess(
	rootHeader ParsedHeader,
	depHeaders map[string]ParsedHeader,
) map[string]importAccessState {
	states := make(map[string]importAccessState)

	var visit func(imps []ImportSpec, importAll, isExported, needsData, needsIRTrans bool)
	visit = func(imps []ImportSpec, pImportAll, pExported, pNeedsData, pNeedsIRTrans bool) {
		for _, imp := range imps {
			if _, ok := depHeaders[imp.Module]; !ok {
				continue
			}
			nd := pNeedsData && (imp.IsExported || pImportAll)
			ia := !rootHeader.IsModule || (pImportAll && imp.ImportAll)
			ie := pExported && imp.IsExported
			irT := pNeedsIRTrans || (nd && imp.IsMeta)
			nIR := irT || ia || !rootHeader.IsModule
			if !nd && !nIR {
				continue
			}
			cur := states[imp.Module]
			nextIA := cur.ImportAll || ia
			nextIE := cur.IsExported || ie
			nextND := cur.NeedsData || nd
			nextIRT := cur.needsIRTrans || irT
			nextNIR := cur.NeedsIR || nIR
			changed := !cur.visited ||
				nextIA != cur.ImportAll ||
				nextIE != cur.IsExported ||
				nextND != cur.NeedsData ||
				nextIRT != cur.needsIRTrans ||
				nextNIR != cur.NeedsIR
			cur.visited = true
			cur.ImportAll = nextIA
			cur.IsExported = nextIE
			cur.NeedsData = nextND
			cur.needsIRTrans = nextIRT
			cur.NeedsIR = nextNIR
			states[imp.Module] = cur
			if changed {
				if dh, hasHdr := depHeaders[imp.Module]; hasHdr {
					visit(dh.Imports, cur.ImportAll, cur.IsExported, cur.NeedsData, cur.needsIRTrans)
				}
			}
		}
	}

	visit(rootHeader.Imports, true, rootHeader.IsModule, true, false)
	return states
}

// BuildLocalArtsForModule filters each transitive local artifact's `.olean*` and `.ir*` slices to
// the exact Lean 4.36 import lattice level (`Environment.lean:2489-2609`), preventing `.olean.private`
// from leaking across plain `public import` / `import` boundaries when `rootHeader.IsModule` is true.
func BuildLocalArtsForModule(
	rootHeader ParsedHeader,
	depHeaders map[string]ParsedHeader,
	resolved map[string]ResolvedModuleArtifact,
) ([]LocalArtSpec, error) {
	resolvedHeaders := make(map[string]ParsedHeader, len(resolved))
	for m := range resolved {
		if dh, ok := depHeaders[m]; ok {
			resolvedHeaders[m] = dh
		} else {
			resolvedHeaders[m] = ParsedHeader{}
		}
	}
	states := computeImportAccess(rootHeader, resolvedHeaders)

	mods := make([]string, 0, len(states))
	for m := range states {
		mods = append(mods, m)
	}
	sort.Strings(mods)

	out := make([]LocalArtSpec, 0, len(mods))
	for _, m := range mods {
		st := states[m]
		art := resolved[m]
		var oParts []string
		if st.NeedsData {
			if !art.IsModule {
				if len(art.OleanParts) > 0 {
					oParts = []string{art.OleanParts[0]}
				}
			} else if st.ImportAll {
				if len(art.OleanParts) < 3 {
					return nil, fmt.Errorf("local module %s requires .olean.server/.olean.private for import all", m)
				}
				oParts = append([]string(nil), art.OleanParts[:3]...)
			} else {
				if len(art.OleanParts) < 1 {
					return nil, fmt.Errorf("local module %s missing exported .olean", m)
				}
				oParts = []string{art.OleanParts[0]}
			}
		}
		var iParts []string
		if st.NeedsIR && art.IsModule {
			if len(art.IRParts) < 2 {
				return nil, fmt.Errorf("local module %s missing .ir.sig/.ir required by meta or non-module importer", m)
			}
			iParts = append([]string(nil), art.IRParts[:2]...)
		}
		var stubAux []json.RawMessage
		if st.NeedsData && len(art.StubbedAuxDecls) > 0 {
			stubAux = append([]json.RawMessage(nil), art.StubbedAuxDecls...)
		}
		out = append(out, LocalArtSpec{
			Module:             m,
			OleanParts:         oParts,
			IRParts:            iParts,
			HasStubbedTheorems: art.HasStubbedTheorems,
			ImportAll:          st.NeedsData && st.ImportAll,
			StubbedAuxDecls:    stubAux,
		})
	}
	return out, nil
}

// ComputeLocalAutoDigest computes a deterministic digest of transitive dependency automation hashes.
func ComputeLocalAutoDigest(transitiveDeps []string, resolved map[string]ResolvedModuleArtifact) string {
	sorted := append([]string(nil), transitiveDeps...)
	sort.Strings(sorted)
	h := sha256.New()
	fsutil.WriteFramed(h, []byte("LFLOCALAUTO1"))
	for _, m := range sorted {
		if r, ok := resolved[m]; ok {
			fsutil.WriteFramed(h, []byte(m))
			fsutil.WriteFramed(h, []byte(r.ModuleAutomationHash))
		}
	}
	return fmt.Sprintf("%x", h.Sum(nil))
}

func sortCanonicalImports(imports []ImportSpec) []ImportSpec {
	if len(imports) == 0 {
		return nil
	}
	out := append([]ImportSpec(nil), imports...)
	sort.Slice(out, func(i, j int) bool {
		if out[i].Module != out[j].Module {
			return out[i].Module < out[j].Module
		}
		if out[i].ImportAll != out[j].ImportAll {
			return !out[i].ImportAll && out[j].ImportAll
		}
		if out[i].IsExported != out[j].IsExported {
			return !out[i].IsExported && out[j].IsExported
		}
		return !out[i].IsMeta && out[j].IsMeta
	})
	return out
}

func directImportsEqual(a, b []ImportSpec) bool {
	if len(a) != len(b) {
		return false
	}
	sa := sortCanonicalImports(a)
	sb := sortCanonicalImports(b)
	for i := range sa {
		if sa[i] != sb[i] {
			return false
		}
	}
	return true
}

// ComputeModuleCASKeyForModule computes the `LFMODCAS6` content-addressed storage key for pm.
func ComputeModuleCASKeyForModule(
	tcDigest Hash256,
	pkgName string,
	pm PlannedModule,
	resolved map[string]ResolvedModuleArtifact,
) string {
	sorted := append([]string(nil), pm.TransitiveDeps...)
	sort.Strings(sorted)
	sortedImports := sortCanonicalImports(pm.Header.Imports)
	h := sha256.New()
	writeBool := func(b bool) {
		if b {
			fsutil.WriteFramed(h, []byte{1})
		} else {
			fsutil.WriteFramed(h, []byte{0})
		}
	}
	fsutil.WriteFramed(h, []byte("LFMODCAS6"))
	fsutil.WriteFramed(h, tcDigest[:])
	fsutil.WriteFramed(h, []byte(pkgName))
	fsutil.WriteFramed(h, []byte(pm.Module))
	writeBool(pm.Header.IsModule)
	writeBool(pm.Header.Prelude)
	fsutil.WriteFramed(h, []byte{byte(pm.HeaderRootStatus)})
	fsutil.WriteFramed(h, []byte(pm.HeaderRootHash))
	writeBool(pm.NeedsRuntimeIR)
	fsutil.WriteFramed(h, pm.SourceHash[:])
	fsutil.WriteFramed(h, pm.OptsHash[:])
	fsutil.WriteFramed(h, []byte(strconv.Itoa(len(sortedImports))))
	for _, imp := range sortedImports {
		fsutil.WriteFramed(h, []byte(imp.Module))
		writeBool(imp.ImportAll)
		writeBool(imp.IsExported)
		writeBool(imp.IsMeta)
	}
	for _, td := range sorted {
		fsutil.WriteFramed(h, []byte(td))
		writeBool(pm.PrivateExportDeps[td])
		fsutil.WriteFramed(h, []byte(EffectiveUpstreamExportHash(&pm, td, resolved[td])))
	}
	writeBool(pm.InspectsAxioms)
	if pm.InspectsAxioms {
		for _, td := range sorted {
			fsutil.WriteFramed(h, []byte(td))
			fsutil.WriteFramed(h, []byte(resolved[td].AxiomDigest))
		}
	}
	writeBool(pm.NeedsBackendCompile)
	writeBool(pm.RequireUnstubbed)
	fsutil.WriteFramed(h, []byte(pm.TrackedInputsDigest))
	return fmt.Sprintf("%x", h.Sum(nil))
}

// ModuleCASOverlayLib returns `<cacheRoot>/modules/<prefix>/<casKey>/lib/lean`.
// Prior `<cacheRoot>/overlays/` trees from earlier layouts are not read or migrated
// automatically; remove old `overlays/` directories directly until CleanFn cleanup is wired.
func ModuleCASOverlayLib(cacheRoot, casKey string) OverlayLibDir {
	return OverlayLibDir(filepath.Join(cacheRoot, "modules", casKey[:2], casKey, "lib", "lean"))
}

// MatchCASArtifact is the single unified CAS probe used by PlanCheck and one-shot
// check runs. It probes strictly under `<cacheRoot>/modules` and enforces `LFMODCAS6` +
// `FastModuleMeta` + theorem-stubbing and backend-compilation gates.
func MatchCASArtifact(
	cacheRoot string,
	tcDigest Hash256,
	pkgName string,
	pm PlannedModule,
	resolved map[string]ResolvedModuleArtifact,
) (ResolvedModuleArtifact, bool) {
	if cacheRoot == "" || pm.IsVolatile {
		return ResolvedModuleArtifact{}, false
	}
	casKey := ComputeModuleCASKeyForModule(tcDigest, pkgName, pm, resolved)
	ovLib := ModuleCASOverlayLib(cacheRoot, casKey)
	meta, err := loadFastModuleMeta(ovLib, pm.Module)
	if err != nil {
		return ResolvedModuleArtifact{}, false
	}
	if !metaMatchesModule(meta, &pm, resolved) {
		return ResolvedModuleArtifact{}, false
	}
	if pm.NeedsRuntimeIR && !meta.WroteIR {
		return ResolvedModuleArtifact{}, false
	}
	oParts, iParts, ok := checkModuleDiskParts(ModuleArtifactBase(string(ovLib), pm.Module), pm.Header.IsModule, pm.NeedsRuntimeIR)
	if !ok {
		return ResolvedModuleArtifact{}, false
	}
	var sorryDecls []string
	if len(meta.SorryDecls) > 0 {
		sorryDecls = append([]string(nil), meta.SorryDecls...)
	}
	var notices []string
	if len(meta.Notices) > 0 {
		notices = append([]string(nil), meta.Notices...)
	}
	var diags []CachedModuleDiag
	if len(meta.Diagnostics) > 0 {
		diags = append([]CachedModuleDiag(nil), meta.Diagnostics...)
	}
	var stubAux []json.RawMessage
	if len(meta.StubbedAuxDecls) > 0 {
		stubAux = append([]json.RawMessage(nil), meta.StubbedAuxDecls...)
	}
	return ResolvedModuleArtifact{
		Module:               pm.Module,
		IsModule:             pm.Header.IsModule,
		HeaderRootStatus:     meta.HeaderRootStatus,
		HeaderRootHash:       meta.HeaderRootHash,
		BaseOleanPath:        oParts[0],
		OleanParts:           oParts,
		IRParts:              iParts,
		OleanExportHash:      meta.OleanExportHash,
		PrivateExportHash:    meta.PrivateExportHash,
		ModuleAutomationHash: meta.ModuleAutomationHash,
		AxiomDigest:          meta.AxiomDigest,
		DetectedExclusive:    meta.DetectedExclusive,
		Notices:              notices,
		Unstubbed:            meta.Unstubbed,
		BackendCompiled:      meta.BackendCompiled,
		HasStubbedTheorems:   meta.HasStubbedTheorems,
		StubbedAuxTracked:    meta.StubbedAuxTracked,
		StubbedAuxDecls:      stubAux,
		SorryCount:           meta.SorryCount,
		SorryDecls:           sorryDecls,
		WarningCount:         meta.WarningCount,
		Diagnostics:          diags,
	}, true
}

func metaMatchesModule(meta *FastModuleMeta, pm *PlannedModule, resolved map[string]ResolvedModuleArtifact) bool {
	if meta.Module != pm.Module || meta.IsModule != pm.Header.IsModule ||
		meta.HeaderPrelude != pm.Header.Prelude ||
		meta.HeaderRootStatus != pm.HeaderRootStatus || meta.HeaderRootHash != pm.HeaderRootHash {
		return false
	}
	if !directImportsEqual(meta.DirectImports, pm.Header.Imports) {
		return false
	}
	if meta.SourceHash != pm.SourceHash.Hex() || meta.SemanticOptsHash != pm.OptsHash.Hex() {
		return false
	}
	if len(meta.UpstreamExportHashes) != len(pm.TransitiveDeps) {
		return false
	}
	for _, td := range pm.TransitiveDeps {
		r, ok := resolved[td]
		if !ok || meta.UpstreamExportHashes[td] != EffectiveUpstreamExportHash(pm, td, r) {
			return false
		}
	}
	if pm.InspectsAxioms {
		if len(meta.UpstreamAxiomDigests) != len(pm.TransitiveDeps) {
			return false
		}
		for _, td := range pm.TransitiveDeps {
			r, ok := resolved[td]
			if !ok || r.AxiomDigest == "" || meta.UpstreamAxiomDigests[td] != r.AxiomDigest {
				return false
			}
		}
	}
	if pm.NeedsBackendCompile && !meta.BackendCompiled {
		return false
	}
	if pm.RequireUnstubbed && (!meta.Unstubbed || meta.HasStubbedTheorems) {
		return false
	}
	if meta.HasStubbedTheorems && !meta.StubbedAuxTracked {
		return false
	}
	if hasStubbedAuxConflict(pm, resolved) {
		return false
	}
	if meta.TrackedInputsDigest != pm.TrackedInputsDigest ||
		!trackedAssetsEqual(meta.TrackedAssets, pm.TrackedAssets) ||
		!trackedEnvVarsEqual(meta.TrackedEnvVars, pm.TrackedEnvVars) {
		return false
	}
	return meta.OleanExportHash != "" && meta.AxiomDigest != ""
}

type stubbedAuxSummary struct {
	Name       json.RawMessage `json:"n"`
	Levels     json.RawMessage `json:"l"`
	TypeHex    string          `json:"t"`
	IsTheorem  bool            `json:"th"`
	IsExported bool            `json:"ex"`
}

func hasStubbedAuxConflict(pm *PlannedModule, resolved map[string]ResolvedModuleArtifact) bool {
	if pm == nil || len(pm.TransitiveDeps) < 2 {
		return false
	}
	type seenEntry struct {
		mod string
		aux stubbedAuxSummary
	}
	var seen map[string]seenEntry
	for _, td := range pm.TransitiveDeps {
		art, ok := resolved[td]
		if !ok || len(art.StubbedAuxDecls) == 0 {
			continue
		}
		impAll := !pm.Header.IsModule || pm.PrivateExportDeps[td]
		for _, raw := range art.StubbedAuxDecls {
			var aux stubbedAuxSummary
			if err := json.Unmarshal(raw, &aux); err != nil {
				return true
			}
			if pm.Header.IsModule && !impAll && !aux.IsExported {
				continue
			}
			key := string(bytes.TrimSpace(aux.Name))
			if seen == nil {
				seen = make(map[string]seenEntry)
			}
			if prev, dup := seen[key]; dup && prev.mod != td {
				if !aux.IsTheorem || !prev.aux.IsTheorem ||
					aux.TypeHex != prev.aux.TypeHex ||
					!bytes.Equal(bytes.TrimSpace(aux.Levels), bytes.TrimSpace(prev.aux.Levels)) {
					return true
				}
			} else if !dup {
				seen[key] = seenEntry{mod: td, aux: aux}
			}
		}
	}
	return false
}

func trackedAssetsEqual(a, b map[string]TrackedAssetStamp) bool {
	if len(a) != len(b) {
		return false
	}
	for k, va := range a {
		vb, ok := b[k]
		if !ok || va.SHA256 != vb.SHA256 || va.Size != vb.Size {
			return false
		}
	}
	return true
}

func trackedEnvVarsEqual(a, b map[string]string) bool {
	if len(a) != len(b) {
		return false
	}
	for k, va := range a {
		vb, ok := b[k]
		if !ok || va != vb {
			return false
		}
	}
	return true
}

// resolveTrackedAssetPath resolves a relative `include_str`/`include_bin` path against the module or project root.
func resolveTrackedAssetPath(projectRoot, modAbsFile, rel string) string {
	if filepath.IsAbs(rel) {
		return filepath.Clean(rel)
	}
	if modAbsFile != "" {
		cand := filepath.Join(filepath.Dir(modAbsFile), rel)
		if _, err := os.Stat(cand); err == nil {
			return cand
		}
		if projectRoot == "" {
			return cand
		}
	}
	if projectRoot != "" {
		candRoot := filepath.Join(projectRoot, rel)
		if _, err := os.Stat(candRoot); err == nil || modAbsFile == "" {
			return candRoot
		}
	}
	return filepath.Join(filepath.Dir(modAbsFile), rel)
}

// trackedAssetKey computes a canonical forward-slash map key for a tracked asset path.
func trackedAssetKey(projectRoot, resolvedPath, rawRel string) string {
	if projectRoot != "" {
		if rel, err := filepath.Rel(projectRoot, resolvedPath); err == nil && IsCleanSubpath(rel) {
			return filepath.ToSlash(rel)
		}
	}
	return filepath.ToSlash(rawRel)
}

// readTrackedAssetStamp returns a content SHA-256 + stat size stamp for absPath.
func readTrackedAssetStamp(absPath string) TrackedAssetStamp {
	st, err := os.Stat(absPath)
	if err != nil || st.IsDir() {
		return TrackedAssetStamp{ModTimeUnixNano: -1, Size: -1, SHA256: "missing"}
	}
	sum, err := fsutil.StrictHashFileWithOptions(absPath, st, fsutil.HashOptions{})
	if err != nil {
		return TrackedAssetStamp{ModTimeUnixNano: -1, Size: -1, SHA256: "missing"}
	}
	return TrackedAssetStamp{
		ModTimeUnixNano: st.ModTime().UnixNano(),
		Size:            st.Size(),
		SHA256:          sum.Hex(),
	}
}

// ResolveProjectBinaryPath resolves a relative dynlib/plugin binary path against projectRoot.
func ResolveProjectBinaryPath(projectRoot, raw string) string {
	cleaned := filepath.Clean(raw)
	if filepath.IsAbs(cleaned) || projectRoot == "" {
		return cleaned
	}
	return filepath.Join(projectRoot, cleaned)
}

func stampTrackedArtifactGroup(assets map[string]TrackedAssetStamp, projectRoot string, raws []string) []string {
	if len(raws) == 0 {
		return nil
	}
	keys := make([]string, 0, len(raws))
	for _, raw := range raws {
		absPath := ResolveProjectBinaryPath(projectRoot, raw)
		key := trackedAssetKey(projectRoot, absPath, raw)
		if _, exists := assets[key]; !exists {
			assets[key] = readTrackedAssetStamp(absPath)
		}
		keys = append(keys, key)
	}
	sort.Strings(keys)
	return keys
}

func writeStampedKeyList(h io.Writer, assets map[string]TrackedAssetStamp, keys []string) {
	fsutil.WriteFramed(h, []byte(strconv.Itoa(len(keys))))
	for _, k := range keys {
		st := assets[k]
		fsutil.WriteFramed(h, []byte(k))
		fsutil.WriteFramed(h, []byte(strconv.FormatInt(st.Size, 10)))
		fsutil.WriteFramed(h, []byte(st.SHA256))
	}
}

// collectTrackedModuleInputsWithAnalysis hashes tracked `include_str`/`include_bin` files, `IO.getEnv` keys
// (strictly from clientEnv, zero ambient `os.LookupEnv` fallback), and native plugins/dynlibs
// using a precomputed SourceAnalysis.
func collectTrackedModuleInputsWithAnalysis(
	projectRoot string,
	absFile string,
	an leanlex.SourceAnalysis,
	dynlibs []string,
	plugins []string,
	clientEnv map[string]string,
) (map[string]TrackedAssetStamp, map[string]string, bool, string) {
	assetPaths := an.LiteralIncludePaths
	envKeys := an.LiteralGetEnvKeys
	dynEnv := an.DynamicIOGetEnv || an.NonLiteralInclude
	if len(assetPaths) == 0 && len(dynlibs) == 0 && len(plugins) == 0 && len(envKeys) == 0 && !dynEnv {
		return nil, nil, false, ""
	}

	var assets map[string]TrackedAssetStamp
	if len(assetPaths) > 0 || len(dynlibs) > 0 || len(plugins) > 0 {
		assets = make(map[string]TrackedAssetStamp, len(assetPaths)+len(dynlibs)+len(plugins))
		for _, rawRel := range assetPaths {
			absAsset := resolveTrackedAssetPath(projectRoot, absFile, rawRel)
			key := trackedAssetKey(projectRoot, absAsset, rawRel)
			assets[key] = readTrackedAssetStamp(absAsset)
		}
	}
	dynlibKeys := stampTrackedArtifactGroup(assets, projectRoot, dynlibs)
	pluginKeys := stampTrackedArtifactGroup(assets, projectRoot, plugins)

	var envVars map[string]string
	type envState struct {
		key     string
		present bool
		val     string
	}
	envStates := make([]envState, 0, len(envKeys))
	for _, k := range envKeys {
		v, ok := clientEnv[k]
		if ok {
			if envVars == nil {
				envVars = make(map[string]string)
			}
			envVars[k] = v
		}
		envStates = append(envStates, envState{key: k, present: ok, val: v})
	}

	h := sha256.New()
	fsutil.WriteFramed(h, []byte("LFINP2"))
	assetKeys := make([]string, 0, len(assets))
	for k := range assets {
		assetKeys = append(assetKeys, k)
	}
	sort.Strings(assetKeys)
	writeStampedKeyList(h, assets, assetKeys)
	writeStampedKeyList(h, assets, dynlibKeys)
	writeStampedKeyList(h, assets, pluginKeys)
	fsutil.WriteFramed(h, []byte(strconv.Itoa(len(envStates))))
	for _, es := range envStates {
		fsutil.WriteFramed(h, []byte(es.key))
		if es.present {
			fsutil.WriteFramed(h, []byte{1})
			fsutil.WriteFramed(h, []byte(es.val))
		} else {
			fsutil.WriteFramed(h, []byte{0})
		}
	}
	if dynEnv {
		fsutil.WriteFramed(h, []byte{1})
	} else {
		fsutil.WriteFramed(h, []byte{0})
	}
	return assets, envVars, dynEnv, fmt.Sprintf("%x", h.Sum(nil))
}

// checkModuleDiskParts verifies expected `.olean*` and `.ir*` files exist alongside baseOlean.
func checkModuleDiskParts(baseOlean string, isModule, wantIR bool) ([]string, []string, bool) {
	oParts := []string{baseOlean}
	if isModule {
		oParts = append(oParts, baseOlean+".server", baseOlean+".private")
	}
	for _, p := range oParts {
		st, err := os.Stat(p)
		if err != nil || st.IsDir() {
			return nil, nil, false
		}
	}
	var iParts []string
	if isModule {
		sigP := strings.TrimSuffix(baseOlean, ".olean") + ".ir.sig"
		irP := strings.TrimSuffix(baseOlean, ".olean") + ".ir"
		sigSt, sigErr := os.Stat(sigP)
		irSt, irErr := os.Stat(irP)
		hasIR := sigErr == nil && !sigSt.IsDir() && irErr == nil && !irSt.IsDir()
		if wantIR && !hasIR {
			return nil, nil, false
		}
		if hasIR {
			iParts = []string{sigP, irP}
		}
	}
	return oParts, iParts, true
}

// donorPartFreshMTime returns the effective freshness timestamp of a donor artifact
// part, accounting for Lake cache hardlinks whose `<part>.hash` sidecar records the
// cache-restore time while the hardlinked part keeps an older mtime.
func donorPartFreshMTime(partPath string, st os.FileInfo) time.Time {
	mtime := st.ModTime()
	if hSt, err := os.Stat(partPath + ".hash"); err == nil && !hSt.IsDir() && hSt.Size() > 0 && hSt.ModTime().After(mtime) {
		return hSt.ModTime()
	}
	return mtime
}

// checkDonorFreshParts verifies donor `.olean*`/`.ir*` exist and are newer than source & config files.
func checkDonorFreshParts(baseOlean string, isModule, wantIR bool, srcStat os.FileInfo, maxCfgMTime time.Time) ([]string, []string, bool) {
	oParts, iParts, ok := checkModuleDiskParts(baseOlean, isModule, wantIR)
	if !ok {
		return nil, nil, false
	}
	srcTime := srcStat.ModTime()
	for _, p := range append(append([]string(nil), oParts...), iParts...) {
		st, err := os.Stat(p)
		if err != nil {
			return nil, nil, false
		}
		partTime := donorPartFreshMTime(p, st)
		if partTime.Before(srcTime) {
			return nil, nil, false
		}
		if !maxCfgMTime.IsZero() && partTime.Before(maxCfgMTime) {
			return nil, nil, false
		}
	}
	return oParts, iParts, true
}

// hashDonorExportedOlean hashes a fresh donor module's stat stamps and transitive exports.
func hashDonorExportedOlean(pm *PlannedModule, oParts, iParts []string, resolved map[string]ResolvedModuleArtifact) (string, string, error) {
	h := sha256.New()
	fsutil.WriteFramed(h, []byte("LFDONOREXP2"))
	fsutil.WriteFramed(h, []byte(pm.Module))
	if pm.Header.IsModule {
		_, _ = h.Write([]byte{1})
	} else {
		_, _ = h.Write([]byte{0})
	}
	_, _ = h.Write([]byte{byte(pm.HeaderRootStatus)})
	fsutil.WriteFramed(h, []byte(pm.HeaderRootHash))
	fsutil.WriteFramed(h, pm.OptsHash[:])

	hashParts := func(tag byte, parts []string) error {
		_, _ = h.Write([]byte{tag})
		fsutil.WriteFramed(h, []byte(strconv.Itoa(len(parts))))
		for _, p := range parts {
			st, err := os.Stat(p)
			if err != nil {
				return err
			}
			fsutil.WriteFramed(h, []byte(p))
			fsutil.WriteStatStamp(h, st)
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
		fsutil.WriteFramed(h, []byte(td))
		fsutil.WriteFramed(h, []byte(EffectiveUpstreamExportHash(pm, td, resolved[td])))
	}
	exp := fmt.Sprintf("%x", h.Sum(nil))
	ah := sha256.Sum256([]byte("LFDONORAUTO2:" + exp))
	return exp, fmt.Sprintf("%x", ah[:]), nil
}

func leanFileStem(p string) string {
	base := filepath.Base(p)
	ext := filepath.Ext(base)
	if ext != "" {
		return strings.TrimSuffix(base, ext)
	}
	return base
}

func leanWithExtension(p, ext string) string {
	stem := strings.TrimSuffix(p, filepath.Ext(p))
	if ext == "" {
		return stem
	}
	return stem + "." + ext
}

// modPathToRootPath computes the parent aggregator `<Root>.lean` file for submodule mod.
func modPathToRootPath(absFile, mod string) (string, bool) {
	segs := leanlex.SplitModuleSegments(mod)
	if len(segs) == 0 || strings.TrimSpace(absFile) == "" {
		return "", false
	}
	cur := filepath.Clean(absFile)
	for i := len(segs) - 1; i >= 1; i-- {
		if leanFileStem(cur) != segs[i] {
			return "", false
		}
		parent := filepath.Dir(cur)
		if parent == cur {
			return "", false
		}
		cur = parent
	}
	if leanFileStem(cur) != segs[0] {
		return "", false
	}
	return leanWithExtension(cur, "lean"), true
}

type cachedRootHeader struct {
	state         HeaderRootStatus
	imports       map[string]struct{}
	malformedHash string
}

func classifyHeaderRootCached(absFile, mod string, cache map[string]cachedRootHeader) (HeaderRootStatus, string) {
	segs := leanlex.SplitModuleSegments(mod)
	if len(segs) <= 1 {
		return HeaderRootSelf, ""
	}
	rootPath, ok := modPathToRootPath(absFile, mod)
	if !ok {
		return HeaderRootAbsent, ""
	}
	cleanRoot := filepath.Clean(rootPath)
	var entry cachedRootHeader
	hasEntry := false
	if cache != nil {
		entry, hasEntry = cache[cleanRoot]
	}
	if !hasEntry {
		raw, err := os.ReadFile(cleanRoot)
		if err != nil {
			if errors.Is(err, os.ErrNotExist) {
				entry = cachedRootHeader{state: HeaderRootAbsent}
			} else {
				entry = cachedRootHeader{state: HeaderRootMalformed, malformedHash: "read_err"}
			}
		} else if hdr, hErr := leanlex.ScanHeader(raw); hErr != nil {
			sum := sha256.Sum256(raw)
			entry = cachedRootHeader{
				state:         HeaderRootMalformed,
				malformedHash: fmt.Sprintf("%x", sum[:]),
			}
		} else {
			imps := make(map[string]struct{}, len(hdr.Imports))
			for _, imp := range hdr.Imports {
				imps[imp.Module] = struct{}{}
			}
			entry = cachedRootHeader{state: HeaderRootListed, imports: imps}
		}
		if cache != nil {
			cache[cleanRoot] = entry
		}
	}
	switch entry.state {
	case HeaderRootAbsent:
		return HeaderRootAbsent, ""
	case HeaderRootMalformed:
		return HeaderRootMalformed, entry.malformedHash
	default:
		if _, listed := entry.imports[mod]; listed {
			return HeaderRootListed, ""
		}
		return HeaderRootUnlisted, ""
	}
}
