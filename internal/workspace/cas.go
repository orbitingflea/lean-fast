package workspace

import (
	"encoding/json"
	"fmt"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"sort"
	"strings"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/leanlex"
)

// FastMetaSchemaVersion is the current `.fastmeta` JSON schema version.
const FastMetaSchemaVersion = 12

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
	SourceHash            string                       `json:"source_hash"`
	SemanticOptsHash      string                       `json:"opts_hash"`
	UpstreamExportsDigest string                       `json:"upstream_exports_digest,omitempty"`
	OleanExportHash       string                       `json:"olean_export_hash"`
	PrivateExportHash     string                       `json:"private_export_hash,omitempty"`
	ModuleAutomationHash  string                       `json:"module_automation_hash"`
	AxiomDigest           string                       `json:"axiom_digest,omitempty"`
	UpstreamAxiomsDigest  string                       `json:"upstream_axioms_digest,omitempty"`
	Unstubbed            bool                         `json:"unstubbed,omitempty"`
	BackendCompiled      bool                         `json:"backend_compiled,omitempty"`
	TrackedAssets        map[string]TrackedAssetStamp `json:"tracked_assets,omitempty"`
	TrackedEnvVars       map[string]string            `json:"tracked_env_vars,omitempty"`
	TrackedInputsDigest  string                       `json:"tracked_inputs_digest,omitempty"`
	OleanParts           []string                     `json:"olean_parts"`
	IRParts              []string                     `json:"ir_parts,omitempty"`
	HasStubbedTheorems   bool                         `json:"has_stubbed_theorems,omitempty"`
	SorryCount           int                          `json:"sorry_count"`
	SorryDecls           []string                     `json:"sorry_decls,omitempty"`
	WarningCount         int                          `json:"warning_count,omitempty"`
	Diagnostics          []CachedModuleDiag           `json:"diagnostics,omitempty"`
}

func loadFastModuleMeta(overlayLib OverlayLibDir, mod string) (*FastModuleMeta, error) {
	data, err := os.ReadFile(ModuleMetaPath(overlayLib, mod))
	if err != nil {
		return nil, err
	}
	var m FastModuleMeta
	if err := json.Unmarshal(data, &m); err != nil {
		return nil, err
	}
	if m.SchemaVersion != FastMetaSchemaVersion {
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
	m.SchemaVersion = FastMetaSchemaVersion
	m.WarningCount = countCachedWarnings(m.Diagnostics)
	return fsutil.WriteJSONAtomic(ModuleMetaPath(overlayLib, m.Module), m)
}

// LocalArtSpec identifies an upstream local module's concrete `.olean*`/`.ir*` files needed by a check.
type LocalArtSpec struct {
	Module             string   `json:"module"`
	OleanParts         []string `json:"olean_parts"`
	IRParts            []string `json:"ir_parts"`
	HasStubbedTheorems bool     `json:"has_stubbed_theorems,omitempty"`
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
	SourceHash              string             `json:"source_hash,omitempty"`
	Unstubbed               bool               `json:"unstubbed,omitempty"`
	BackendCompiled         bool               `json:"backend_compiled,omitempty"`
	HasStubbedTheorems      bool               `json:"has_stubbed_theorems,omitempty"`
	DonorTraceLoaded        bool               `json:"donor_trace_loaded,omitempty"`
	DonorRemoteCacheLoaded  bool               `json:"donor_remote_cache_loaded,omitempty"`
	DonorMayHaveSilentSorry bool               `json:"donor_may_have_silent_sorry,omitempty"`
	SorryCount              int                `json:"sorry_count"`
	SorryDecls              []string           `json:"sorry_decls,omitempty"`
	WarningCount            int                `json:"warning_count,omitempty"`
	Diagnostics             []CachedModuleDiag `json:"diagnostics,omitempty"`
}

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

func sortedStringsIfNeeded(in []string) []string {
	if slices.IsSorted(in) {
		return in
	}
	out := slices.Clone(in)
	slices.Sort(out)
	return out
}

// ComputeLocalAutoDigest computes a deterministic digest of transitive dependency automation hashes.
func ComputeLocalAutoDigest(transitiveDeps []string, resolved map[string]ResolvedModuleArtifact) string {
	sorted := sortedStringsIfNeeded(transitiveDeps)
	h := fsutil.AcquireFramedSHA256()
	defer h.Release()
	h.WriteFramedString("LFLOCALAUTO1")
	for _, m := range sorted {
		if r, ok := resolved[m]; ok {
			h.WriteFramedString(m)
			h.WriteFramedString(r.ModuleAutomationHash)
		}
	}
	return h.SumHex()
}

func sortCanonicalImports(imports []ImportSpec) []ImportSpec {
	less := func(a, b ImportSpec) bool {
		if a.Module != b.Module {
			return a.Module < b.Module
		}
		if a.ImportAll != b.ImportAll {
			return !a.ImportAll && b.ImportAll
		}
		if a.IsExported != b.IsExported {
			return !a.IsExported && b.IsExported
		}
		return !a.IsMeta && b.IsMeta
	}
	for i := 1; i < len(imports); i++ {
		if less(imports[i], imports[i-1]) {
			out := slices.Clone(imports)
			sort.Slice(out, func(i, j int) bool { return less(out[i], out[j]) })
			return out
		}
	}
	return imports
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

func computeUpstreamExportsDigestRaw(pm *PlannedModule, sortedDeps []string, resolved map[string]ResolvedModuleArtifact) (digest string, complete bool) {
	if len(sortedDeps) == 0 {
		return "", true
	}
	h := fsutil.AcquireFramedSHA256()
	defer h.Release()
	h.WriteFramedString("LFUPEXP1")
	h.WriteFramedInt(len(sortedDeps))
	complete = true
	for _, td := range sortedDeps {
		r, ok := resolved[td]
		uh := EffectiveUpstreamExportHash(pm, td, r)
		if !ok || uh == "" {
			complete = false
		}
		h.WriteFramedString(td)
		h.WriteFramedBool(pm != nil && pm.PrivateExportDeps[td])
		h.WriteFramedString(uh)
	}
	return h.SumHex(), complete
}

func computeUpstreamAxiomsDigestRaw(sortedDeps []string, resolved map[string]ResolvedModuleArtifact) (digest string, complete bool) {
	if len(sortedDeps) == 0 {
		return "", true
	}
	h := fsutil.AcquireFramedSHA256()
	defer h.Release()
	h.WriteFramedString("LFUPAX1")
	h.WriteFramedInt(len(sortedDeps))
	complete = true
	for _, td := range sortedDeps {
		r, ok := resolved[td]
		if !ok || r.AxiomDigest == "" {
			complete = false
		}
		h.WriteFramedString(td)
		h.WriteFramedString(r.AxiomDigest)
	}
	return h.SumHex(), complete
}

// ComputeUpstreamExportsDigest computes the canonical SHA-256 digest of pm's
// transitive dependency export hashes, returning false if any dependency is missing.
func ComputeUpstreamExportsDigest(pm PlannedModule, resolved map[string]ResolvedModuleArtifact) (string, bool) {
	d, ok := computeUpstreamExportsDigestRaw(&pm, sortedStringsIfNeeded(pm.TransitiveDeps), resolved)
	if !ok {
		return "", false
	}
	return d, true
}

// ComputeUpstreamAxiomsDigest computes the canonical SHA-256 digest of transDeps'
// axiom digests, returning false if any dependency is missing or empty.
func ComputeUpstreamAxiomsDigest(transDeps []string, resolved map[string]ResolvedModuleArtifact) (string, bool) {
	d, ok := computeUpstreamAxiomsDigestRaw(sortedStringsIfNeeded(transDeps), resolved)
	if !ok {
		return "", false
	}
	return d, true
}

type moduleCASKeyBase struct {
	baseHex       string
	upExpDigest   string
	upExpComplete bool
	upAxDigest    string
	upAxComplete  bool
}

func computeModuleCASKeyBase(
	tcDigest Hash256,
	pkgName string,
	pm PlannedModule,
	resolved map[string]ResolvedModuleArtifact,
) moduleCASKeyBase {
	sortedDeps := sortedStringsIfNeeded(pm.TransitiveDeps)
	sortedImports := sortCanonicalImports(pm.Header.Imports)
	upExpDigest, upExpComplete := computeUpstreamExportsDigestRaw(&pm, sortedDeps, resolved)
	upAxDigest, upAxComplete := "", true
	if pm.InspectsAxioms {
		upAxDigest, upAxComplete = computeUpstreamAxiomsDigestRaw(sortedDeps, resolved)
	}

	h := fsutil.AcquireFramedSHA256()
	defer h.Release()

	h.WriteFramedString("LFMODCAS13")
	h.WriteFramed(tcDigest[:])
	h.WriteFramedString(pkgName)
	h.WriteFramedString(pm.Module)
	h.WriteFramedBool(pm.Header.IsModule)
	h.WriteFramedBool(pm.Header.Prelude)
	h.WriteFramedByte(byte(pm.HeaderRootStatus))
	h.WriteFramedString(pm.HeaderRootHash)
	h.WriteFramed(pm.SourceHash[:])
	h.WriteFramed(pm.OptsHash[:])
	h.WriteFramedInt(len(sortedImports))
	for _, imp := range sortedImports {
		h.WriteFramedString(imp.Module)
		h.WriteFramedBool(imp.ImportAll)
		h.WriteFramedBool(imp.IsExported)
		h.WriteFramedBool(imp.IsMeta)
	}
	h.WriteFramedString(upExpDigest)
	h.WriteFramedBool(pm.InspectsAxioms)
	if pm.InspectsAxioms {
		h.WriteFramedString(upAxDigest)
	}
	h.WriteFramedString(pm.TrackedInputsDigest)

	return moduleCASKeyBase{
		baseHex:       h.SumHex(),
		upExpDigest:   upExpDigest,
		upExpComplete: upExpComplete,
		upAxDigest:    upAxDigest,
		upAxComplete:  upAxComplete,
	}
}

func (b moduleCASKeyBase) keyFor(needsRuntimeIR, needsBackendCompile, requireUnstubbed bool) string {
	h := fsutil.AcquireFramedSHA256()
	defer h.Release()
	h.WriteFramedString("LFMODCAS13_FLAGS")
	h.WriteFramedString(b.baseHex)
	h.WriteFramedBool(needsRuntimeIR)
	h.WriteFramedBool(needsBackendCompile)
	h.WriteFramedBool(requireUnstubbed)
	return h.SumHex()
}

// ComputeModuleCASKeyForModule computes the content-addressed storage key for pm.
func ComputeModuleCASKeyForModule(
	tcDigest Hash256,
	pkgName string,
	pm PlannedModule,
	resolved map[string]ResolvedModuleArtifact,
) string {
	base := computeModuleCASKeyBase(tcDigest, pkgName, pm, resolved)
	return base.keyFor(pm.NeedsRuntimeIR, pm.NeedsBackendCompile, pm.RequireUnstubbed)
}

// ModuleCASOverlayLib returns `<cacheRoot>/modules/<prefix>/<casKey>/lib/lean`.
func ModuleCASOverlayLib(cacheRoot, casKey string) OverlayLibDir {
	return OverlayLibDir(filepath.Join(cacheRoot, "modules", casKey[:2], casKey, "lib", "lean"))
}

type casStrengthFlags struct {
	needsRuntimeIR      bool
	needsBackendCompile bool
	requireUnstubbed    bool
}

var casStrengthOrder = [...]casStrengthFlags{
	{needsRuntimeIR: true, needsBackendCompile: true, requireUnstubbed: true},
	{needsRuntimeIR: false, needsBackendCompile: true, requireUnstubbed: true},
	{needsRuntimeIR: true, needsBackendCompile: true, requireUnstubbed: false},
	{needsRuntimeIR: false, needsBackendCompile: true, requireUnstubbed: false},
	{needsRuntimeIR: true, needsBackendCompile: false, requireUnstubbed: true},
	{needsRuntimeIR: false, needsBackendCompile: false, requireUnstubbed: true},
	{needsRuntimeIR: true, needsBackendCompile: false, requireUnstubbed: false},
}

func forEachStrongerCASFlag(pm PlannedModule, fn func(casStrengthFlags) bool) {
	for _, cand := range casStrengthOrder {
		if pm.NeedsRuntimeIR && !cand.needsRuntimeIR {
			continue
		}
		if pm.NeedsBackendCompile && !cand.needsBackendCompile {
			continue
		}
		if pm.RequireUnstubbed && !cand.requireUnstubbed {
			continue
		}
		if cand.needsRuntimeIR == pm.NeedsRuntimeIR &&
			cand.needsBackendCompile == pm.NeedsBackendCompile &&
			cand.requireUnstubbed == pm.RequireUnstubbed {
			continue
		}
		if fn(cand) {
			return
		}
	}
}

// IsCompatibleStrongerModuleCASKey reports whether casKey matches a strictly stronger key for pm.
func IsCompatibleStrongerModuleCASKey(
	tcDigest Hash256,
	pkgName string,
	pm PlannedModule,
	resolved map[string]ResolvedModuleArtifact,
	casKey string,
) bool {
	if len(casKey) < 2 || pm.IsVolatile {
		return false
	}
	base := computeModuleCASKeyBase(tcDigest, pkgName, pm, resolved)
	matched := false
	forEachStrongerCASFlag(pm, func(flags casStrengthFlags) bool {
		if base.keyFor(flags.needsRuntimeIR, flags.needsBackendCompile, flags.requireUnstubbed) == casKey {
			matched = true
			return true
		}
		return false
	})
	return matched
}

// MatchCASArtifact probes exactKey (computed when empty) and compatible stronger keys on a miss,
// returning the matched artifact and physical CAS key.
func MatchCASArtifact(
	cacheRoot string,
	tcDigest Hash256,
	pkgName string,
	pm PlannedModule,
	resolved map[string]ResolvedModuleArtifact,
	exactKey string,
) (ResolvedModuleArtifact, string, bool) {
	if cacheRoot == "" || pm.IsVolatile {
		return ResolvedModuleArtifact{}, "", false
	}
	base := computeModuleCASKeyBase(tcDigest, pkgName, pm, resolved)
	if exactKey == "" {
		exactKey = base.keyFor(pm.NeedsRuntimeIR, pm.NeedsBackendCompile, pm.RequireUnstubbed)
	}
	if len(exactKey) < 2 {
		return ResolvedModuleArtifact{}, "", false
	}
	if art, ok := matchCASArtifactWithKeyAndDigests(cacheRoot, exactKey, pm, base.upExpDigest, base.upExpComplete, base.upAxDigest, base.upAxComplete); ok {
		return art, exactKey, true
	}
	var matchedArt ResolvedModuleArtifact
	var matchedKey string
	var found bool
	forEachStrongerCASFlag(pm, func(flags casStrengthFlags) bool {
		candKey := base.keyFor(flags.needsRuntimeIR, flags.needsBackendCompile, flags.requireUnstubbed)
		if art, ok := matchCASArtifactWithKeyAndDigests(cacheRoot, candKey, pm, base.upExpDigest, base.upExpComplete, base.upAxDigest, base.upAxComplete); ok {
			matchedArt = art
			matchedKey = candKey
			found = true
			return true
		}
		return false
	})
	return matchedArt, matchedKey, found
}

// MatchCASArtifactWithKey probes `<cacheRoot>/modules` using a precomputed CAS key.
func MatchCASArtifactWithKey(
	cacheRoot string,
	casKey string,
	pm PlannedModule,
	resolved map[string]ResolvedModuleArtifact,
) (ResolvedModuleArtifact, bool) {
	if cacheRoot == "" || len(casKey) < 2 || pm.IsVolatile {
		return ResolvedModuleArtifact{}, false
	}
	sortedDeps := sortedStringsIfNeeded(pm.TransitiveDeps)
	upExpDigest, upExpComplete := computeUpstreamExportsDigestRaw(&pm, sortedDeps, resolved)
	upAxDigest, upAxComplete := "", true
	if pm.InspectsAxioms {
		upAxDigest, upAxComplete = computeUpstreamAxiomsDigestRaw(sortedDeps, resolved)
	}
	return matchCASArtifactWithKeyAndDigests(cacheRoot, casKey, pm, upExpDigest, upExpComplete, upAxDigest, upAxComplete)
}

func matchCASArtifactWithKeyAndDigests(
	cacheRoot string,
	casKey string,
	pm PlannedModule,
	upExpDigest string,
	upExpComplete bool,
	upAxDigest string,
	upAxComplete bool,
) (ResolvedModuleArtifact, bool) {
	if cacheRoot == "" || len(casKey) < 2 || pm.IsVolatile {
		return ResolvedModuleArtifact{}, false
	}
	ovLib := ModuleCASOverlayLib(cacheRoot, casKey)
	meta, err := loadFastModuleMeta(ovLib, pm.Module)
	if err != nil {
		return ResolvedModuleArtifact{}, false
	}
	if !metaMatchesModule(meta, &pm, upExpDigest, upExpComplete, upAxDigest, upAxComplete) {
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
	var diags []CachedModuleDiag
	if len(meta.Diagnostics) > 0 {
		diags = append([]CachedModuleDiag(nil), meta.Diagnostics...)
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
		SourceHash:           meta.SourceHash,
		Unstubbed:            meta.Unstubbed,
		BackendCompiled:      meta.BackendCompiled,
		HasStubbedTheorems:   meta.HasStubbedTheorems,
		SorryCount:           meta.SorryCount,
		SorryDecls:           sorryDecls,
		WarningCount:         meta.WarningCount,
		Diagnostics:          diags,
	}, true
}

func metaMatchesModule(
	meta *FastModuleMeta,
	pm *PlannedModule,
	upExpDigest string,
	upExpComplete bool,
	upAxDigest string,
	upAxComplete bool,
) bool {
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
	if !upExpComplete || meta.UpstreamExportsDigest != upExpDigest {
		return false
	}
	if pm.InspectsAxioms {
		if !upAxComplete || meta.UpstreamAxiomsDigest != upAxDigest {
			return false
		}
	}
	if pm.NeedsBackendCompile && !meta.BackendCompiled {
		return false
	}
	if pm.RequireUnstubbed && (!meta.Unstubbed || meta.HasStubbedTheorems) {
		return false
	}
	if meta.TrackedInputsDigest != pm.TrackedInputsDigest ||
		!trackedAssetsEqual(meta.TrackedAssets, pm.TrackedAssets) ||
		!maps.Equal(meta.TrackedEnvVars, pm.TrackedEnvVars) {
		return false
	}
	return meta.OleanExportHash != "" && meta.AxiomDigest != ""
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
