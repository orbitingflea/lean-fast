package workspace

import (
	"encoding/json"
	"io"
	"maps"
	"os"
	"path/filepath"
	"sort"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/leanlex"
)

// ModuleBaseline records the last successfully verified export and axiom hashes for a module.
type ModuleBaseline struct {
	OleanExportHash      string            `json:"olean_export_hash,omitempty"`
	PrivateExportHash    string            `json:"private_export_hash,omitempty"`
	AxiomDigest          string            `json:"axiom_digest,omitempty"`
	PrivateExportDeps    map[string]bool   `json:"private_export_deps,omitempty"`
	UpstreamExportHashes map[string]string `json:"upstream_export_hashes,omitempty"`
	UpstreamAxiomDigests map[string]string `json:"upstream_axiom_digests,omitempty"`
}

// effectivePrivateExportHash returns the private export hash when present, falling back to OleanExportHash.
func (b ModuleBaseline) effectivePrivateExportHash() string {
	if b.PrivateExportHash != "" {
		return b.PrivateExportHash
	}
	return b.OleanExportHash
}

// BaselineStore persists per-worktree `last_hashes.json` baselines. It is not
// safe for concurrent use; each Check call owns one and uses it serially.
type BaselineStore struct {
	wtDir   string
	wtStamp fsutil.StrictFileStamp
	hasWT   bool
	wtData  map[string]ModuleBaseline
}

// NewBaselineStore initializes a BaselineStore.
func NewBaselineStore() *BaselineStore {
	return &BaselineStore{}
}

func (b *BaselineStore) readFile(overlayRootDir string) map[string]ModuleBaseline {
	if overlayRootDir == "" {
		return nil
	}
	raw, err := os.ReadFile(filepath.Join(overlayRootDir, "last_hashes.json"))
	if err != nil {
		return nil
	}
	var m map[string]ModuleBaseline
	if json.Unmarshal(raw, &m) != nil {
		return nil
	}
	return m
}

func (b *BaselineStore) loadWorktree(wtRootDir string) map[string]ModuleBaseline {
	if wtRootDir == "" {
		return nil
	}
	p := filepath.Join(wtRootDir, "last_hashes.json")
	st, err := os.Stat(p)
	if err != nil || st.IsDir() {
		b.wtDir = wtRootDir
		b.hasWT = false
		b.wtData = nil
		return nil
	}
	stamp, hasStamp := fsutil.StrictStampFromStat(st)
	if hasStamp && b.hasWT && b.wtDir == wtRootDir && b.wtStamp == stamp {
		return b.wtData
	}
	f, err := os.Open(p)
	if err != nil {
		b.wtDir = wtRootDir
		b.hasWT = false
		b.wtData = nil
		return nil
	}
	defer func() { _ = f.Close() }()
	fdSt, sErr := f.Stat()
	raw, rErr := io.ReadAll(f)
	var m map[string]ModuleBaseline
	if rErr != nil || json.Unmarshal(raw, &m) != nil || m == nil {
		b.wtDir = wtRootDir
		b.hasWT = false
		b.wtData = nil
		return nil
	}
	b.wtDir = wtRootDir
	b.wtData = m
	if sErr == nil {
		if fdStamp, ok := fsutil.StrictStampFromStat(fdSt); ok {
			b.wtStamp = fdStamp
			b.hasWT = true
			return m
		}
	}
	b.hasWT = false
	return m
}

// Load merges the donor worktree baseline (if compatible) with the current worktree's baseline.
func (b *BaselineStore) Load(layout *ProjectLayout) map[string]ModuleBaseline {
	out := make(map[string]ModuleBaseline)
	if layout == nil {
		return out
	}
	wtRootDir := string(layout.OverlayRoot)
	if layout.DonorOverlayLib != "" {
		donorRootDir := filepath.Dir(filepath.Dir(string(layout.DonorOverlayLib)))
		if donorRootDir != "" && donorRootDir != wtRootDir {
			for k, v := range b.readFile(donorRootDir) {
				out[k] = v
			}
		}
	}
	for k, v := range b.loadWorktree(wtRootDir) {
		out[k] = v
	}
	return out
}

// computeHasPrivateModuleImport reports, for each module in plan, whether its
// local dependency closure contains a `module` file with a non-exported local
// import. A non-`module` without such an import hashes every transitive
// dependency into its OleanExportHash, so downstream baselines only need to
// record the direct dependency rather than repeating its transitive closure.
func computeHasPrivateModuleImport(plan *CheckPlan, planByMod map[string]*PlannedModule) map[string]bool {
	out := make(map[string]bool, len(planByMod))
	for _, lvl := range plan.Levels {
		for i := range lvl {
			pm := &lvl[i]
			has := false
			if pm.Header.IsModule {
				for _, imp := range pm.Header.Imports {
					if !imp.IsExported {
						if _, isLocal := planByMod[imp.Module]; isLocal {
							has = true
							break
						}
					}
				}
			}
			if !has {
				for _, d := range pm.LocalDeps {
					if out[d] {
						has = true
						break
					}
				}
			}
			if has {
				out[pm.Module] = true
			}
		}
	}
	return out
}

// buildModuleBaselineDeps returns the minimal private-export frontier and
// upstream export hash map for pm: always every direct local dependency, plus
// any transitive private-export dependency not already covered by a resolved
// direct dependency whose recorded export hash includes that dependency's
// private export.
func buildModuleBaselineDeps(
	pm *PlannedModule,
	planByMod map[string]*PlannedModule,
	resolved map[string]ResolvedModuleArtifact,
	hasPrivModImp map[string]bool,
) (map[string]bool, map[string]string) {
	var coverers []*PlannedModule
	allDirectCover := len(pm.LocalDeps) > 0
	for _, d := range pm.LocalDeps {
		dr, okRes := resolved[d]
		uNode, okNode := planByMod[d]
		if !okRes || !okNode || EffectiveUpstreamExportHash(pm, d, dr) == "" {
			allDirectCover = false
			continue
		}
		if pm.Header.IsModule {
			if pm.PrivateExportDeps[d] {
				if uNode.Header.IsModule || !hasPrivModImp[d] {
					coverers = append(coverers, uNode)
				} else {
					allDirectCover = false
				}
			}
		} else {
			if uNode.Header.IsModule {
				// A `module` direct dep only hashes its own PrivateExportDeps,
				// not plain `public import` / `import` deps that non-`module` pm
				// observes privately.
				allDirectCover = false
				if len(uNode.PrivateExportDeps) > 0 {
					coverers = append(coverers, uNode)
				}
			} else if !hasPrivModImp[d] {
				coverers = append(coverers, uNode)
			} else {
				allDirectCover = false
			}
		}
	}

	var privDeps map[string]bool
	var upExp map[string]string
	addDep := func(d string, isPriv bool) {
		if isPriv {
			if privDeps == nil {
				privDeps = make(map[string]bool, len(pm.LocalDeps))
			}
			privDeps[d] = true
		}
		if dr, ok := resolved[d]; ok {
			if h := EffectiveUpstreamExportHash(pm, d, dr); h != "" {
				if upExp == nil {
					upExp = make(map[string]string, len(pm.LocalDeps))
				}
				upExp[d] = h
			}
		}
	}

	for _, d := range pm.LocalDeps {
		addDep(d, pm.PrivateExportDeps[d])
	}

	if !allDirectCover && len(pm.PrivateExportDeps) > 0 {
		directSet := make(map[string]bool, len(pm.LocalDeps))
		for _, d := range pm.LocalDeps {
			directSet[d] = true
		}
		for d, isPriv := range pm.PrivateExportDeps {
			if !isPriv || directSet[d] {
				continue
			}
			covered := false
			for _, uNode := range coverers {
				if uNode.PrivateExportDeps[d] {
					covered = true
					break
				}
			}
			if !covered {
				addDep(d, true)
			}
		}
	}
	return privDeps, upExp
}

func moduleBaselineEqual(a, b ModuleBaseline) bool {
	return a.OleanExportHash == b.OleanExportHash &&
		a.PrivateExportHash == b.PrivateExportHash &&
		a.AxiomDigest == b.AxiomDigest &&
		maps.Equal(a.PrivateExportDeps, b.PrivateExportDeps) &&
		maps.Equal(a.UpstreamExportHashes, b.UpstreamExportHashes) &&
		maps.Equal(a.UpstreamAxiomDigests, b.UpstreamAxiomDigests)
}

// Update persists updated baseline hashes for every module in okMods checked during a wave.
func (b *BaselineStore) Update(
	layout *ProjectLayout,
	plan *CheckPlan,
	okMods map[string]bool,
	resolved map[string]ResolvedModuleArtifact,
) {
	if layout == nil || plan == nil || len(resolved) == 0 || len(okMods) == 0 {
		return
	}
	wtRootDir := string(layout.OverlayRoot)
	if wtRootDir == "" {
		return
	}
	p := filepath.Join(wtRootDir, "last_hashes.json")
	existing := b.loadWorktree(wtRootDir)
	if existing == nil {
		existing = make(map[string]ModuleBaseline, len(okMods))
	}

	totalMods := 0
	for _, lvl := range plan.Levels {
		totalMods += len(lvl)
	}
	planByMod := make(map[string]*PlannedModule, totalMods)
	for _, lvl := range plan.Levels {
		for i := range lvl {
			pm := &lvl[i]
			planByMod[pm.Module] = pm
		}
	}
	hasPrivModImp := computeHasPrivateModuleImport(plan, planByMod)

	changed := false
	for _, lvl := range plan.Levels {
		for i := range lvl {
			pm := &lvl[i]
			if !okMods[pm.Module] {
				continue
			}
			res, ok := resolved[pm.Module]
			if !ok {
				continue
			}
			privDeps, upExp := buildModuleBaselineDeps(pm, planByMod, resolved, hasPrivModImp)
			var upAx map[string]string
			if pm.InspectsAxioms || (!pm.HasAnalysis && leanlex.AnalyzeSource(pm.Source).InspectsAxioms) {
				upAx = BuildUpstreamAxiomDigests(pm.TransitiveDeps, resolved)
			}
			next := ModuleBaseline{
				OleanExportHash:      res.OleanExportHash,
				PrivateExportHash:    res.effectivePrivateExportHash(),
				AxiomDigest:          res.AxiomDigest,
				PrivateExportDeps:    privDeps,
				UpstreamExportHashes: upExp,
				UpstreamAxiomDigests: upAx,
			}
			if prev, hadPrev := existing[pm.Module]; !hadPrev || !moduleBaselineEqual(prev, next) {
				existing[pm.Module] = next
				changed = true
			}
		}
	}
	if !changed {
		return
	}
	if err := fsutil.WriteJSONAtomic(p, existing); err != nil {
		b.hasWT = false
		b.wtData = nil
		return
	}
	b.wtDir = wtRootDir
	b.wtData = existing
	if st, err := os.Stat(p); err == nil {
		if stamp, ok := fsutil.StrictStampFromStat(st); ok {
			b.wtStamp = stamp
			b.hasWT = true
			return
		}
	}
	b.hasWT = false
}

// BuildUpstreamAxiomDigests builds a snapshot map of transitive dependency axiom digests.
func BuildUpstreamAxiomDigests(transDeps []string, resolved map[string]ResolvedModuleArtifact) map[string]string {
	if len(transDeps) == 0 {
		return nil
	}
	out := make(map[string]string, len(transDeps))
	for _, td := range transDeps {
		if r, ok := resolved[td]; ok && r.AxiomDigest != "" {
			out[td] = r.AxiomDigest
		}
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

// WorkspaceModuleNode identifies a Lean module and its file path in the workspace.
type WorkspaceModuleNode struct {
	Module  string
	AbsFile string
}

// WorkspaceReverseDeps maps workspace modules to their reverse importers, parsed headers, and axiom inspectors.
// Its maps are read-only once constructed; it is not safe for concurrent use.
type WorkspaceReverseDeps struct {
	RevImporters   map[string][]WorkspaceModuleNode
	InspectsAxioms map[string]bool
	Headers        map[string]ParsedHeader

	accessIdx *importAccessIndex
}

type revImpEdge struct {
	id   int
	node WorkspaceModuleNode
}

// importAccessIndex stores a compact integer-indexed reverse graph derived lazily from
// WorkspaceReverseDeps. In computeImportAccess, states[target].ImportAll is true for consumer iff
// both consumer and target are in Headers and either:
//   - consumer is a `module` file with a non-empty directed path of ImportAll edges to target in Headers, or
//   - consumer is a non-`module` file with any non-empty directed path to target in Headers.
type importAccessIndex struct {
	modToID              map[string]int
	inHeaders            []bool
	isModule             []bool
	inspectsAxioms       []bool
	revPriv              [][]int        // reverse ImportAll edges within Headers
	revAll               [][]int        // reverse all edges within Headers (nil when !hasNonModule)
	revImp               [][]revImpEdge // integer-indexed copy of RevImporters
	nodeByID             []WorkspaceModuleNode
	hasNonModule         bool
	hasAnyAxiomInspector bool
	headersInRev         bool
	uniqueNodePerMod     bool
}

func (w *WorkspaceReverseDeps) getAccessIndex() *importAccessIndex {
	if w.accessIdx != nil {
		return w.accessIdx
	}
	idx := buildImportAccessIndex(w)
	w.accessIdx = idx
	return idx
}

func buildImportAccessIndex(w *WorkspaceReverseDeps) *importAccessIndex {
	capHint := len(w.Headers)
	if len(w.RevImporters) > capHint {
		capHint = len(w.RevImporters)
	}
	modToID := make(map[string]int, capHint)
	intern := func(mod string) int {
		if id, ok := modToID[mod]; ok {
			return id
		}
		id := len(modToID)
		modToID[mod] = id
		return id
	}

	hasNonModule := false
	for mod, hdr := range w.Headers {
		intern(mod)
		if !hdr.IsModule {
			hasNonModule = true
		}
	}
	for mod, nodes := range w.RevImporters {
		intern(mod)
		for _, n := range nodes {
			intern(n.Module)
		}
	}

	n := len(modToID)
	inHeaders := make([]bool, n)
	isModule := make([]bool, n)
	inspectsAxioms := make([]bool, n)
	revPriv := make([][]int, n)
	var revAll [][]int
	if hasNonModule {
		revAll = make([][]int, n)
	}
	revImp := make([][]revImpEdge, n)
	nodeByID := make([]WorkspaceModuleNode, n)
	hasNode := make([]bool, n)
	uniqueNodePerMod := true

	for mod, hdr := range w.Headers {
		id := modToID[mod]
		inHeaders[id] = true
		isModule[id] = hdr.IsModule
	}
	hasAnyAxiomInspector := false
	for mod, yes := range w.InspectsAxioms {
		if !yes {
			continue
		}
		if id, ok := modToID[mod]; ok {
			inspectsAxioms[id] = true
			hasAnyAxiomInspector = true
		}
	}

	for mod, nodes := range w.RevImporters {
		if len(nodes) == 0 {
			continue
		}
		id := modToID[mod]
		edges := make([]revImpEdge, len(nodes))
		for i, node := range nodes {
			nid := modToID[node.Module]
			edges[i] = revImpEdge{id: nid, node: node}
			if !hasNode[nid] {
				hasNode[nid] = true
				nodeByID[nid] = node
			} else if nodeByID[nid] != node {
				uniqueNodePerMod = false
			}
		}
		revImp[id] = edges
	}

	seenPriv := make([]int, n)
	var seenAll []int
	if hasNonModule {
		seenAll = make([]int, n)
	}
	for mod, hdr := range w.Headers {
		u := modToID[mod]
		stamp := u + 1
		for _, imp := range hdr.Imports {
			v, ok := modToID[imp.Module]
			if !ok || !inHeaders[v] {
				continue
			}
			if imp.ImportAll && seenPriv[v] != stamp {
				seenPriv[v] = stamp
				revPriv[v] = append(revPriv[v], u)
			}
			if hasNonModule && seenAll[v] != stamp {
				seenAll[v] = stamp
				revAll[v] = append(revAll[v], u)
			}
		}
	}

	headersInRev := uniqueNodePerMod
	if headersInRev {
		inRevStamp := make([]int, n)
		checkGraph := revPriv
		if hasNonModule {
			checkGraph = revAll
		}
		for v := 0; v < n && headersInRev; v++ {
			if !inHeaders[v] || len(checkGraph[v]) == 0 {
				continue
			}
			stamp := v + 1
			for _, e := range revImp[v] {
				inRevStamp[e.id] = stamp
			}
			for _, u := range checkGraph[v] {
				if u != v && inRevStamp[u] != stamp {
					headersInRev = false
					break
				}
			}
		}
	}

	return &importAccessIndex{
		modToID:              modToID,
		inHeaders:            inHeaders,
		isModule:             isModule,
		inspectsAxioms:       inspectsAxioms,
		revPriv:              revPriv,
		revAll:               revAll,
		revImp:               revImp,
		nodeByID:             nodeByID,
		hasNonModule:         hasNonModule,
		hasAnyAxiomInspector: hasAnyAxiomInspector,
		headersInRev:         headersInRev,
		uniqueNodePerMod:     uniqueNodePerMod,
	}
}

func canReachReverse(rev [][]int, startID, wantID int) bool {
	direct := rev[startID]
	if len(direct) == 0 {
		return false
	}
	visited := make([]bool, len(rev))
	queue := make([]int, 0, len(direct))
	for _, u := range direct {
		if u == wantID {
			return true
		}
		if !visited[u] {
			visited[u] = true
			queue = append(queue, u)
		}
	}
	for head := 0; head < len(queue); head++ {
		cur := queue[head]
		for _, nxt := range rev[cur] {
			if nxt == wantID {
				return true
			}
			if !visited[nxt] {
				visited[nxt] = true
				queue = append(queue, nxt)
			}
		}
	}
	return false
}

func markReverseReachable(rev [][]int, startID int, stamp []uint32, gen uint32, queue []int) []int {
	queue = queue[:0]
	for _, u := range rev[startID] {
		if stamp[u] != gen {
			stamp[u] = gen
			queue = append(queue, u)
		}
	}
	for head := 0; head < len(queue); head++ {
		cur := queue[head]
		for _, nxt := range rev[cur] {
			if stamp[nxt] != gen {
				stamp[nxt] = gen
				queue = append(queue, nxt)
			}
		}
	}
	return queue
}

func nextEpoch(gen *uint32, stamp []uint32) uint32 {
	*gen++
	if *gen == 0 {
		clear(stamp)
		*gen = 1
	}
	return *gen
}

// buildWorkspaceReverseDeps scans all workspace Lean files to construct reverse importer edges.
func buildWorkspaceReverseDeps(layout *ProjectLayout) (*WorkspaceReverseDeps, error) {
	if layout == nil || layout.ProjectRoot == "" || (layout.PackageName == "" && len(layout.Libs) == 0) {
		return &WorkspaceReverseDeps{
			RevImporters:   map[string][]WorkspaceModuleNode{},
			InspectsAxioms: map[string]bool{},
			Headers:        map[string]ParsedHeader{},
		}, nil
	}
	files, err := EnumerateWorkspaceLeanFiles(layout, layout.ProjectRoot, false)
	if err != nil {
		return nil, err
	}
	rev := make(map[string][]WorkspaceModuleNode)
	seenEdge := make(map[string]map[string]bool)
	inspects := make(map[string]bool, len(files))
	headers := make(map[string]ParsedHeader, len(files))
	for _, f := range files {
		clean := filepath.Clean(f)
		src, rErr := os.ReadFile(clean)
		if rErr != nil {
			continue
		}
		mod, _ := MapFileToModule(layout, clean)
		if mod == "" {
			continue
		}
		if leanlex.AnalyzeSource(src).InspectsAxioms {
			inspects[mod] = true
		}
		hdr, hErr := leanlex.ScanHeader(src)
		if hErr != nil {
			continue
		}
		headers[mod] = hdr
		node := WorkspaceModuleNode{Module: mod, AbsFile: clean}
		for _, imp := range hdr.Imports {
			if imp.Module == "" || imp.Module == mod {
				continue
			}
			mSeen := seenEdge[imp.Module]
			if mSeen == nil {
				mSeen = make(map[string]bool)
				seenEdge[imp.Module] = mSeen
			}
			if !mSeen[mod] {
				mSeen[mod] = true
				rev[imp.Module] = append(rev[imp.Module], node)
			}
		}
	}
	for k := range rev {
		sortWorkspaceModuleNodes(rev[k])
	}
	return &WorkspaceReverseDeps{
		RevImporters:   rev,
		InspectsAxioms: inspects,
		Headers:        headers,
	}, nil
}

func sortWorkspaceModuleNodes(nodes []WorkspaceModuleNode) {
	sort.Slice(nodes, func(i, j int) bool {
		if nodes[i].Module != nodes[j].Module {
			return nodes[i].Module < nodes[j].Module
		}
		return nodes[i].AbsFile < nodes[j].AbsFile
	})
}

// usesPrivateExport reports whether consumerMod observes targetMod's private/`import all` environment.
func (w *WorkspaceReverseDeps) usesPrivateExport(consumerMod, targetMod string) bool {
	if w == nil || len(w.Headers) == 0 {
		return false
	}
	idx := w.getAccessIndex()
	cID, okC := idx.modToID[consumerMod]
	if !okC || !idx.inHeaders[cID] {
		return false
	}
	tID, okT := idx.modToID[targetMod]
	if !okT || !idx.inHeaders[tID] {
		return false
	}
	if idx.isModule[cID] {
		return canReachReverse(idx.revPriv, tID, cID)
	}
	return canReachReverse(idx.revAll, tID, cID)
}

// directImporters returns all workspace modules that directly import mod.
func (w *WorkspaceReverseDeps) directImporters(mod string) []WorkspaceModuleNode {
	if w == nil {
		return nil
	}
	return w.RevImporters[mod]
}

// transitiveAxiomInspectors returns all transitive reverse importers that contain axiom queries.
func (w *WorkspaceReverseDeps) transitiveAxiomInspectors(rootMod string) []WorkspaceModuleNode {
	if w == nil || len(w.RevImporters) == 0 {
		return nil
	}
	idx := w.getAccessIndex()
	if !idx.hasAnyAxiomInspector {
		return nil
	}
	rootID, ok := idx.modToID[rootMod]
	if !ok || len(idx.revImp[rootID]) == 0 {
		return nil
	}
	visited := make([]bool, len(idx.inHeaders))
	visited[rootID] = true
	queue := append([]revImpEdge(nil), idx.revImp[rootID]...)
	var out []WorkspaceModuleNode
	for head := 0; head < len(queue); head++ {
		cur := queue[head]
		if visited[cur.id] {
			continue
		}
		visited[cur.id] = true
		if idx.inspectsAxioms[cur.id] {
			out = append(out, cur.node)
		}
		for _, nxt := range idx.revImp[cur.id] {
			if !visited[nxt.id] {
				queue = append(queue, nxt)
			}
		}
	}
	sortWorkspaceModuleNodes(out)
	return out
}

// privateImporters returns all transitive reverse importers that observe rootMod's private/`import all` environment.
func (w *WorkspaceReverseDeps) privateImporters(rootMod string) []WorkspaceModuleNode {
	if w == nil || len(w.RevImporters) == 0 || len(w.Headers) == 0 {
		return nil
	}
	idx := w.getAccessIndex()
	rootID, ok := idx.modToID[rootMod]
	if !ok || !idx.inHeaders[rootID] {
		return nil
	}
	if !idx.hasNonModule && len(idx.revPriv[rootID]) == 0 {
		return nil
	}

	n := len(idx.inHeaders)
	privStamp := make([]uint32, n)
	privNodes := markReverseReachable(idx.revPriv, rootID, privStamp, 1, nil)
	var allStamp []uint32
	var allNodes []int
	if idx.hasNonModule {
		allStamp = make([]uint32, n)
		allNodes = markReverseReachable(idx.revAll, rootID, allStamp, 1, nil)
	}

	var out []WorkspaceModuleNode
	if idx.headersInRev && idx.uniqueNodePerMod {
		if !idx.hasNonModule {
			for _, u := range privNodes {
				if u != rootID {
					out = append(out, idx.nodeByID[u])
				}
			}
		} else {
			for _, u := range allNodes {
				if u != rootID && (!idx.isModule[u] || privStamp[u] == 1) {
					out = append(out, idx.nodeByID[u])
				}
			}
		}
		sortWorkspaceModuleNodes(out)
		return out
	}

	visited := make([]bool, n)
	visited[rootID] = true
	queue := append([]revImpEdge(nil), idx.revImp[rootID]...)
	for head := 0; head < len(queue); head++ {
		cur := queue[head]
		if visited[cur.id] {
			continue
		}
		visited[cur.id] = true
		if idx.inHeaders[cur.id] {
			if idx.isModule[cur.id] {
				if privStamp[cur.id] == 1 {
					out = append(out, cur.node)
				}
			} else if allStamp != nil && allStamp[cur.id] == 1 {
				out = append(out, cur.node)
			}
		}
		for _, nxt := range idx.revImp[cur.id] {
			if !visited[nxt.id] {
				queue = append(queue, nxt)
			}
		}
	}
	sortWorkspaceModuleNodes(out)
	return out
}

type waveRippleItem struct {
	mod                string
	res                ResolvedModuleArtifact
	privExp            string
	unbaselinedSelf    bool
	expChangedSelf     bool
	privExpChangedSelf bool
	axChangedSelf      bool
}

type staleCheckState struct {
	expHash      string
	privExpHash  string
	axDigest     string
	needExp      bool
	needPrivExp  bool
	needAx       bool
	expStale     bool
	privExpStale bool
	axStale      bool
}

type rippleScratch struct {
	privStamp []uint32
	privGen   uint32
	allStamp  []uint32
	allGen    uint32
	bfsStamp  []uint32
	bfsGen    uint32
	privQueue []int
	allQueue  []int
	bfsQueue  []revImpEdge
}

func (s *rippleScratch) walkRevImp(idx *importAccessIndex, rootID int, visit func(revImpEdge)) {
	if len(idx.revImp[rootID]) == 0 {
		return
	}
	bfsGen := nextEpoch(&s.bfsGen, s.bfsStamp)
	s.bfsStamp[rootID] = bfsGen
	s.bfsQueue = append(s.bfsQueue[:0], idx.revImp[rootID]...)
	for head := 0; head < len(s.bfsQueue); head++ {
		cur := s.bfsQueue[head]
		if s.bfsStamp[cur.id] == bfsGen {
			continue
		}
		s.bfsStamp[cur.id] = bfsGen
		visit(cur)
		for _, nxt := range idx.revImp[cur.id] {
			if s.bfsStamp[nxt.id] != bfsGen {
				s.bfsQueue = append(s.bfsQueue, nxt)
			}
		}
	}
}

func detectStaleBaselineChildren(
	preBaseline map[string]ModuleBaseline,
	needExpCheck map[string]*staleCheckState,
	needAxCheck map[string]*staleCheckState,
) {
	if len(needExpCheck) == 0 && len(needAxCheck) == 0 {
		return
	}
	checkExpEntry := func(bMod ModuleBaseline, dep string, oldExp string, st *staleCheckState) {
		if oldExp == "" {
			return
		}
		if bMod.PrivateExportDeps[dep] {
			if st.needPrivExp && oldExp != st.privExpHash {
				st.privExpStale = true
				st.needPrivExp = false
				if !st.needExp {
					delete(needExpCheck, dep)
				}
			}
		} else if st.needExp && oldExp != st.expHash {
			st.expStale = true
			st.needExp = false
			if !st.needPrivExp {
				delete(needExpCheck, dep)
			}
		}
	}
	for _, bMod := range preBaseline {
		if len(needExpCheck) > 0 && len(bMod.UpstreamExportHashes) > 0 {
			if len(bMod.UpstreamExportHashes) <= len(needExpCheck) {
				for dep, oldExp := range bMod.UpstreamExportHashes {
					if st := needExpCheck[dep]; st != nil {
						checkExpEntry(bMod, dep, oldExp, st)
					}
				}
			} else {
				for dep, st := range needExpCheck {
					if oldExp := bMod.UpstreamExportHashes[dep]; oldExp != "" {
						checkExpEntry(bMod, dep, oldExp, st)
					}
				}
			}
		}
		if len(needAxCheck) > 0 && len(bMod.UpstreamAxiomDigests) > 0 {
			if len(bMod.UpstreamAxiomDigests) <= len(needAxCheck) {
				for dep, oldAx := range bMod.UpstreamAxiomDigests {
					if oldAx == "" {
						continue
					}
					if st := needAxCheck[dep]; st != nil && oldAx != st.axDigest {
						st.axStale = true
						st.needAx = false
						delete(needAxCheck, dep)
					}
				}
			} else {
				for dep, st := range needAxCheck {
					if oldAx := bMod.UpstreamAxiomDigests[dep]; oldAx != "" && oldAx != st.axDigest {
						st.axStale = true
						st.needAx = false
						delete(needAxCheck, dep)
					}
				}
			}
		}
		if len(needExpCheck) == 0 && len(needAxCheck) == 0 {
			break
		}
	}
}

// NextRippleTargets determines downstream modules needing verification because a wave altered an
// export signature, altered an axiom digest, or modified an unbaselined cold target.
func NextRippleTargets(
	plan *CheckPlan,
	preBaseline map[string]ModuleBaseline,
	waveResolved map[string]ResolvedModuleArtifact,
	revDepsPtr **WorkspaceReverseDeps,
	alreadyPromoted map[string]bool,
) ([]string, []string, error) {
	if len(waveResolved) == 0 {
		return nil, nil, nil
	}

	waveItems := make([]waveRippleItem, 0, len(waveResolved))
	staleBuf := make([]staleCheckState, 0, len(waveResolved))
	var staleByMod map[string]*staleCheckState
	var needExpCheck map[string]*staleCheckState
	var needAxCheck map[string]*staleCheckState
	getStaleState := func(mod string, res ResolvedModuleArtifact, privExp string) *staleCheckState {
		if staleByMod == nil {
			staleByMod = make(map[string]*staleCheckState, len(waveResolved))
		}
		if st := staleByMod[mod]; st != nil {
			return st
		}
		staleBuf = append(staleBuf, staleCheckState{
			expHash:     res.OleanExportHash,
			privExpHash: privExp,
			axDigest:    res.AxiomDigest,
		})
		st := &staleBuf[len(staleBuf)-1]
		staleByMod[mod] = st
		return st
	}

	for _, lvl := range plan.Levels {
		for _, pm := range lvl {
			res, ok := waveResolved[pm.Module]
			if !ok {
				continue
			}
			prev, hasPrev := preBaseline[pm.Module]
			unbaselinedSelf := !hasPrev && pm.IsTarget
			expChangedSelf := hasPrev && prev.OleanExportHash != res.OleanExportHash
			privExp := res.effectivePrivateExportHash()
			privExpChangedSelf := hasPrev && prev.effectivePrivateExportHash() != privExp
			axChangedSelf := hasPrev && prev.AxiomDigest != res.AxiomDigest

			waveItems = append(waveItems, waveRippleItem{
				mod:                pm.Module,
				res:                res,
				privExp:            privExp,
				unbaselinedSelf:    unbaselinedSelf,
				expChangedSelf:     expChangedSelf,
				privExpChangedSelf: privExpChangedSelf,
				axChangedSelf:      axChangedSelf,
			})

			if len(preBaseline) > 0 {
				wantExp := !unbaselinedSelf && !expChangedSelf
				wantPrivExp := !unbaselinedSelf && !privExpChangedSelf
				wantAx := !unbaselinedSelf && !axChangedSelf
				if wantExp || wantPrivExp || wantAx {
					st := getStaleState(pm.Module, res, privExp)
					if wantExp || wantPrivExp {
						st.needExp = st.needExp || wantExp
						st.needPrivExp = st.needPrivExp || wantPrivExp
						if needExpCheck == nil {
							needExpCheck = make(map[string]*staleCheckState, len(waveResolved))
						}
						needExpCheck[pm.Module] = st
					}
					if wantAx {
						st.needAx = true
						if needAxCheck == nil {
							needAxCheck = make(map[string]*staleCheckState, len(waveResolved))
						}
						needAxCheck[pm.Module] = st
					}
				}
			}
		}
	}

	if len(waveItems) == 0 {
		return nil, nil, nil
	}

	detectStaleBaselineChildren(preBaseline, needExpCheck, needAxCheck)

	var (
		promotedFiles map[string]bool
		nodes         []WorkspaceModuleNode
		idx           *importAccessIndex
		skipID        []bool
		scratch       rippleScratch
	)
	ensureIndex := func() (*importAccessIndex, error) {
		if idx != nil {
			return idx, nil
		}
		rd := *revDepsPtr
		if rd == nil {
			var err error
			rd, err = buildWorkspaceReverseDeps(plan.Layout)
			if err != nil {
				return nil, err
			}
			*revDepsPtr = rd
		}
		idx = rd.getAccessIndex()
		n := len(idx.inHeaders)
		promotedFiles = make(map[string]bool)
		skipID = make([]bool, n)
		for m, yes := range alreadyPromoted {
			if yes {
				if id, ok := idx.modToID[m]; ok {
					skipID[id] = true
				}
			}
		}
		for m := range waveResolved {
			if id, ok := idx.modToID[m]; ok {
				skipID[id] = true
			}
		}
		scratch.privStamp = make([]uint32, n)
		if idx.hasNonModule {
			scratch.allStamp = make([]uint32, n)
		}
		scratch.bfsStamp = make([]uint32, n)
		return idx, nil
	}

	addNode := func(depID int, n WorkspaceModuleNode) {
		if alreadyPromoted[n.Module] || promotedFiles[n.AbsFile] {
			return
		}
		promotedFiles[n.AbsFile] = true
		if depID >= 0 && idx.uniqueNodePerMod {
			skipID[depID] = true
		}
		nodes = append(nodes, n)
	}

	for _, item := range waveItems {
		var expStale, privExpStale, axStale bool
		if st := staleByMod[item.mod]; st != nil {
			expStale = st.expStale
			privExpStale = st.privExpStale
			axStale = st.axStale
		}
		needPub := item.unbaselinedSelf || item.expChangedSelf || expStale
		needPriv := item.unbaselinedSelf || item.privExpChangedSelf || privExpStale
		needAx := item.unbaselinedSelf || item.axChangedSelf || axStale
		if !needPub && !needPriv && !needAx {
			continue
		}

		curIdx, err := ensureIndex()
		if err != nil {
			return nil, nil, err
		}
		rootID, hasRoot := curIdx.modToID[item.mod]
		if !hasRoot {
			continue
		}

		promoteNode := func(depID int, dep WorkspaceModuleNode, changedSelf bool, curDigest string, checkAxiom bool) {
			if skipID[depID] {
				return
			}
			if !curIdx.uniqueNodePerMod && promotedFiles[dep.AbsFile] {
				return
			}
			if bDep, ok := preBaseline[dep.Module]; ok {
				var oldDigest string
				if checkAxiom {
					oldDigest = bDep.UpstreamAxiomDigests[item.mod]
				} else {
					oldDigest = bDep.UpstreamExportHashes[item.mod]
				}
				if curDigest != "" && oldDigest == curDigest {
					return
				}
				addNode(depID, dep)
				return
			}
			if changedSelf || item.unbaselinedSelf {
				addNode(depID, dep)
			}
		}

		computedPriv := false
		computedAll := false
		ensurePriv := func() {
			if computedPriv {
				return
			}
			computedPriv = true
			gen := nextEpoch(&scratch.privGen, scratch.privStamp)
			scratch.privQueue = markReverseReachable(curIdx.revPriv, rootID, scratch.privStamp, gen, scratch.privQueue)
		}
		ensureAll := func() {
			if computedAll {
				return
			}
			computedAll = true
			gen := nextEpoch(&scratch.allGen, scratch.allStamp)
			scratch.allQueue = markReverseReachable(curIdx.revAll, rootID, scratch.allStamp, gen, scratch.allQueue)
		}
		isPrivConsumer := func(id int) bool {
			if !curIdx.inHeaders[rootID] || !curIdx.inHeaders[id] {
				return false
			}
			if curIdx.isModule[id] {
				ensurePriv()
				return scratch.privStamp[id] == scratch.privGen
			}
			ensureAll()
			return scratch.allStamp[id] == scratch.allGen
		}

		if needPub {
			for _, edge := range curIdx.revImp[rootID] {
				if isPrivConsumer(edge.id) {
					continue
				}
				promoteNode(edge.id, edge.node, item.expChangedSelf, item.res.OleanExportHash, false)
			}
		}

		if needPriv && curIdx.inHeaders[rootID] && (curIdx.hasNonModule || len(curIdx.revPriv[rootID]) > 0) {
			ensurePriv()
			if curIdx.hasNonModule {
				ensureAll()
			}
			if curIdx.headersInRev && curIdx.uniqueNodePerMod {
				if !curIdx.hasNonModule {
					for _, u := range scratch.privQueue {
						if u != rootID {
							promoteNode(u, curIdx.nodeByID[u], item.privExpChangedSelf, item.privExp, false)
						}
					}
				} else {
					privGen := scratch.privGen
					for _, u := range scratch.allQueue {
						if u != rootID && (!curIdx.isModule[u] || scratch.privStamp[u] == privGen) {
							promoteNode(u, curIdx.nodeByID[u], item.privExpChangedSelf, item.privExp, false)
						}
					}
				}
			} else {
				privGen := scratch.privGen
				allGen := scratch.allGen
				scratch.walkRevImp(curIdx, rootID, func(cur revImpEdge) {
					if !curIdx.inHeaders[cur.id] {
						return
					}
					if curIdx.isModule[cur.id] {
						if scratch.privStamp[cur.id] == privGen {
							promoteNode(cur.id, cur.node, item.privExpChangedSelf, item.privExp, false)
						}
					} else if scratch.allStamp[cur.id] == allGen {
						promoteNode(cur.id, cur.node, item.privExpChangedSelf, item.privExp, false)
					}
				})
			}
		}

		if needAx && curIdx.hasAnyAxiomInspector {
			scratch.walkRevImp(curIdx, rootID, func(cur revImpEdge) {
				if curIdx.inspectsAxioms[cur.id] {
					promoteNode(cur.id, cur.node, item.axChangedSelf, item.res.AxiomDigest, true)
				}
			})
		}
	}

	if len(nodes) == 0 {
		return nil, nil, nil
	}
	sortWorkspaceModuleNodes(nodes)
	files := make([]string, len(nodes))
	mods := make([]string, len(nodes))
	for i, n := range nodes {
		files[i] = n.AbsFile
		mods[i] = n.Module
	}
	return files, mods, nil
}
