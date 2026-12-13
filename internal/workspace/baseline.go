package workspace

import (
	"encoding/json"
	"os"
	"path/filepath"
	"runtime"
	"sort"
	"sync"
	"sync/atomic"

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
type BaselineStore struct{}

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
	for k, v := range b.readFile(wtRootDir) {
		out[k] = v
	}
	return out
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
	existing := make(map[string]ModuleBaseline)
	if raw, err := os.ReadFile(p); err == nil {
		_ = json.Unmarshal(raw, &existing)
	}
	changed := false
	for _, lvl := range plan.Levels {
		for _, pm := range lvl {
			if !okMods[pm.Module] {
				continue
			}
			res, ok := resolved[pm.Module]
			if !ok {
				continue
			}
			var upExp map[string]string
			var privDeps map[string]bool
			expDeps := make(map[string]bool, len(pm.LocalDeps)+len(pm.PrivateExportDeps))
			for _, d := range pm.LocalDeps {
				expDeps[d] = true
			}
			for d, isPriv := range pm.PrivateExportDeps {
				if isPriv {
					expDeps[d] = true
					if privDeps == nil {
						privDeps = make(map[string]bool, len(pm.PrivateExportDeps))
					}
					privDeps[d] = true
				}
			}
			if len(expDeps) > 0 {
				upExp = make(map[string]string, len(expDeps))
				for d := range expDeps {
					if dr, ok := resolved[d]; ok {
						if h := EffectiveUpstreamExportHash(&pm, d, dr); h != "" {
							upExp[d] = h
						}
					}
				}
			}
			var upAx map[string]string
			if pm.InspectsAxioms || (!pm.HasAnalysis && leanlex.AnalyzeSource(pm.Source).InspectsAxioms) {
				upAx = BuildUpstreamAxiomDigests(pm.TransitiveDeps, resolved)
			}
			existing[pm.Module] = ModuleBaseline{
				OleanExportHash:      res.OleanExportHash,
				PrivateExportHash:    res.effectivePrivateExportHash(),
				AxiomDigest:          res.AxiomDigest,
				PrivateExportDeps:    privDeps,
				UpstreamExportHashes: upExp,
				UpstreamAxiomDigests: upAx,
			}
			changed = true
		}
	}
	if !changed {
		return
	}
	_ = fsutil.WriteJSONAtomic(p, existing)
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
type WorkspaceReverseDeps struct {
	RevImporters   map[string][]WorkspaceModuleNode
	InspectsAxioms map[string]bool
	Headers        map[string]ParsedHeader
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
	type scanResult struct {
		ok         bool
		mod        string
		clean      string
		hdr        ParsedHeader
		inspectsAx bool
	}
	results := make([]scanResult, len(files))
	if len(files) > 0 {
		workers := runtime.GOMAXPROCS(0)
		if workers > 16 {
			workers = 16
		}
		if workers > len(files) {
			workers = len(files)
		}
		if workers < 1 {
			workers = 1
		}
		var nextIdx atomic.Int64
		var wg sync.WaitGroup
		wg.Add(workers)
		for range workers {
			go func() {
				defer wg.Done()
				for {
					i := int(nextIdx.Add(1) - 1)
					if i >= len(files) {
						return
					}
					clean := filepath.Clean(files[i])
					mod, _ := MapFileToModule(layout, clean)
					if mod == "" {
						continue
					}
					src, rErr := os.ReadFile(clean)
					if rErr != nil {
						continue
					}
					hdr, hErr := leanlex.ScanHeader(src)
					if hErr != nil {
						continue
					}
					results[i] = scanResult{
						ok:         true,
						mod:        mod,
						clean:      clean,
						hdr:        hdr,
						inspectsAx: leanlex.InspectsAxioms(src),
					}
				}
			}()
		}
		wg.Wait()
	}

	rev := make(map[string][]WorkspaceModuleNode)
	seenEdge := make(map[string]map[string]bool)
	inspects := make(map[string]bool, len(files))
	headers := make(map[string]ParsedHeader, len(files))
	for _, r := range results {
		if !r.ok {
			continue
		}
		if r.inspectsAx {
			inspects[r.mod] = true
		}
		headers[r.mod] = r.hdr
		node := WorkspaceModuleNode{Module: r.mod, AbsFile: r.clean}
		for _, imp := range r.hdr.Imports {
			if imp.Module == "" || imp.Module == r.mod {
				continue
			}
			mSeen := seenEdge[imp.Module]
			if mSeen == nil {
				mSeen = make(map[string]bool)
				seenEdge[imp.Module] = mSeen
			}
			if !mSeen[r.mod] {
				mSeen[r.mod] = true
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
	hdr, ok := w.Headers[consumerMod]
	if !ok {
		return false
	}
	return computeImportAccess(hdr, w.Headers)[targetMod].ImportAll
}

// directImporters returns all workspace modules that directly import mod.
func (w *WorkspaceReverseDeps) directImporters(mod string) []WorkspaceModuleNode {
	if w == nil {
		return nil
	}
	return w.RevImporters[mod]
}

func (w *WorkspaceReverseDeps) transitiveMatchingImporters(rootMod string, pred func(WorkspaceModuleNode) bool) []WorkspaceModuleNode {
	if w == nil || len(w.RevImporters) == 0 {
		return nil
	}
	visited := map[string]bool{rootMod: true}
	queue := append([]WorkspaceModuleNode(nil), w.RevImporters[rootMod]...)
	var out []WorkspaceModuleNode
	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		if visited[cur.Module] {
			continue
		}
		visited[cur.Module] = true
		if pred(cur) {
			out = append(out, cur)
		}
		for _, nxt := range w.RevImporters[cur.Module] {
			if !visited[nxt.Module] {
				queue = append(queue, nxt)
			}
		}
	}
	sortWorkspaceModuleNodes(out)
	return out
}

// transitiveAxiomInspectors returns all transitive reverse importers that contain axiom queries.
func (w *WorkspaceReverseDeps) transitiveAxiomInspectors(rootMod string) []WorkspaceModuleNode {
	return w.transitiveMatchingImporters(rootMod, func(cur WorkspaceModuleNode) bool {
		return w.InspectsAxioms[cur.Module]
	})
}

// privateImporters returns all transitive reverse importers that observe rootMod's private/`import all` environment.
func (w *WorkspaceReverseDeps) privateImporters(rootMod string) []WorkspaceModuleNode {
	return w.transitiveMatchingImporters(rootMod, func(cur WorkspaceModuleNode) bool {
		return w.usesPrivateExport(cur.Module, rootMod)
	})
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
	return NextRippleTargetsWithBuilder(plan, preBaseline, waveResolved, revDepsPtr, alreadyPromoted, nil)
}

// NextRippleTargetsWithBuilder behaves like NextRippleTargets while invoking buildRevDeps
// lazily only when at least one resolved module requires reverse-dependency inspection.
func NextRippleTargetsWithBuilder(
	plan *CheckPlan,
	preBaseline map[string]ModuleBaseline,
	waveResolved map[string]ResolvedModuleArtifact,
	revDepsPtr **WorkspaceReverseDeps,
	alreadyPromoted map[string]bool,
	buildRevDeps func() (*WorkspaceReverseDeps, error),
) ([]string, []string, error) {
	if len(waveResolved) == 0 {
		return nil, nil, nil
	}
	promotedFiles := make(map[string]bool)
	var nodes []WorkspaceModuleNode
	ensureRevDeps := func() (*WorkspaceReverseDeps, error) {
		if *revDepsPtr != nil {
			return *revDepsPtr, nil
		}
		var (
			rd  *WorkspaceReverseDeps
			err error
		)
		if buildRevDeps != nil {
			rd, err = buildRevDeps()
		} else {
			rd, err = buildWorkspaceReverseDeps(plan.Layout)
		}
		if err != nil {
			return nil, err
		}
		*revDepsPtr = rd
		return rd, nil
	}
	addNode := func(n WorkspaceModuleNode) {
		if alreadyPromoted[n.Module] || promotedFiles[n.AbsFile] {
			return
		}
		promotedFiles[n.AbsFile] = true
		nodes = append(nodes, n)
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

			expStaleChild := false
			privExpStaleChild := false
			axStaleDesc := false
			for _, bMod := range preBaseline {
				if oldExp := bMod.UpstreamExportHashes[pm.Module]; oldExp != "" {
					if bMod.PrivateExportDeps[pm.Module] {
						if oldExp != privExp {
							privExpStaleChild = true
						}
					} else if oldExp != res.OleanExportHash {
						expStaleChild = true
					}
				}
				if !axStaleDesc {
					if oldAx := bMod.UpstreamAxiomDigests[pm.Module]; oldAx != "" && oldAx != res.AxiomDigest {
						axStaleDesc = true
					}
				}
				if expStaleChild && privExpStaleChild && axStaleDesc {
					break
				}
			}

			if !unbaselinedSelf && !expChangedSelf && !expStaleChild && !privExpChangedSelf && !privExpStaleChild && !axChangedSelf && !axStaleDesc {
				continue
			}

			rd, err := ensureRevDeps()
			if err != nil {
				return nil, nil, err
			}
			promoteDeps := func(deps []WorkspaceModuleNode, changedSelf bool, curDigest string, recordedFn func(ModuleBaseline) map[string]string) {
				for _, dep := range deps {
					if alreadyPromoted[dep.Module] {
						continue
					}
					if _, checkedInWave := waveResolved[dep.Module]; checkedInWave {
						continue
					}
					if bDep, ok := preBaseline[dep.Module]; ok {
						oldDigest := recordedFn(bDep)[pm.Module]
						if curDigest != "" && oldDigest == curDigest {
							continue
						}
						addNode(dep)
						continue
					}
					if changedSelf || unbaselinedSelf {
						addNode(dep)
					}
				}
			}
			if unbaselinedSelf || expChangedSelf || expStaleChild {
				var pubImporters []WorkspaceModuleNode
				for _, dep := range rd.directImporters(pm.Module) {
					if !rd.usesPrivateExport(dep.Module, pm.Module) {
						pubImporters = append(pubImporters, dep)
					}
				}
				promoteDeps(pubImporters, expChangedSelf, res.OleanExportHash, func(b ModuleBaseline) map[string]string {
					return b.UpstreamExportHashes
				})
			}
			if unbaselinedSelf || privExpChangedSelf || privExpStaleChild {
				promoteDeps(rd.privateImporters(pm.Module), privExpChangedSelf, privExp, func(b ModuleBaseline) map[string]string {
					return b.UpstreamExportHashes
				})
			}
			if unbaselinedSelf || axChangedSelf || axStaleDesc {
				promoteDeps(rd.transitiveAxiomInspectors(pm.Module), axChangedSelf, res.AxiomDigest, func(b ModuleBaseline) map[string]string {
					return b.UpstreamAxiomDigests
				})
			}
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
