package workspace

import (
	"fmt"
	"math/bits"
	"sort"
	"strings"

	"github.com/orbitingflea/lean-fast/internal/leanlex"
)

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
		wasEmpty := len(pm.PrivateExportDeps) == 0
		if !pm.Header.IsModule {
			if cnt := transCounts[uid]; cnt > 0 {
				if pm.PrivateExportDeps == nil {
					pm.PrivateExportDeps = make(map[string]bool, cnt)
				}
				for _, td := range pm.TransitiveDeps {
					pm.PrivateExportDeps[td] = true
				}
			}
			if wasEmpty {
				pm.derivedPrivateExact = true
				pm.derivedAllPrivate = transCounts[uid] > 0
				pm.derivedIsModule = false
				pm.derivedLocalLen = len(pm.LocalDeps)
				pm.derivedTransLen = len(pm.TransitiveDeps)
				pm.derivedPrivLen = len(pm.PrivateExportDeps)
			}
			continue
		}
		if privBits != nil {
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
		if wasEmpty {
			pm.derivedPrivateExact = true
			pm.derivedAllPrivate = false
			pm.derivedIsModule = true
			pm.derivedLocalLen = len(pm.LocalDeps)
			pm.derivedTransLen = len(pm.TransitiveDeps)
			pm.derivedPrivLen = len(pm.PrivateExportDeps)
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

const (
	taintShadowsInit uint8 = 1 << iota
	taintAmbientSrc
	taintTrackedInput
	taintAmbientMacroDep
	taintExecMacroDep
)

func propagateAmbientTaint(nodes map[string]*PlannedModule, levelNames [][]string, requireUnstubbed bool) {
	n := len(nodes)
	if n == 0 {
		return
	}
	idByMod := make(map[string]int, n)
	nodeByID := make([]*PlannedModule, 0, n)
	for _, names := range levelNames {
		for _, mod := range names {
			pm, ok := nodes[mod]
			if !ok {
				continue
			}
			idByMod[mod] = len(nodeByID)
			nodeByID = append(nodeByID, pm)
		}
	}
	sub := make([]uint8, len(nodeByID))
	for _, names := range levelNames {
		for _, mod := range names {
			uid, ok := idByMod[mod]
			if !ok {
				continue
			}
			pm := nodeByID[uid]
			an := pm.Analysis
			if !pm.HasAnalysis {
				an = leanlex.AnalyzeSource(pm.Source)
			}
			var depMask uint8
			for _, d := range pm.LocalDeps {
				if did, ok := idByMod[d]; ok {
					depMask |= sub[did]
				}
			}
			hasAmbientSrc := an.HasAmbientSource()
			hasTrackedInput := len(an.LiteralGetEnvKeys) > 0 || len(an.LiteralIncludePaths) > 0
			definesIOMeta := an.DefinesIOMetaprogram
			hasEvalOrCmd := an.HasEvalOrRunCmd
			hasNativeDec := an.HasNativeDecide
			hasOpaqueInit := an.HasOpaqueInit

			if an.HasPureInit && !hasOpaqueInit && depMask&taintShadowsInit != 0 {
				hasOpaqueInit = true
				pm.NeedsFailClosedNoCache = true
				pm.NeedsExclusiveWorker = true
			}

			ambientMacroDep := hasOpaqueInit || (definesIOMeta && (hasAmbientSrc || depMask&taintAmbientSrc != 0))
			execMacroDep := !ambientMacroDep && definesIOMeta && (hasEvalOrCmd || hasTrackedInput || depMask&taintTrackedInput != 0)

			canRunDep := definesIOMeta || hasEvalOrCmd || hasNativeDec
			if depMask&taintAmbientMacroDep != 0 || (canRunDep && depMask&taintAmbientSrc != 0) {
				pm.NeedsFailClosedNoCache = true
				pm.NeedsExclusiveWorker = true
			} else if depMask&taintExecMacroDep != 0 || (definesIOMeta && depMask&taintTrackedInput != 0) {
				pm.NeedsFailClosedNoCache = true
			}

			ownMask := depMask
			if an.ShadowsInitAlloc {
				ownMask |= taintShadowsInit
			}
			if hasAmbientSrc {
				ownMask |= taintAmbientSrc
			}
			if hasTrackedInput {
				ownMask |= taintTrackedInput
			}
			if ambientMacroDep {
				ownMask |= taintAmbientMacroDep
			}
			if execMacroDep {
				ownMask |= taintExecMacroDep
			}
			sub[uid] = ownMask
		}
	}

	reqUnstub := make([]bool, len(nodeByID))
	for lv := len(levelNames) - 1; lv >= 0; lv-- {
		for _, mod := range levelNames[lv] {
			uid, ok := idByMod[mod]
			if !ok {
				continue
			}
			pm := nodeByID[uid]
			pm.RequireUnstubbed = requireUnstubbed || reqUnstub[uid]
			pm.NeedsBackendCompile = true
			if pm.InspectsAxioms || pm.PrintsProofs || reqUnstub[uid] {
				for _, d := range pm.LocalDeps {
					if did, ok := idByMod[d]; ok {
						reqUnstub[did] = true
					}
				}
			}
		}
	}
}

type importAccessState struct {
	visited      bool
	ImportAll    bool
	IsExported   bool
	NeedsData    bool
	needsIRTrans bool
	NeedsIR      bool
}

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

// BuildLocalArtsForModule filters each transitive local artifact's `.olean*` and `.ir*` slices
// to the exact Lean 4.36 import lattice level so private parts never leak across plain imports.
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
		out = append(out, LocalArtSpec{
			Module:             m,
			OleanParts:         oParts,
			IRParts:            iParts,
			HasStubbedTheorems: art.HasStubbedTheorems,
		})
	}
	return out, nil
}
