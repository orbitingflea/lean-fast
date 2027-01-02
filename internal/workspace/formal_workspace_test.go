//go:build formal

package workspace

import (
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/leanlex"
)

// One digit per possible edge to an earlier name: absent, plain, all, meta.
func formalHeaders(names []string, edges, radix, modules int) map[string]ParsedHeader {
	headers := make(map[string]ParsedHeader)
	for i, name := range names {
		h := ParsedHeader{IsModule: modules&(1<<i) != 0}
		for _, dep := range names[:i] {
			kind := edges % radix
			edges /= radix
			if kind != 0 {
				h.Imports = append(h.Imports, leanlex.ImportSpec{Module: dep, ImportAll: kind == 2, IsMeta: kind == 3})
			}
		}
		headers[name] = h
	}
	return headers
}

// Enumerate complete paths from each consumer, without using levels or a reverse index.
func formalPaths(headers map[string]ParsedHeader, root string) (reachable, private map[string]bool) {
	reachable, private = map[string]bool{}, map[string]bool{}
	var walk func(string, bool)
	walk = func(mod string, all bool) {
		for _, imp := range headers[mod].Imports {
			reachable[imp.Module] = true
			if !headers[root].IsModule || all && imp.ImportAll {
				private[imp.Module] = true
			}
			walk(imp.Module, all && imp.ImportAll)
		}
	}
	walk(root, true)
	return
}

func TestFormalWorkspaceDAG(t *testing.T) {
	names := []string{"A", "B", "C", "D"}
	for edges := range 1 << 12 {
		for modules := range 16 {
			headers := formalHeaders(names, edges, 4, modules)
			nodes := map[string]*PlannedModule{}
			wantIR := map[string]bool{}
			for name, h := range headers {
				pm := &PlannedModule{Module: name, Header: h}
				nodes[name] = pm
				for _, imp := range h.Imports {
					pm.LocalDeps = append(pm.LocalDeps, imp.Module)
					if !h.IsModule || imp.IsMeta {
						deps, _ := formalPaths(headers, imp.Module)
						maps.Copy(wantIR, deps)
						wantIR[imp.Module] = true
					}
					if imp.ImportAll {
						wantIR[imp.Module] = true
					}
				}
			}
			levels, err := levelModuleGraph(nodes)
			if err != nil {
				t.Fatalf("I7 headers=%+v: %v", headers, err)
			}
			propagateRuntimeIR(nodes, levels)
			for name, pm := range nodes {
				deps, private := formalPaths(headers, name)
				if !slices.Equal(pm.TransitiveDeps, slices.Sorted(maps.Keys(deps))) || !maps.Equal(pm.PrivateExportDeps, private) || pm.NeedsRuntimeIR != wantIR[name] {
					t.Fatalf("I7 headers=%+v module=%s: deps/private/IR=%v/%v/%t want %v/%v/%t", headers, name, pm.TransitiveDeps, pm.PrivateExportDeps, pm.NeedsRuntimeIR, deps, private, wantIR[name])
				}
			}
		}
	}
}

func TestFormalWorkspaceCollisions(t *testing.T) {
	root, cache := t.TempDir(), t.TempDir()
	mustWriteFile(t, filepath.Join(root, "lean-toolchain"), mockTestToolchain(t)+"\n")
	mustWriteFile(t, filepath.Join(root, "lakefile.toml"), `name = "demo"
[[lean_lib]]
name = "A"
srcDir = "a"
roots = ["Shared"]
[[lean_lib]]
name = "B"
srcDir = "b"
roots = ["Shared"]
`)
	paths := []string{filepath.Join(root, "a", "Shared.lean"), filepath.Join(root, "b", "Shared.lean")}
	for _, path := range paths {
		mustWriteFile(t, path, "def v := 1\n")
	}
	for mask := range 8 {
		targets := []string{paths[mask&1], paths[mask>>1&1], paths[mask>>2]}
		plan, err := PlanCheck(t.Context(), cache, CheckPlanInput{WorktreeDir: root, Targets: targets})
		if mask != 0 && mask != 7 {
			if err == nil || !strings.Contains(err.Error(), `duplicate module "Shared"`) {
				t.Fatalf("I8 targets=%v: expected collision, got %v", targets, err)
			}
		} else if err != nil || len(plan.Levels) != 1 || len(plan.Levels[0]) != 1 || plan.Levels[0][0].AbsFile != mustEvalSymlinks(t, targets[0]) {
			t.Fatalf("I8 targets=%v: expected one module, got %+v, %v", targets, plan, err)
		}
	}
}

func TestFormalWorkspaceDonorFreshness(t *testing.T) {
	const config = "name = \"demo\"\n[[lean_lib]]\nname = \"Demo\"\n"
	const client = "module\npublic import Demo.Mid\n"
	cache, donor, wt := setupUnit2DonorAndWorktree(t, mockTestToolchain(t), config, "module\nimport Ext\n", client)
	for _, root := range []string{donor, wt} {
		mustWriteFile(t, filepath.Join(root, "lake-manifest.json"), testDepManifest)
		mustWriteFile(t, filepath.Join(root, "Demo", "Mid.lean"), "module\npublic import Demo.Base\n")
		mustWriteFile(t, filepath.Join(root, "Demo", "Client.lean"), client)
	}
	ext := filepath.Join(donor, ".lake", "packages", "dep", ".lake", "build", "lib", "lean")
	writeSyntheticOlean(t, filepath.Join(ext, "Ext.olean"), []string{"Leaf"})
	writeSyntheticOlean(t, filepath.Join(ext, "Leaf.olean"), nil)
	leafHash := filepath.Join(ext, "Leaf.olean.hash")
	mustWriteFile(t, leafHash, "1")
	lib := filepath.Join(donor, ".lake", "build", "lib", "lean", "Demo")
	names := []string{"Base", "Mid", "Client"}
	parts := []string{".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig"}
	for _, name := range names[1:] {
		for _, suffix := range parts {
			mustWriteFile(t, filepath.Join(lib, name+suffix), name)
		}
		mustWriteFile(t, filepath.Join(lib, name+".trace"), `{"outputs":{"m":true},"log":[]}`)
	}
	epoch := time.Now().Add(time.Hour)
	stamp := func(path string, tick int) {
		tm := epoch.Add(time.Duration(tick) * time.Minute)
		if err := os.Chtimes(path, tm, tm); err != nil {
			t.Fatal(err)
		}
	}
	// Base has a private part at least as new as tick 1.
	// A trace at tick 1 is usable only if the inputs were already fresh then.
	for state := range 3 * 3 * 3 * 3 {
		ticks := []int{state % 3, state / 3 % 3, state / 9 % 3, state / 27}
		stamp(leafHash, ticks[0])
		for i, name := range names {
			for _, suffix := range parts {
				stamp(filepath.Join(lib, name+suffix), ticks[i+1])
			}
			stamp(filepath.Join(lib, name+".trace"), 1)
		}
		stamp(filepath.Join(lib, "Base.olean.private"), max(1, ticks[1]))
		plan, err := PlanCheck(t.Context(), cache, CheckPlanInput{WorktreeDir: wt, Targets: []string{filepath.Join(wt, "Demo", "Client.lean")}})
		if err != nil {
			t.Fatalf("I9 ticks=%v: %v", ticks, err)
		}
		for i, name := range names {
			inputs := slices.Max(ticks[:i+1])
			if i > 0 {
				inputs = max(inputs, 1)
			}
			want := PlanLinkDonor
			if !slices.IsSorted(ticks[:i+2]) || i > 0 && ticks[2] < 1 {
				want = PlanElaborate
			}
			pm := planModuleByName(t, plan, "Demo."+name)
			trace := pm.PreResolved != nil && pm.PreResolved.DonorTraceLoaded
			wantTrace := want == PlanLinkDonor && inputs <= 1
			if pm.InitialPlan != want || trace != wantTrace {
				t.Fatalf("I9 ticks=%v %s: plan/trace=%v/%t want %v/%t", ticks, name, pm.InitialPlan, trace, want, wantTrace)
			}
		}
	}
}

func TestFormalWorkspaceBaseline(t *testing.T) {
	donor := t.TempDir()
	runGit(t, donor, "init")
	runGit(t, donor, "commit", "--allow-empty", "-m", "old")
	oldHead := runGit(t, donor, "rev-parse", "HEAD")
	runGit(t, donor, "commit", "--allow-empty", "-m", "current")
	curHead := runGit(t, donor, "rev-parse", "HEAD")
	store := NewBaselineStore()
	update := func(layout *ProjectLayout, name, hash string) {
		plan := &CheckPlan{Levels: [][]PlannedModule{{{Module: name, HasAnalysis: true}}}}
		store.Update(layout, plan, map[string]bool{name: true}, map[string]ResolvedModuleArtifact{name: {OleanExportHash: hash}})
	}
	var layouts [27]*ProjectLayout
	for state := range layouts {
		layouts[state] = &ProjectLayout{ProjectRoot: donor, OverlayRoot: OverlayDir(t.TempDir())}
		rec := make(map[string]ModuleBaseline, 3)
		s := state
		for _, name := range []string{"A", "B", "C"} {
			mb := ModuleBaseline{OleanExportHash: "donor-" + name}
			switch s % 3 {
			case 0:
				mb.GitHead, mb.CleanGitHead = curHead, curHead
			case 1:
				mb.GitHead, mb.CleanGitHead = oldHead, oldHead
			case 2:
				mb.GitHead = curHead
			}
			rec[name] = mb
			s /= 3
		}
		if err := fsutil.WriteJSONAtomic(filepath.Join(string(layouts[state].OverlayRoot), "last_hashes.json"), rec); err != nil {
			t.Fatal(err)
		}
	}
	wt := filepath.Join(t.TempDir(), "wt")
	runGit(t, donor, "worktree", "add", "--detach", wt)
	child := &ProjectLayout{ProjectRoot: wt, OverlayRoot: OverlayDir(t.TempDir())}
	update(child, "B", "local")
	for state, layout := range layouts {
		phases := [3]int{state % 3, state / 3 % 3, state / 9}
		wantLocal := map[string]string{}
		for i, name := range []string{"A", "B", "C"} {
			if phases[i] != 1 {
				wantLocal[name] = "donor-" + name
			}
		}
		gotLocal := map[string]string{}
		store.Load(layout).ForEach(func(name string, b ModuleBaseline) bool {
			gotLocal[name] = b.OleanExportHash
			return true
		})
		if !maps.Equal(gotLocal, wantLocal) {
			t.Fatalf("I10 checks=%v: local Load %v want %v", phases, gotLocal, wantLocal)
		}
		child.DonorOverlayLib = OverlayLibDir(filepath.Join(string(layout.OverlayRoot), "lib", "lean"))
		want := map[string]string{"B": "local"}
		if state == 0 {
			want["A"], want["C"] = "donor-A", "donor-C"
		}
		got := map[string]string{}
		store.Load(child).ForEach(func(name string, b ModuleBaseline) bool {
			got[name] = b.OleanExportHash
			return true
		})
		if !maps.Equal(got, want) {
			t.Fatalf("I10 checks=%v: inherited %v want %v", phases, got, want)
		}
	}

	// Updating at curHead prunes stale oldHead entries so returning to oldHead never loads a torn baseline.
	pruneLayout := &ProjectLayout{ProjectRoot: wt, OverlayRoot: OverlayDir(t.TempDir())}
	runGit(t, wt, "checkout", "--force", oldHead)
	update(pruneLayout, "A", "old-A")
	update(pruneLayout, "B", "old-B")
	runGit(t, wt, "checkout", "--force", curHead)
	update(pruneLayout, "B", "cur-B")
	runGit(t, wt, "checkout", "--force", oldHead)
	if gotOld := store.Load(pruneLayout); gotOld.Len() != 0 {
		t.Fatalf("I10 prune after branch switch back = %d entries, want empty", gotOld.Len())
	}
	runGit(t, wt, "checkout", "--force", curHead)

	// Updating child against the eligible clean donor (state == 0) materializes donor records locally
	// even if the donor becomes dirty between Load and Update, while moving child to a new commit discards them.
	matStore := NewBaselineStore()
	matChild := &ProjectLayout{
		ProjectRoot:     wt,
		OverlayRoot:     OverlayDir(t.TempDir()),
		DonorOverlayLib: OverlayLibDir(filepath.Join(string(layouts[0].OverlayRoot), "lib", "lean")),
	}
	if loaded := matStore.Load(matChild); loaded.Len() != 3 {
		t.Fatalf("I10 matChild initial Load = %d entries, want 3", loaded.Len())
	}
	if err := fsutil.WriteJSONAtomic(filepath.Join(string(layouts[0].OverlayRoot), "last_hashes.json"), map[string]ModuleBaseline{
		"A": {OleanExportHash: "donor-A", GitHead: curHead},
	}); err != nil {
		t.Fatal(err)
	}
	planB := &CheckPlan{Levels: [][]PlannedModule{{{Module: "B", HasAnalysis: true}}}}
	matStore.Update(matChild, planB, map[string]bool{"B": true}, map[string]ResolvedModuleArtifact{"B": {OleanExportHash: "local"}})
	gotMat := map[string]string{}
	NewBaselineStore().Load(matChild).ForEach(func(name string, b ModuleBaseline) bool {
		gotMat[name] = b.OleanExportHash
		return true
	})
	if !maps.Equal(gotMat, map[string]string{"A": "donor-A", "B": "local", "C": "donor-C"}) {
		t.Fatalf("I10 materialized child after donor invalidation = %v, want A/B/C", gotMat)
	}
	runGit(t, wt, "commit", "--allow-empty", "-m", "next")
	if gotNext := NewBaselineStore().Load(matChild); gotNext.Len() != 0 {
		t.Fatalf("I10 child after commit advance = %d entries, want empty", gotNext.Len())
	}
}

func TestFormalWorkspaceRipple(t *testing.T) {
	names := []string{"A", "B", "C"}
	for edges := range 27 {
		for modules := range 8 {
			headers := formalHeaders(names, edges, 3, modules)
			for inspect := range 4 {
				inspectors := map[string]bool{"B": inspect&1 != 0, "C": inspect&2 != 0}
				for prints := range 4 {
					printers := map[string]bool{"B": prints&1 != 0, "C": prints&2 != 0}
					rev := buildTestRevDepsFromHeaders(headers, inspectors)
					rev.PrintsProofs = printers
					for skip := range 4 {
						already := map[string]bool{"B": skip&1 != 0, "C": skip&2 != 0}
						checkFormalRipple(t, rev, already)
					}
				}
			}
			checkFormalRippleCompactV2(t, headers)
		}
	}
}

func checkFormalRippleCompactV2(t *testing.T, headers map[string]ParsedHeader) {
	t.Helper()
	wtDir := t.TempDir()
	layout := &ProjectLayout{OverlayRoot: OverlayDir(wtDir)}
	store := NewBaselineStore()
	inspects := map[string]bool{"B": true, "C": true}
	prints := map[string]bool{"B": true, "C": true}
	rev := buildTestRevDepsFromHeaders(headers, inspects)
	rev.PrintsProofs = prints

	nodes := make(map[string]*PlannedModule, 3)
	for _, name := range []string{"A", "B", "C"} {
		var local []string
		for _, imp := range headers[name].Imports {
			local = append(local, imp.Module)
		}
		nodes[name] = &PlannedModule{
			Module:         name,
			AbsFile:        "/ws/" + name + ".lean",
			HasAnalysis:    true,
			Header:         headers[name],
			LocalDeps:      local,
			InspectsAxioms: inspects[name],
			PrintsProofs:   prints[name],
			IsTarget:       true,
		}
	}
	lvls, err := levelModuleGraph(nodes)
	if err != nil {
		t.Fatalf("I11 compact v2 levelModuleGraph: %v", err)
	}
	planAll := &CheckPlan{Layout: layout, Levels: make([][]PlannedModule, len(lvls))}
	for i, names := range lvls {
		for _, m := range names {
			planAll.Levels[i] = append(planAll.Levels[i], *nodes[m])
		}
	}
	planA := &CheckPlan{Layout: layout, Levels: [][]PlannedModule{{*nodes["A"]}}}

	v1 := map[string]ResolvedModuleArtifact{
		"A": {Module: "A", OleanExportHash: "pub1", PrivateExportHash: "priv1", AxiomDigest: "ax1", SourceHash: "src1"},
		"B": {Module: "B", OleanExportHash: "pubB", PrivateExportHash: "privB", AxiomDigest: "axB", SourceHash: "srcB"},
		"C": {Module: "C", OleanExportHash: "pubC", PrivateExportHash: "privC", AxiomDigest: "axC", SourceHash: "srcC"},
	}
	store.Update(layout, planAll, map[string]bool{"A": true, "B": true, "C": true}, v1)

	// Stale consumer detection through v2 HashHistory: update only A to v2, then check A at v2.
	v2 := maps.Clone(v1)
	v2["A"] = ResolvedModuleArtifact{Module: "A", OleanExportHash: "pub2", PrivateExportHash: "priv2", AxiomDigest: "ax2", SourceHash: "src2"}
	store.Update(layout, planA, map[string]bool{"A": true}, v2)
	snap := NewBaselineStore().Load(layout)

	var want []string
	for _, name := range []string{"B", "C"} {
		reachable, _ := formalPaths(headers, name)
		if reachable["A"] {
			want = append(want, name)
		}
	}
	_, got, err := NextRippleTargets(planA, snap, map[string]ResolvedModuleArtifact{"A": v2["A"]}, &rev, nil, nil)
	if err != nil || !slices.Equal(got, want) {
		t.Fatalf("I11 compact v2 stale headers=%+v: promoted %v want %v (err=%v)", headers, got, want, err)
	}
	// Reverting A back to v1 must skip current B and C.
	_, gotRev, err := NextRippleTargets(planA, snap, map[string]ResolvedModuleArtifact{"A": v1["A"]}, &rev, nil, nil)
	if err != nil || len(gotRev) != 0 {
		t.Fatalf("I11 compact v2 revert headers=%+v: promoted %v want empty (err=%v)", headers, gotRev, err)
	}
}

func checkFormalRipple(t *testing.T, rev *WorkspaceReverseDeps, already map[string]bool) {
	plan := &CheckPlan{Levels: [][]PlannedModule{{{Module: "A", IsTarget: true}}}}
	wave := map[string]ResolvedModuleArtifact{"A": {OleanExportHash: "pub", PrivateExportHash: "priv", AxiomDigest: "ax", SourceHash: "src"}}
	for _, change := range []string{"none", "pub", "priv", "ax", "src_upgrade", "src_baselined", "all", "cold", "stale", "current"} {
		root := ModuleBaseline{OleanExportHash: "pub", PrivateExportHash: "priv", AxiomDigest: "ax", SourceHash: "src"}
		if change == "pub" || change == "all" || change == "current" {
			root.OleanExportHash = "old"
		}
		if change == "priv" || change == "all" || change == "current" {
			root.PrivateExportHash = "old"
		}
		if change == "ax" || change == "all" || change == "current" {
			root.AxiomDigest = "old"
		}
		if change == "src_baselined" || change == "current" {
			root.SourceHash = "old"
		}
		if change == "src_upgrade" || change == "all" {
			root.SourceHash = ""
		}
		prev := map[string]ModuleBaseline{}
		if change != "cold" {
			prev["A"] = root
		}
		anyBaselinedProofPrinter := false
		for _, name := range []string{"B", "C"} {
			reachable, private := formalPaths(rev.Headers, name)
			direct := slices.ContainsFunc(rev.Headers[name].Imports, func(imp leanlex.ImportSpec) bool { return imp.Module == "A" })
			readsPublic := direct && !private["A"]
			readsAxioms := reachable["A"] && rev.InspectsAxioms[name]
			readsProofs := reachable["A"] && rev.PrintsProofs[name]
			// A consumer may lag an unchanged root, or already have its new hashes.
			if change == "stale" || change == "current" {
				b := ModuleBaseline{PrivateExportDeps: private}
				export, ax, src := "pub", "ax", "src"
				if private["A"] {
					export = "priv"
				}
				if change == "stale" {
					export, ax, src = "old", "old", "old"
				}
				if readsPublic || private["A"] {
					b.UpstreamExportHashes = map[string]string{"A": export}
				}
				if readsAxioms {
					b.UpstreamAxiomDigests = map[string]string{"A": ax}
				}
				if readsProofs {
					b.UpstreamSourceHashes = map[string]string{"A": src}
				}
				prev[name] = b
			} else if change == "src_baselined" && readsProofs {
				prev[name] = ModuleBaseline{UpstreamSourceHashes: map[string]string{"A": "old"}}
				anyBaselinedProofPrinter = true
			}
		}
		var want []string
		for _, name := range []string{"B", "C"} {
			reachable, private := formalPaths(rev.Headers, name)
			direct := slices.ContainsFunc(rev.Headers[name].Imports, func(imp leanlex.ImportSpec) bool { return imp.Module == "A" })
			readsPublic := direct && !private["A"]
			readsAxioms := reachable["A"] && rev.InspectsAxioms[name]
			readsProofs := reachable["A"] && rev.PrintsProofs[name]
			all := change == "all" || change == "cold" || change == "stale"
			affected := readsPublic && (all || change == "pub") ||
				private["A"] && (all || change == "priv") ||
				readsAxioms && (all || change == "ax") ||
				readsProofs && (all || change == "src_upgrade" || (change == "src_baselined" && anyBaselinedProofPrinter))
			if affected && !already[name] {
				want = append(want, name)
			}
		}
		files, got, err := NextRippleTargets(plan, BaselineSnapshotFromMap(prev), wave, &rev, already, nil)
		if err != nil || !slices.Equal(got, want) || len(files) != len(want) {
			t.Fatalf("I11 headers=%+v inspectors=%v printers=%v change=%s already=%v: promoted %v files=%v want %v, err=%v", rev.Headers, rev.InspectsAxioms, rev.PrintsProofs, change, already, got, files, want, err)
		}
		for i, name := range want {
			if filepath.Base(files[i]) != name+".lean" {
				t.Fatalf("I11 promoted %s with wrong file %s", name, files[i])
			}
		}
	}
}
