package workspace

import (
	"fmt"
	"math/rand"
	"reflect"
	"sort"
	"testing"

	"github.com/orbitingflea/lean-fast/internal/leanlex"
)

// refLevelModuleGraph is the original reference implementation of levelModuleGraph
// backed by per-node map[string]bool + sort.Strings and computeImportAccess.
func refLevelModuleGraph(nodes map[string]*PlannedModule) ([][]string, error) {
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

	for _, names := range levelNames {
		for _, mod := range names {
			pm := nodes[mod]
			tset := make(map[string]bool)
			for _, d := range pm.LocalDeps {
				tset[d] = true
				for _, td := range nodes[d].TransitiveDeps {
					tset[td] = true
				}
			}
			pm.TransitiveDeps = make([]string, 0, len(tset))
			for td := range tset {
				pm.TransitiveDeps = append(pm.TransitiveDeps, td)
			}
			sort.Strings(pm.TransitiveDeps)
		}
	}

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
	return levelNames, nil
}

func clonePlannedNodes(src map[string]*PlannedModule) map[string]*PlannedModule {
	dst := make(map[string]*PlannedModule, len(src))
	for k, pm := range src {
		cp := *pm
		if pm.LocalDeps != nil {
			cp.LocalDeps = append([]string(nil), pm.LocalDeps...)
		}
		if pm.Header.Imports != nil {
			cp.Header.Imports = append([]leanlex.ImportSpec(nil), pm.Header.Imports...)
		}
		cp.TransitiveDeps = nil
		cp.PrivateExportDeps = nil
		dst[k] = &cp
	}
	return dst
}

func assertLevelModuleGraphMatchesRef(t *testing.T, label string, template map[string]*PlannedModule) {
	t.Helper()
	gotNodes := clonePlannedNodes(template)
	wantNodes := clonePlannedNodes(template)

	gotLevels, gotErr := levelModuleGraph(gotNodes)
	wantLevels, wantErr := refLevelModuleGraph(wantNodes)

	if (gotErr == nil) != (wantErr == nil) {
		t.Fatalf("%s: err mismatch: got %v, want %v", label, gotErr, wantErr)
	}
	if gotErr != nil {
		if gotErr.Error() != wantErr.Error() {
			t.Fatalf("%s: err text mismatch:\n got: %q\nwant: %q", label, gotErr.Error(), wantErr.Error())
		}
		return
	}
	if !reflect.DeepEqual(gotLevels, wantLevels) {
		t.Fatalf("%s: levelNames mismatch:\n got: %#v\nwant: %#v", label, gotLevels, wantLevels)
	}

	for mod, want := range wantNodes {
		got := gotNodes[mod]
		if (got.TransitiveDeps == nil) != (want.TransitiveDeps == nil) || !reflect.DeepEqual(got.TransitiveDeps, want.TransitiveDeps) {
			t.Fatalf("%s: node %s TransitiveDeps mismatch:\n got: %#v\nwant: %#v", label, mod, got.TransitiveDeps, want.TransitiveDeps)
		}
		if cap(got.TransitiveDeps) != len(got.TransitiveDeps) {
			t.Fatalf("%s: node %s TransitiveDeps cap=%d != len=%d (slab aliasing risk)", label, mod, cap(got.TransitiveDeps), len(got.TransitiveDeps))
		}
		if (got.PrivateExportDeps == nil) != (want.PrivateExportDeps == nil) || !reflect.DeepEqual(got.PrivateExportDeps, want.PrivateExportDeps) {
			t.Fatalf("%s: node %s PrivateExportDeps mismatch:\n got: %#v\nwant: %#v", label, mod, got.PrivateExportDeps, want.PrivateExportDeps)
		}
	}
}

func TestLevelModuleGraphEdgeCasesAndCycles(t *testing.T) {
	t.Run("empty", func(t *testing.T) {
		assertLevelModuleGraphMatchesRef(t, "empty", map[string]*PlannedModule{})
	})

	t.Run("single_isolated_nonmod_and_mod", func(t *testing.T) {
		assertLevelModuleGraphMatchesRef(t, "single_nonmod", map[string]*PlannedModule{
			"A": {Module: "A", Header: ParsedHeader{IsModule: false}},
		})
		assertLevelModuleGraphMatchesRef(t, "single_mod", map[string]*PlannedModule{
			"A": {Module: "A", Header: ParsedHeader{IsModule: true}},
		})
	})

	t.Run("mixed_visibility_and_duplicate_imports", func(t *testing.T) {
		nodes := map[string]*PlannedModule{
			"Z.Base": {
				Module: "Z.Base",
				Header: ParsedHeader{IsModule: true, Imports: []leanlex.ImportSpec{{Module: "Init", IsExported: true}}},
			},
			"M.NonModMid": {
				Module: "M.NonModMid",
				Header: ParsedHeader{
					IsModule: false,
					Imports: []leanlex.ImportSpec{
						{Module: "Init", IsExported: true},
						{Module: "Z.Base", IsExported: true, ImportAll: false},
					},
				},
				LocalDeps: []string{"Z.Base"},
			},
			"M.PrivMid": {
				Module: "M.PrivMid",
				Header: ParsedHeader{
					IsModule: true,
					Imports: []leanlex.ImportSpec{
						{Module: "Z.Base", IsExported: false, ImportAll: true, IsMeta: false},
					},
				},
				LocalDeps: []string{"Z.Base"},
			},
			"A.ModOverNonMod": {
				Module: "A.ModOverNonMod",
				Header: ParsedHeader{
					IsModule: true,
					Imports: []leanlex.ImportSpec{
						{Module: "M.NonModMid", IsExported: true, ImportAll: true},
					},
				},
				LocalDeps: []string{"M.NonModMid"},
			},
			"A.ModDupImport": {
				Module: "A.ModDupImport",
				Header: ParsedHeader{
					IsModule: true,
					Imports: []leanlex.ImportSpec{
						{Module: "M.PrivMid", IsExported: true, ImportAll: false, IsMeta: true},
						{Module: "M.PrivMid", IsExported: false, ImportAll: true, IsMeta: false},
					},
				},
				LocalDeps: []string{"M.PrivMid"},
			},
			"A.ModPubMetaOnly": {
				Module: "A.ModPubMetaOnly",
				Header: ParsedHeader{
					IsModule: true,
					Imports: []leanlex.ImportSpec{
						{Module: "M.PrivMid", IsExported: true, ImportAll: false, IsMeta: true},
					},
				},
				LocalDeps: []string{"M.PrivMid"},
			},
			"A.NonModTop": {
				Module: "A.NonModTop",
				Header: ParsedHeader{
					IsModule: false,
					Imports: []leanlex.ImportSpec{
						{Module: "A.ModPubMetaOnly", IsExported: true, ImportAll: false},
					},
				},
				LocalDeps: []string{"A.ModPubMetaOnly"},
			},
		}
		assertLevelModuleGraphMatchesRef(t, "mixed_visibility", nodes)

		// Verify specific semantic expectations explicitly.
		got := clonePlannedNodes(nodes)
		if _, err := levelModuleGraph(got); err != nil {
			t.Fatalf("levelModuleGraph: %v", err)
		}
		// Module importing non-module via `import all` sees M.NonModMid privately, NOT Z.Base.
		if !got["A.ModOverNonMod"].PrivateExportDeps["M.NonModMid"] || got["A.ModOverNonMod"].PrivateExportDeps["Z.Base"] {
			t.Fatalf("unexpected A.ModOverNonMod PrivateExportDeps: %v", got["A.ModOverNonMod"].PrivateExportDeps)
		}
		// Module with duplicate plain + import all edge reaches M.PrivMid and Z.Base privately.
		if !got["A.ModDupImport"].PrivateExportDeps["M.PrivMid"] || !got["A.ModDupImport"].PrivateExportDeps["Z.Base"] {
			t.Fatalf("unexpected A.ModDupImport PrivateExportDeps: %v", got["A.ModDupImport"].PrivateExportDeps)
		}
		// Module with only public/meta imports has nil PrivateExportDeps.
		if got["A.ModPubMetaOnly"].PrivateExportDeps != nil {
			t.Fatalf("expected nil PrivateExportDeps for A.ModPubMetaOnly, got %v", got["A.ModPubMetaOnly"].PrivateExportDeps)
		}
		// Non-module top sees all transitive deps privately even across module boundaries.
		for _, dep := range []string{"A.ModPubMetaOnly", "M.PrivMid", "Z.Base"} {
			if !got["A.NonModTop"].PrivateExportDeps[dep] {
				t.Fatalf("expected A.NonModTop PrivateExportDeps to contain %s, got %v", dep, got["A.NonModTop"].PrivateExportDeps)
			}
		}
	})

	t.Run("header_imports_mismatch_fallback", func(t *testing.T) {
		// Synthetic case where LocalDeps does not match Header.Imports.
		nodes := map[string]*PlannedModule{
			"A": {Module: "A", Header: ParsedHeader{IsModule: false}},
			"B": {
				Module:    "B",
				Header:    ParsedHeader{IsModule: false}, // empty Imports despite LocalDeps
				LocalDeps: []string{"A"},
			},
			"C": {
				Module: "C",
				Header: ParsedHeader{
					IsModule: true,
					Imports:  []leanlex.ImportSpec{{Module: "A", ImportAll: true}, {Module: "C", ImportAll: true}},
				},
			},
		}
		assertLevelModuleGraphMatchesRef(t, "header_mismatch_fallback", nodes)
	})

	t.Run("word_boundaries_63_64_65_128_129", func(t *testing.T) {
		for _, n := range []int{63, 64, 65, 128, 129} {
			nodes := make(map[string]*PlannedModule, n)
			for i := 0; i < n; i++ {
				// Reverse alphabetical names relative to topo order to stress ID vs topo decoupling.
				name := fmt.Sprintf("Mod.N%03d", n-1-i)
				pm := &PlannedModule{
					Module: name,
					Header: ParsedHeader{IsModule: i%2 == 0},
				}
				if i > 0 {
					prev := fmt.Sprintf("Mod.N%03d", n-i)
					pm.LocalDeps = []string{prev}
					pm.Header.Imports = []leanlex.ImportSpec{{
						Module:     prev,
						IsExported: true,
						ImportAll:  i%3 != 0,
						IsMeta:     i%5 == 0,
					}}
				}
				nodes[name] = pm
			}
			assertLevelModuleGraphMatchesRef(t, fmt.Sprintf("chain_%d", n), nodes)
		}
	})

	t.Run("cycles_exact_error", func(t *testing.T) {
		cycleCases := []struct {
			name  string
			nodes map[string]*PlannedModule
		}{
			{
				name: "self_loop",
				nodes: map[string]*PlannedModule{
					"A": {Module: "A", LocalDeps: []string{"A"}},
				},
			},
			{
				name: "two_cycle",
				nodes: map[string]*PlannedModule{
					"A": {Module: "A", LocalDeps: []string{"B"}},
					"B": {Module: "B", LocalDeps: []string{"A"}},
				},
			},
			{
				name: "three_cycle_with_prefix",
				nodes: map[string]*PlannedModule{
					"Entry": {Module: "Entry", LocalDeps: []string{"X"}},
					"X":     {Module: "X", LocalDeps: []string{"Y"}},
					"Y":     {Module: "Y", LocalDeps: []string{"Z"}},
					"Z":     {Module: "Z", LocalDeps: []string{"X"}},
				},
			},
		}
		for _, tc := range cycleCases {
			assertLevelModuleGraphMatchesRef(t, tc.name, tc.nodes)
		}
	})
}

func TestLevelModuleGraphDifferentialRandomized(t *testing.T) {
	rng := rand.New(rand.NewSource(20261225))
	const trials = 160

	for trial := 0; trial < trials; trial++ {
		n := 1 + rng.Intn(135)
		modProb := []float64{0.0, 0.25, 0.5, 0.75, 1.0}[trial%5]
		importAllProb := []float64{0.0, 0.15, 0.5, 0.85, 1.0}[(trial/5)%5]
		edgeProb := []float64{0.08, 0.2, 0.35}[trial%3]
		injectMismatch := trial%23 == 0 && n >= 3

		// Permute names so topological order and alphabetical order are independent.
		perm := rng.Perm(n)
		names := make([]string, n)
		for i := 0; i < n; i++ {
			names[i] = fmt.Sprintf("Pkg.M%03d", perm[i])
		}

		nodes := make(map[string]*PlannedModule, n)
		for i := 0; i < n; i++ {
			isMod := rng.Float64() < modProb
			var imps []leanlex.ImportSpec
			var localDeps []string

			// Add occasional external imports not in nodes.
			if rng.Intn(3) == 0 {
				imps = append(imps, leanlex.ImportSpec{Module: "Init", IsExported: true, ImportAll: rng.Intn(2) == 0})
			}

			// Limit fan-in slightly for large n to keep dense graphs varied without taking forever in ref.
			maxLookback := i
			if maxLookback > 25 && trial%4 != 0 {
				maxLookback = 25
			}
			seen := make(map[int]bool)
			for j := i - maxLookback; j < i; j++ {
				if rng.Float64() >= edgeProb {
					continue
				}
				seen[j] = true
				imps = append(imps, leanlex.ImportSpec{
					Module:     names[j],
					IsExported: !isMod || rng.Intn(2) == 0,
					ImportAll:  rng.Float64() < importAllProb,
					IsMeta:     rng.Intn(4) == 0,
				})
				// Occasionally emit duplicate import with different flags.
				if rng.Intn(6) == 0 {
					imps = append(imps, leanlex.ImportSpec{
						Module:     names[j],
						IsExported: !isMod || rng.Intn(2) == 0,
						ImportAll:  rng.Float64() < importAllProb,
						IsMeta:     rng.Intn(4) == 0,
					})
				}
			}
			for j := range seen {
				localDeps = append(localDeps, names[j])
			}
			sort.Strings(localDeps)

			if injectMismatch && i == n-1 && len(imps) > 0 {
				// Drop one Header.Import while keeping LocalDeps intact to exercise fallback.
				imps = imps[1:]
			}

			nodes[names[i]] = &PlannedModule{
				Module: names[i],
				Header: ParsedHeader{
					IsModule: isMod,
					Imports:  imps,
				},
				LocalDeps: localDeps,
			}
		}

		assertLevelModuleGraphMatchesRef(t, fmt.Sprintf("trial_%d_n%d", trial, n), nodes)
	}
}

func TestLevelModuleGraphTopologiesMatchRef(t *testing.T) {
	t.Run("diamond_ladder_160", func(t *testing.T) {
		const n = 160
		nodes := make(map[string]*PlannedModule, n)
		names := make([]string, n)
		for i := 0; i < n; i++ {
			names[i] = fmt.Sprintf("D.M%03d", i)
		}
		for i := 0; i < n; i++ {
			hdr := ParsedHeader{IsModule: i%5 != 0}
			var deps []string
			if layer := i / 2; layer > 0 {
				p0, p1 := (layer-1)*2, (layer-1)*2+1
				hdr.Imports = []leanlex.ImportSpec{
					{Module: names[p0], IsExported: i%2 == 0, ImportAll: i%4 == 0, IsMeta: i%2 == 1},
					{Module: names[p1], IsExported: i%2 == 1, ImportAll: i%3 == 0, IsMeta: i%6 == 0},
				}
				deps = []string{names[p0], names[p1]}
			}
			nodes[names[i]] = &PlannedModule{Module: names[i], Header: hdr, LocalDeps: deps}
		}
		assertLevelModuleGraphMatchesRef(t, "diamond_ladder_160", nodes)
	})

	t.Run("dense_dag_120", func(t *testing.T) {
		const n = 120
		nodes := make(map[string]*PlannedModule, n)
		names := make([]string, n)
		for i := 0; i < n; i++ {
			names[i] = fmt.Sprintf("Dense.M%03d", i)
		}
		for i := 0; i < n; i++ {
			hdr := ParsedHeader{IsModule: i%2 == 0}
			var deps []string
			for k := 1; k <= 20 && k <= i; k++ {
				j := i - k
				hdr.Imports = append(hdr.Imports, leanlex.ImportSpec{
					Module:     names[j],
					IsExported: (i+k)%2 == 0,
					ImportAll:  (i+k)%4 == 0,
					IsMeta:     (i+k)%5 == 0,
				})
				deps = append(deps, names[j])
			}
			sort.Strings(deps)
			nodes[names[i]] = &PlannedModule{Module: names[i], Header: hdr, LocalDeps: deps}
		}
		assertLevelModuleGraphMatchesRef(t, "dense_dag_120", nodes)
	})
}
