package workspace

import (
	"bytes"
	"context"
	"crypto/sha256"
	"fmt"
	"math/rand"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

// referenceComputeExternalDigestAndMTime computes the exact LFEXTMOD1 digest and
// maxMTime using a fresh map-based BFS and unbuffered WriteFramed/WriteUint64
// calls with no cross-call state, serving as an independent oracle for
// externalImportCache's bitmap + pre-encoded frame implementation.
func referenceComputeExternalDigestAndMTime(
	t *testing.T,
	tc Toolchain,
	pkgDirs []ReadOnlySearchDir,
	seedModules []string,
	localMods map[string]bool,
) (Hash256, time.Time) {
	t.Helper()
	oracle := newExternalImportCache(tc, pkgDirs, nil, nil, true)

	type refRec struct {
		status       uint8
		searchDir    string
		parts        []externalPartHash
		imports      []string
		maxMTime     time.Time
		fallbackFull bool
	}
	visited := make(map[string]refRec)
	queued := make(map[string]bool)
	var queue []string
	enqueue := func(m string) {
		if m == "" || localMods[m] || queued[m] {
			return
		}
		queued[m] = true
		queue = append(queue, m)
	}
	for _, s := range seedModules {
		enqueue(s)
	}

	usedDirs := make(map[string]bool)
	fallbackDirs := make(map[string]bool)
	for len(queue) > 0 {
		mod := queue[0]
		queue = queue[1:]
		loc, err := oracle.locateModule(mod)
		if err != nil {
			t.Fatalf("reference locateModule(%q): %v", mod, err)
		}
		rec := refRec{status: loc.status, searchDir: loc.searchDir}
		if loc.status == 2 {
			usedDirs[loc.searchDir] = true
			rec.imports, rec.fallbackFull = oracle.decodeLocatedModuleImports(mod, loc)
			if rec.fallbackFull {
				for _, pd := range oracle.pkgDirs {
					fallbackDirs[pd] = true
				}
			}
			for _, imp := range rec.imports {
				enqueue(imp)
			}
			for _, lp := range loc.parts {
				sum, err := fsutil.StrictHashFileWithOptions(lp.path, lp.info, fsutil.HashOptions{NoCache: true})
				if err != nil {
					t.Fatalf("reference hash(%q): %v", lp.path, err)
				}
				rec.parts = append(rec.parts, externalPartHash{suffix: lp.suffix, sum: sum})
				if lp.info != nil {
					if mt := donorPartFreshMTime(lp.path, lp.info); mt.After(rec.maxMTime) {
						rec.maxMTime = mt
					}
				}
			}
		}
		visited[mod] = rec
	}

	names := make([]string, 0, len(visited))
	for m := range visited {
		names = append(names, m)
	}
	sort.Strings(names)

	var maxMTime time.Time
	h := sha256.New()
	fsutil.WriteFramed(h, []byte("LFEXTMOD1"))
	fsutil.WriteFramed(h, tc.Digest[:])
	fsutil.WriteUint64(h, uint64(len(names)))
	for _, m := range names {
		rec := visited[m]
		fsutil.WriteFramed(h, []byte(m))
		_, _ = h.Write([]byte{rec.status})
		if rec.status == 2 {
			if rec.maxMTime.After(maxMTime) {
				maxMTime = rec.maxMTime
			}
			fsutil.WriteUint64(h, uint64(len(rec.parts)))
			for _, p := range rec.parts {
				fsutil.WriteFramed(h, []byte(p.suffix))
				fsutil.WriteFramed(h, p.sum[:])
			}
		}
	}

	var natEntries []externalPartHash
	for sd := range usedDirs {
		libs, natMTime, err := oracle.nativeLibHashes(sd)
		if err != nil {
			t.Fatalf("reference nativeLibHashes(%q): %v", sd, err)
		}
		if natMTime.After(maxMTime) {
			maxMTime = natMTime
		}
		natEntries = append(natEntries, libs...)
	}
	sort.Slice(natEntries, func(i, j int) bool {
		if natEntries[i].suffix != natEntries[j].suffix {
			return natEntries[i].suffix < natEntries[j].suffix
		}
		return bytes.Compare(natEntries[i].sum[:], natEntries[j].sum[:]) < 0
	})
	fsutil.WriteUint64(h, uint64(len(natEntries)))
	for _, nl := range natEntries {
		fsutil.WriteFramed(h, []byte(nl.suffix))
		fsutil.WriteFramed(h, nl.sum[:])
	}

	var fbSums []Hash256
	for sd := range fallbackDirs {
		sum, fbMTime, err := oracle.fallbackDirTreeHash(sd)
		if err != nil {
			t.Fatalf("reference fallbackDirTreeHash(%q): %v", sd, err)
		}
		if fbMTime.After(maxMTime) {
			maxMTime = fbMTime
		}
		fbSums = append(fbSums, sum)
	}
	sort.Slice(fbSums, func(i, j int) bool {
		return bytes.Compare(fbSums[i][:], fbSums[j][:]) < 0
	})
	fsutil.WriteUint64(h, uint64(len(fbSums)))
	for _, s := range fbSums {
		fsutil.WriteFramed(h, s[:])
	}

	var out Hash256
	copy(out[:], h.Sum(nil))
	return out, maxMTime
}

func assertExternalCacheInvariants(t *testing.T, c *externalImportCache) {
	t.Helper()
	if len(c.ordered) != len(c.mods) {
		t.Fatalf("len(c.ordered)=%d != len(c.mods)=%d", len(c.ordered), len(c.mods))
	}
	if c.orderedSorted < 0 || c.orderedSorted > len(c.ordered) {
		t.Fatalf("orderedSorted=%d out of range [0,%d]", c.orderedSorted, len(c.ordered))
	}
	for i, w := range c.visitBits {
		if w != 0 {
			t.Fatalf("c.visitBits[%d] = 0x%x after call, want 0", i, w)
		}
	}
	seenIDs := make([]bool, len(c.mods))
	for i, n := range c.ordered {
		if n == nil {
			t.Fatalf("c.ordered[%d] is nil", i)
		}
		if i > 0 && i < c.orderedSorted && c.ordered[i-1].name >= n.name {
			t.Fatalf("c.ordered prefix not strictly sorted at %d: %q >= %q", i, c.ordered[i-1].name, n.name)
		}
		if n.id < 0 || n.id >= len(c.mods) {
			t.Fatalf("node %q id=%d out of range [0,%d)", n.name, n.id, len(c.mods))
		}
		if seenIDs[n.id] {
			t.Fatalf("duplicate node id %d on %q", n.id, n.name)
		}
		seenIDs[n.id] = true
		if c.mods[n.name] != n {
			t.Fatalf("c.mods[%q] mismatch", n.name)
		}
		if n.depsResolved {
			wantCount := 0
			for _, imp := range n.imports {
				if imp == "" {
					continue
				}
				if c.mods[imp] == nil {
					t.Fatalf("node %q has depsResolved=true but import %q is absent from c.mods", n.name, imp)
				}
				wantCount++
			}
			if n.status == 2 && len(n.deps) != wantCount {
				t.Fatalf("node %q len(deps)=%d != non-empty imports %d", n.name, len(n.deps), wantCount)
			}
		}
	}
}

func TestExternalImportBitmapHiddenChildNeverPoisonsCache(t *testing.T) {
	tcID := mockTestToolchain(t)
	ctx := context.Background()
	proj := t.TempDir()
	writeTBFile(t, filepath.Join(proj, "lean-toolchain"), tcID+"\n")
	tc, err := toolchain.Resolve(ctx, proj, toolchain.ResolveOptions{})
	if err != nil {
		t.Fatalf("toolchain.Resolve: %v", err)
	}

	t.Run("direct_hidden_child", func(t *testing.T) {
		pkgLib := filepath.Join(t.TempDir(), "dep", ".lake", "build", "lib", "lean")
		writeSyntheticOlean(t, filepath.Join(pkgLib, "Foo.olean"), []string{"Child"})
		writeSyntheticOlean(t, filepath.Join(pkgLib, "Child.olean"), nil)
		pkgDirs := []ReadOnlySearchDir{ReadOnlySearchDir(pkgLib)}

		wantShadowed, wantShadowedMT := referenceComputeExternalDigestAndMTime(t, tc, pkgDirs, []string{"Foo"}, map[string]bool{"Child": true})
		wantFull, wantFullMT := referenceComputeExternalDigestAndMTime(t, tc, pkgDirs, []string{"Foo"}, nil)
		if wantShadowed == wantFull {
			t.Fatalf("expected distinct shadowed vs full digests")
		}

		c := newExternalImportCache(tc, pkgDirs, nil, nil, false)
		local := map[string]bool{"Child": true}

		// First shadowed traversal: Child is hidden before entering c.mods.
		d1, mt1, err := c.computeDigestWithMTime(tc, []string{"Foo"}, local)
		if err != nil {
			t.Fatalf("first shadowed: %v", err)
		}
		if d1 != wantShadowed || !mt1.Equal(wantShadowedMT) {
			t.Fatalf("first shadowed got (%s, %v), want (%s, %v)", d1.Hex(), mt1, wantShadowed.Hex(), wantShadowedMT)
		}
		if len(c.mods) != 1 || c.hasLocalCollision(local) || len(c.digestBySeeds) != 0 {
			t.Fatalf("unexpected state after shadowed traversal: mods=%d collision=%v seeds=%d",
				len(c.mods), c.hasLocalCollision(local), len(c.digestBySeeds))
		}
		if c.mods["Foo"].depsResolved {
			t.Fatalf("Foo.depsResolved must stay false while Child is unresolved")
		}
		assertExternalCacheInvariants(t, c)

		// Repeat shadowed traversal must not serve an unshadowed result or cache a partial seed.
		d2, mt2, err := c.computeDigestWithMTime(tc, []string{"Foo"}, local)
		if err != nil {
			t.Fatalf("second shadowed: %v", err)
		}
		if d2 != wantShadowed || !mt2.Equal(wantShadowedMT) || len(c.mods) != 1 || len(c.digestBySeeds) != 0 {
			t.Fatalf("second shadowed mismatch: (%s, %v) mods=%d seeds=%d", d2.Hex(), mt2, len(c.mods), len(c.digestBySeeds))
		}

		// Subsequent unrestricted traversal must discover Child and produce the full digest.
		d3, mt3, err := c.computeDigestWithMTime(tc, []string{"Foo"}, nil)
		if err != nil {
			t.Fatalf("unrestricted after shadowed: %v", err)
		}
		if d3 != wantFull || !mt3.Equal(wantFullMT) {
			t.Fatalf("unrestricted got (%s, %v), want (%s, %v)", d3.Hex(), mt3, wantFull.Hex(), wantFullMT)
		}
		if len(c.mods) != 2 || len(c.digestBySeeds) != 1 {
			t.Fatalf("unexpected state after unrestricted: mods=%d seeds=%d",
				len(c.mods), len(c.digestBySeeds))
		}
		assertExternalCacheInvariants(t, c)

		// Shadowed traversal after unrestricted must still skip Child (and lazily resolve Foo.deps).
		d4, mt4, err := c.computeDigestWithMTime(tc, []string{"Foo"}, local)
		if err != nil {
			t.Fatalf("shadowed after unrestricted: %v", err)
		}
		if d4 != wantShadowed || !mt4.Equal(wantShadowedMT) {
			t.Fatalf("shadowed after unrestricted got (%s, %v), want (%s, %v)", d4.Hex(), mt4, wantShadowed.Hex(), wantShadowedMT)
		}
		if !c.mods["Foo"].depsResolved {
			t.Fatalf("Foo.depsResolved should lazily resolve once Child is in c.mods")
		}
		assertExternalCacheInvariants(t, c)

		// Repeat shadowed traversal now hits the resolved-deps + localCollision path.
		d5, mt5, err := c.computeDigestWithMTime(tc, []string{"Foo"}, local)
		if err != nil {
			t.Fatalf("repeat shadowed after resolved: %v", err)
		}
		if d5 != wantShadowed || !mt5.Equal(wantShadowedMT) {
			t.Fatalf("repeat shadowed got (%s, %v), want (%s, %v)", d5.Hex(), mt5, wantShadowed.Hex(), wantShadowedMT)
		}
		assertExternalCacheInvariants(t, c)
	})

	t.Run("two_hop_and_alternating_hidden_children", func(t *testing.T) {
		pkgLib := filepath.Join(t.TempDir(), "dep", ".lake", "build", "lib", "lean")
		writeSyntheticOlean(t, filepath.Join(pkgLib, "Root.olean"), []string{"Mid", "BranchB"})
		writeSyntheticOlean(t, filepath.Join(pkgLib, "Mid.olean"), []string{"DeepChild"})
		writeSyntheticOlean(t, filepath.Join(pkgLib, "DeepChild.olean"), nil)
		writeSyntheticOlean(t, filepath.Join(pkgLib, "BranchB.olean"), []string{"SideLeaf"})
		writeSyntheticOlean(t, filepath.Join(pkgLib, "SideLeaf.olean"), nil)
		writeSyntheticOlean(t, filepath.Join(pkgLib, "OtherRoot.olean"), []string{"DeepChild"})
		pkgDirs := []ReadOnlySearchDir{ReadOnlySearchDir(pkgLib)}

		c := newExternalImportCache(tc, pkgDirs, nil, nil, false)
		steps := []struct {
			name  string
			seeds []string
			local map[string]bool
		}{
			{"hide_deep", []string{"Root"}, map[string]bool{"DeepChild": true}},
			{"hide_deep_again", []string{"Root"}, map[string]bool{"DeepChild": true, "Unrelated": true}},
			{"hide_side", []string{"Root"}, map[string]bool{"SideLeaf": true}},
			{"discover_deep_via_other_root", []string{"OtherRoot"}, nil},
			{"hide_deep_after_other_root", []string{"Root"}, map[string]bool{"DeepChild": true}},
			{"full_root", []string{"Root"}, nil},
			{"full_root_cached", []string{"Root"}, map[string]bool{"App.None": true}},
			{"hide_mid", []string{"Root"}, map[string]bool{"Mid": true}},
			{"hide_branchb", []string{"Root"}, map[string]bool{"BranchB": true}},
		}
		for _, st := range steps {
			gotD, gotMT, err := c.computeDigestWithMTime(tc, st.seeds, st.local)
			if err != nil {
				t.Fatalf("%s: %v", st.name, err)
			}
			wantD, wantMT := referenceComputeExternalDigestAndMTime(t, tc, pkgDirs, st.seeds, st.local)
			if gotD != wantD || !gotMT.Equal(wantMT) {
				t.Fatalf("%s got (%s, %v), want (%s, %v)", st.name, gotD.Hex(), gotMT, wantD.Hex(), wantMT)
			}
			assertExternalCacheInvariants(t, c)
		}
	})
}

func TestExternalImportBitmapCyclesFallbackAndMultiWordDiff(t *testing.T) {
	tcID := mockTestToolchain(t)
	ctx := context.Background()
	proj := t.TempDir()
	writeTBFile(t, filepath.Join(proj, "lean-toolchain"), tcID+"\n")
	tc, err := toolchain.Resolve(ctx, proj, toolchain.ResolveOptions{})
	if err != nil {
		t.Fatalf("toolchain.Resolve: %v", err)
	}

	root := t.TempDir()
	pkg1 := filepath.Join(root, "pkg1", ".lake", "build", "lib", "lean")
	pkg2 := filepath.Join(root, "pkg2", ".lake", "build", "lib", "lean")
	writeTBFile(t, filepath.Join(filepath.Dir(pkg1), "libone.so"), "native-one")
	writeTBFile(t, filepath.Join(filepath.Dir(pkg2), "libtwo.so"), "native-two")

	// Build 140 modules spanning 3 uint64 bitmap words (0..63, 64..127, 128..139):
	// - Package precedence: Ext.Shared exists in both pkg1 and pkg2 (pkg1 must win).
	// - Cycles: self-loop Cyc.Self, 2-cycle Cyc.A <-> Cyc.B, 3-cycle Cyc.X -> Cyc.Y -> Cyc.Z -> Cyc.X with exit Cyc.Exit.
	// - Missing modules (Missing.A, Missing.B) and sysroot (Init).
	// - Corrupt .olean triggering fallbackFull with sibling .lean imports.
	// - Varied sidecar artifacts (.olean.server, .olean.private, .ir.sig, .ir) with staggered mtimes.
	baseTime := time.Date(2026, 6, 1, 12, 0, 0, 0, time.UTC)
	setMTime := func(path string, offsetSec int) {
		mt := baseTime.Add(time.Duration(offsetSec) * time.Second)
		if err := os.Chtimes(path, mt, mt); err != nil {
			t.Fatalf("chtimes %s: %v", path, err)
		}
	}

	var allMods []string
	for i := 0; i < 140; i++ {
		mod := fmt.Sprintf("Ext.M%03d", i)
		allMods = append(allMods, mod)
		var imps []string
		if i > 0 {
			imps = append(imps, fmt.Sprintf("Ext.M%03d", i-1))
		}
		if i >= 5 {
			imps = append(imps, fmt.Sprintf("Ext.M%03d", i-5))
		}
		if i%17 == 0 {
			imps = append(imps, "Init")
		}
		if i%23 == 0 {
			imps = append(imps, "Missing.A")
		}
		if i%31 == 0 {
			imps = append(imps, "Ext.Shared")
		}
		dir := pkg1
		if i%2 == 1 {
			dir = pkg2
		}
		stem := filepath.Join(dir, "Ext", fmt.Sprintf("M%03d", i))
		writeSyntheticOlean(t, stem+".olean", imps)
		setMTime(stem+".olean", i+1)
		if i%3 == 0 {
			writeTBFile(t, stem+".olean.server", fmt.Sprintf("srv-%d", i))
			setMTime(stem+".olean.server", i+200)
		}
		if i%5 == 0 {
			writeTBFile(t, stem+".olean.private", fmt.Sprintf("priv-%d", i))
			setMTime(stem+".olean.private", i+400)
		}
		if i%7 == 0 {
			writeTBFile(t, stem+".ir.sig", fmt.Sprintf("irsig-%d", i))
			writeTBFile(t, stem+".ir", fmt.Sprintf("ir-%d", i))
			setMTime(stem+".ir", i+600)
		}
	}

	// Precedence shadowing across pkg1 vs pkg2.
	writeSyntheticOlean(t, filepath.Join(pkg1, "Ext", "Shared.olean"), []string{"Ext.M002"})
	writeSyntheticOlean(t, filepath.Join(pkg2, "Ext", "Shared.olean"), []string{"Ext.M130", "Missing.B"})
	allMods = append(allMods, "Ext.Shared")

	// Cycles: self-loop, 2-cycle, 3-cycle with shadowed exit.
	writeSyntheticOlean(t, filepath.Join(pkg1, "Cyc", "Self.olean"), []string{"Cyc.Self", "Ext.M000"})
	writeSyntheticOlean(t, filepath.Join(pkg1, "Cyc", "A.olean"), []string{"Cyc.B"})
	writeSyntheticOlean(t, filepath.Join(pkg2, "Cyc", "B.olean"), []string{"Cyc.A", "Cyc.Exit"})
	writeSyntheticOlean(t, filepath.Join(pkg1, "Cyc", "Exit.olean"), []string{"Ext.M010"})
	writeSyntheticOlean(t, filepath.Join(pkg1, "Cyc", "X.olean"), []string{"Cyc.Y"})
	writeSyntheticOlean(t, filepath.Join(pkg1, "Cyc", "Y.olean"), []string{"Cyc.Z", "Cyc.Exit"})
	writeSyntheticOlean(t, filepath.Join(pkg2, "Cyc", "Z.olean"), []string{"Cyc.X", "Init"})
	allMods = append(allMods, "Cyc.Self", "Cyc.A", "Cyc.B", "Cyc.Exit", "Cyc.X", "Cyc.Y", "Cyc.Z")

	// Corrupt .olean triggering fallbackFull + sibling .lean import scanning.
	corruptOlean := filepath.Join(pkg1, "Fallback", "Bad.olean")
	writeTBFile(t, corruptOlean, "olean\x99corrupt-header-payload")
	setMTime(corruptOlean, 900)
	writeTBFile(t, filepath.Join(root, "pkg1", "Fallback", "Bad.lean"), "import Ext.M064\nimport Fallback.Child\n")
	writeSyntheticOlean(t, filepath.Join(pkg2, "Fallback", "Child.olean"), []string{"Ext.M063"})
	allMods = append(allMods, "Fallback.Bad", "Fallback.Child")

	pkgDirs := []ReadOnlySearchDir{ReadOnlySearchDir(pkg1), ReadOnlySearchDir(pkg2)}
	c := newExternalImportCache(tc, pkgDirs, nil, nil, false)

	// Deterministic directed cases first (empty seeds, all-shadowed, cycles, fallback, bitmap boundary 63/64/127/128).
	directed := []struct {
		name  string
		seeds []string
		local map[string]bool
	}{
		{"empty_seeds", nil, nil},
		{"blank_and_shadowed_seeds", []string{"", "Ext.M000"}, map[string]bool{"Ext.M000": true}},
		{"self_cycle", []string{"Cyc.Self"}, nil},
		{"two_cycle_shadowed_exit", []string{"Cyc.A"}, map[string]bool{"Cyc.Exit": true}},
		{"two_cycle_full", []string{"Cyc.A"}, nil},
		{"three_cycle_shadowed_init", []string{"Cyc.X"}, map[string]bool{"Init": true}},
		{"three_cycle_full", []string{"Cyc.X"}, nil},
		{"fallback_shadowed_child", []string{"Fallback.Bad"}, map[string]bool{"Fallback.Child": true}},
		{"fallback_full", []string{"Fallback.Bad"}, nil},
		{"fallback_cached_hit", []string{"Fallback.Bad"}, map[string]bool{"App.Unrelated": true}},
		{"boundary_63", []string{"Ext.M063"}, nil},
		{"boundary_64", []string{"Ext.M064"}, nil},
		{"boundary_127", []string{"Ext.M127"}, nil},
		{"boundary_128", []string{"Ext.M128"}, nil},
		{"all_word_span_with_dups", []string{"Ext.M139", "Ext.M139", "", "Cyc.X", "Missing.B"}, nil},
		{"shadow_missing_and_sysroot", []string{"Ext.M139"}, map[string]bool{"Missing.A": true, "Init": true, "Ext.M005": false}},
	}
	for _, tcCase := range directed {
		gotD, gotMT, err := c.computeDigestWithMTime(tc, tcCase.seeds, tcCase.local)
		if err != nil {
			t.Fatalf("%s: %v", tcCase.name, err)
		}
		wantD, wantMT := referenceComputeExternalDigestAndMTime(t, tc, pkgDirs, tcCase.seeds, tcCase.local)
		if gotD != wantD || !gotMT.Equal(wantMT) {
			t.Fatalf("%s got (%s, %v), want (%s, %v)", tcCase.name, gotD.Hex(), gotMT, wantD.Hex(), wantMT)
		}
		assertExternalCacheInvariants(t, c)
	}

	// Randomized differential sequence on a fresh cache to exercise arbitrary discovery orders
	// and incremental bitmap growth across 80 calls.
	rng := rand.New(rand.NewSource(20261226))
	cRand := newExternalImportCache(tc, pkgDirs, nil, nil, false)
	candidates := append(append([]string(nil), allMods...), "Init", "Missing.A", "Missing.B", "Missing.C")
	for step := 0; step < 80; step++ {
		numSeeds := 1 + rng.Intn(4)
		seeds := make([]string, 0, numSeeds)
		for k := 0; k < numSeeds; k++ {
			seeds = append(seeds, candidates[rng.Intn(len(candidates))])
		}
		var local map[string]bool
		switch rng.Intn(4) {
		case 0:
			local = nil
		case 1:
			local = map[string]bool{"App.LocalA": true, "App.LocalB": true}
		case 2:
			local = map[string]bool{
				candidates[rng.Intn(len(candidates))]: true,
				candidates[rng.Intn(len(candidates))]: false,
				"App.LocalC":                          true,
			}
		case 3:
			local = map[string]bool{
				candidates[rng.Intn(len(candidates))]: true,
				candidates[rng.Intn(len(candidates))]: true,
			}
		}

		gotD, gotMT, err := cRand.computeDigestWithMTime(tc, seeds, local)
		if err != nil {
			t.Fatalf("rand step %d (seeds=%v local=%v): %v", step, seeds, local, err)
		}
		wantD, wantMT := referenceComputeExternalDigestAndMTime(t, tc, pkgDirs, seeds, local)
		if gotD != wantD || !gotMT.Equal(wantMT) {
			t.Fatalf("rand step %d (seeds=%v local=%v): got (%s, %v), want (%s, %v)",
				step, seeds, local, gotD.Hex(), gotMT, wantD.Hex(), wantMT)
		}
		assertExternalCacheInvariants(t, cRand)
	}
}

func TestExternalImportBitmapErrorLeavesCacheCleanAndDeterministic(t *testing.T) {
	if os.Geteuid() == 0 {
		t.Skip("root ignores chmod 0o000 read permissions")
	}
	tcID := mockTestToolchain(t)
	ctx := context.Background()
	proj := t.TempDir()
	writeTBFile(t, filepath.Join(proj, "lean-toolchain"), tcID+"\n")
	tc, err := toolchain.Resolve(ctx, proj, toolchain.ResolveOptions{})
	if err != nil {
		t.Fatalf("toolchain.Resolve: %v", err)
	}

	pkgLib := filepath.Join(t.TempDir(), "dep", ".lake", "build", "lib", "lean")
	writeSyntheticOlean(t, filepath.Join(pkgLib, "Good.olean"), []string{"GoodLeaf"})
	writeSyntheticOlean(t, filepath.Join(pkgLib, "GoodLeaf.olean"), nil)
	writeSyntheticOlean(t, filepath.Join(pkgLib, "Bad1.olean"), []string{"Good"})
	bad1Srv := filepath.Join(pkgLib, "Bad1.olean.server")
	writeTBFile(t, bad1Srv, "bad1-srv")
	writeSyntheticOlean(t, filepath.Join(pkgLib, "Bad2.olean"), nil)
	bad2Srv := filepath.Join(pkgLib, "Bad2.olean.server")
	writeTBFile(t, bad2Srv, "bad2-srv")

	if err := os.Chmod(bad1Srv, 0o000); err != nil {
		t.Fatal(err)
	}
	if err := os.Chmod(bad2Srv, 0o000); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() {
		_ = os.Chmod(bad1Srv, 0o644)
		_ = os.Chmod(bad2Srv, 0o644)
	})

	pkgDirs := []ReadOnlySearchDir{ReadOnlySearchDir(pkgLib)}
	c := newExternalImportCache(tc, pkgDirs, nil, nil, false)

	// Populate Good first so the error path mixes cached and uncached nodes.
	wantGood, wantGoodMT := referenceComputeExternalDigestAndMTime(t, tc, pkgDirs, []string{"Good"}, nil)
	gotGood, gotGoodMT, err := c.computeDigestWithMTime(tc, []string{"Good"}, nil)
	if err != nil || gotGood != wantGood || !gotGoodMT.Equal(wantGoodMT) {
		t.Fatalf("Good failed: (%s, %v, %v)", gotGood.Hex(), gotGoodMT, err)
	}
	modsBefore := len(c.mods)

	// Repeated failing calls must deterministically report bad1Srv and never pollute c.mods/c.ordered.
	for iter := 0; iter < 5; iter++ {
		_, _, err := c.computeDigestWithMTime(tc, []string{"Good", "Bad1", "Bad2"}, nil)
		if err == nil || !strings.Contains(err.Error(), bad1Srv) {
			t.Fatalf("iter %d: got err=%v, want error naming %q", iter, err, bad1Srv)
		}
		if len(c.mods) != modsBefore {
			t.Fatalf("iter %d: failed call polluted c.mods (%d -> %d)", iter, modsBefore, len(c.mods))
		}
		assertExternalCacheInvariants(t, c)
	}

	// Restoring permissions allows the previously failed modules to resolve cleanly.
	if err := os.Chmod(bad1Srv, 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.Chmod(bad2Srv, 0o644); err != nil {
		t.Fatal(err)
	}
	gotAll, gotAllMT, err := c.computeDigestWithMTime(tc, []string{"Good", "Bad1", "Bad2"}, nil)
	if err != nil {
		t.Fatalf("post-recovery digest: %v", err)
	}
	wantAll, wantAllMT := referenceComputeExternalDigestAndMTime(t, tc, pkgDirs, []string{"Good", "Bad1", "Bad2"}, nil)
	if gotAll != wantAll || !gotAllMT.Equal(wantAllMT) {
		t.Fatalf("post-recovery got (%s, %v), want (%s, %v)", gotAll.Hex(), gotAllMT, wantAll.Hex(), wantAllMT)
	}
	assertExternalCacheInvariants(t, c)
	// Verify --no-cache bypasses poisoned persistent caches and matches reference.
	poison := newCountingExternalStampCache()
	goodOlean := filepath.Join(pkgLib, "Good.olean")
	if st, sErr := os.Stat(goodOlean); sErr == nil {
		if stamp, ok := fsutil.StrictStampFromStat(st); ok {
			poison.StoreDigest(goodOlean, stamp, fsutil.Hash256{0xde, 0xad})
			poison.StoreOleanImports(goodOlean, stamp, []string{"NonExistentPoisonedDep"}, true)
		}
	}
	poison.digestHits, poison.digestMisses, poison.digestStores = 0, 0, 0
	noCacheInst := newExternalImportCache(tc, pkgDirs, poison, poison, true)
	gotNoCache, gotNoCacheMT, err := noCacheInst.computeDigestWithMTime(tc, []string{"Good"}, nil)
	if err != nil {
		t.Fatalf("noCache digest: %v", err)
	}
	if gotNoCache != wantGood || !gotNoCacheMT.Equal(wantGoodMT) {
		t.Fatalf("noCache got (%s, %v), want (%s, %v)", gotNoCache.Hex(), gotNoCacheMT, wantGood.Hex(), wantGoodMT)
	}
	if poison.digestHits != 0 || poison.digestMisses != 0 || poison.digestStores != 0 {
		t.Fatalf("noCache touched persistent cache: hits=%d misses=%d stores=%d",
			poison.digestHits, poison.digestMisses, poison.digestStores)
	}

	// Wave-0 seed error must precede a wave-1 error from a previously hidden dep of a cached seed.
	writeSyntheticOlean(t, filepath.Join(pkgLib, "CachedRoot.olean"), []string{"HiddenBad"})
	writeSyntheticOlean(t, filepath.Join(pkgLib, "HiddenBad.olean"), nil)
	hiddenBadSrv := filepath.Join(pkgLib, "HiddenBad.olean.server")
	writeTBFile(t, hiddenBadSrv, "hidden-bad-srv")
	writeSyntheticOlean(t, filepath.Join(pkgLib, "LaterSeed.olean"), nil)
	laterSeedSrv := filepath.Join(pkgLib, "LaterSeed.olean.server")
	writeTBFile(t, laterSeedSrv, "later-seed-srv")
	if err := os.Chmod(hiddenBadSrv, 0o000); err != nil {
		t.Fatal(err)
	}
	if err := os.Chmod(laterSeedSrv, 0o000); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() {
		_ = os.Chmod(hiddenBadSrv, 0o644)
		_ = os.Chmod(laterSeedSrv, 0o644)
	})
	cWave := newExternalImportCache(tc, pkgDirs, nil, nil, false)
	if _, _, err := cWave.computeDigestWithMTime(tc, []string{"CachedRoot"}, map[string]bool{"HiddenBad": true}); err != nil {
		t.Fatalf("prime CachedRoot with HiddenBad shadowed: %v", err)
	}
	for iter := 0; iter < 5; iter++ {
		_, _, err := cWave.computeDigestWithMTime(tc, []string{"CachedRoot", "LaterSeed"}, nil)
		if err == nil || !strings.Contains(err.Error(), laterSeedSrv) {
			t.Fatalf("iter %d: got err=%v, want wave-0 seed error %q before wave-1 %q", iter, err, laterSeedSrv, hiddenBadSrv)
		}
		assertExternalCacheInvariants(t, cWave)
	}
}

func TestExternalImportBitmapSparseIndependentModulesAvoidFullScan(t *testing.T) {
	tcID := mockTestToolchain(t)
	ctx := context.Background()
	proj := t.TempDir()
	writeTBFile(t, filepath.Join(proj, "lean-toolchain"), tcID+"\n")
	tc, err := toolchain.Resolve(ctx, proj, toolchain.ResolveOptions{})
	if err != nil {
		t.Fatalf("toolchain.Resolve: %v", err)
	}

	pkgLib := filepath.Join(t.TempDir(), "dep", ".lake", "build", "lib", "lean")
	const nMods = 128
	allSeeds := make([]string, nMods)
	for i := 0; i < nMods; i++ {
		mod := fmt.Sprintf("Indep.M%03d", i)
		allSeeds[i] = mod
		writeSyntheticOlean(t, filepath.Join(pkgLib, "Indep", fmt.Sprintf("M%03d.olean", i)), nil)
	}
	// Also add a few tiny 3-node independent chains to exercise the sparse sort path (1 < V, V*8 < M).
	for i := 0; i < 4; i++ {
		c0 := fmt.Sprintf("Tiny.C%d_0", i)
		c1 := fmt.Sprintf("Tiny.C%d_1", i)
		writeSyntheticOlean(t, filepath.Join(pkgLib, "Tiny", fmt.Sprintf("C%d_0.olean", i)), nil)
		writeSyntheticOlean(t, filepath.Join(pkgLib, "Tiny", fmt.Sprintf("C%d_1.olean", i)), []string{c0})
		writeSyntheticOlean(t, filepath.Join(pkgLib, "Tiny", fmt.Sprintf("C%d_2.olean", i)), []string{c1})
	}
	pkgDirs := []ReadOnlySearchDir{ReadOnlySearchDir(pkgLib)}

	c := newExternalImportCache(tc, pkgDirs, nil, nil, false)
	// Query each independent module one by one: sparse path must never sort all of c.ordered.
	for i := 0; i < nMods; i++ {
		gotD, gotMT, err := c.computeDigestWithMTime(tc, []string{allSeeds[i]}, nil)
		if err != nil {
			t.Fatalf("indep %d: %v", i, err)
		}
		if i%16 == 0 || i == nMods-1 {
			wantD, wantMT := referenceComputeExternalDigestAndMTime(t, tc, pkgDirs, []string{allSeeds[i]}, nil)
			if gotD != wantD || !gotMT.Equal(wantMT) {
				t.Fatalf("indep %d got (%s, %v), want (%s, %v)", i, gotD.Hex(), gotMT, wantD.Hex(), wantMT)
			}
		}
		assertExternalCacheInvariants(t, c)
	}
	if c.orderedSorted != 0 {
		t.Fatalf("expected sparse single-module queries to avoid sorting c.ordered, got orderedSorted=%d", c.orderedSorted)
	}

	// Sparse multi-node closures (3 nodes out of >128) must also skip sorting c.ordered and match reference.
	for i := 0; i < 4; i++ {
		seed := fmt.Sprintf("Tiny.C%d_2", i)
		gotD, gotMT, err := c.computeDigestWithMTime(tc, []string{seed}, nil)
		if err != nil {
			t.Fatalf("tiny %d: %v", i, err)
		}
		wantD, wantMT := referenceComputeExternalDigestAndMTime(t, tc, pkgDirs, []string{seed}, nil)
		if gotD != wantD || !gotMT.Equal(wantMT) {
			t.Fatalf("tiny %d got (%s, %v), want (%s, %v)", i, gotD.Hex(), gotMT, wantD.Hex(), wantMT)
		}
		assertExternalCacheInvariants(t, c)
	}
	if c.orderedSorted != 0 {
		t.Fatalf("expected sparse 3-node queries to keep orderedSorted=0, got %d", c.orderedSorted)
	}

	// Now run a dense query covering all independent modules; c.ordered should sort once and match reference.
	gotDense, gotDenseMT, err := c.computeDigestWithMTime(tc, allSeeds, nil)
	if err != nil {
		t.Fatalf("dense query: %v", err)
	}
	wantDense, wantDenseMT := referenceComputeExternalDigestAndMTime(t, tc, pkgDirs, allSeeds, nil)
	if gotDense != wantDense || !gotDenseMT.Equal(wantDenseMT) {
		t.Fatalf("dense got (%s, %v), want (%s, %v)", gotDense.Hex(), gotDenseMT, wantDense.Hex(), wantDenseMT)
	}
	if c.orderedSorted != len(c.ordered) {
		t.Fatalf("dense query should sort c.ordered (%d != %d)", c.orderedSorted, len(c.ordered))
	}
	assertExternalCacheInvariants(t, c)
}

func TestExternalImportBitmapRealMathlibDifferential(t *testing.T) {
	donorRoot := os.Getenv("LEAN_FAST_TEST_MATHLIB_DONOR")
	if donorRoot == "" {
		t.Skip("LEAN_FAST_TEST_MATHLIB_DONOR not set")
	}
	tcFile := filepath.Join(donorRoot, "lean-toolchain")
	if _, err := os.Stat(tcFile); err != nil {
		t.Skipf("real Mathlib donor unavailable at %s: %v", donorRoot, err)
	}
	ctx := context.Background()
	tc, err := toolchain.Resolve(ctx, donorRoot, toolchain.ResolveOptions{})
	if err != nil {
		t.Skipf("toolchain for donor %s unavailable: %v", donorRoot, err)
	}
	pkgRoot := filepath.Join(donorRoot, ".lake", "packages")
	ents, err := os.ReadDir(pkgRoot)
	if err != nil {
		t.Skipf("read donor packages: %v", err)
	}
	var pkgDirs []ReadOnlySearchDir
	for _, ent := range ents {
		if !ent.IsDir() {
			continue
		}
		libDir := filepath.Join(pkgRoot, ent.Name(), ".lake", "build", "lib", "lean")
		if st, err := os.Stat(libDir); err == nil && st.IsDir() {
			pkgDirs = append(pkgDirs, ReadOnlySearchDir(libDir))
		}
	}
	if len(pkgDirs) == 0 {
		t.Skip("no donor package lib/lean dirs found")
	}

	seedsList := [][]string{
		{"Init", "Mathlib.Data.Nat.Basic"},
		{"Init", "Mathlib.Data.Real.Basic"},
		{"Init", "Mathlib.Order.CompleteLattice.Basic"},
		{"Init", "Mathlib.Data.Real.Basic", "Mathlib.Topology.Basic"},
		{"Init", "Mathlib.Analysis.Calculus.Deriv.Basic"},
	}
	c := newExternalImportCache(tc, pkgDirs, nil, nil, false)
	for i, seeds := range seedsList {
		gotD, gotMT, err := c.computeDigestWithMTime(tc, seeds, map[string]bool{fmt.Sprintf("MyMath.Mod%03d", i): true})
		if err != nil {
			t.Fatalf("case %d (%v): %v", i, seeds, err)
		}
		wantD, wantMT := referenceComputeExternalDigestAndMTime(t, tc, pkgDirs, seeds, map[string]bool{fmt.Sprintf("MyMath.Mod%03d", i): true})
		if gotD != wantD || !gotMT.Equal(wantMT) {
			t.Fatalf("case %d (%v): got (%s, %v), want (%s, %v)", i, seeds, gotD.Hex(), gotMT, wantD.Hex(), wantMT)
		}
		assertExternalCacheInvariants(t, c)
	}

	// Also verify shadowing an actual resolved dependency of Mathlib.Data.Real.Basic when present in the donor.
	realNode := c.mods["Mathlib.Data.Real.Basic"]
	if realNode == nil || realNode.status != 2 || len(realNode.imports) == 0 {
		t.Skip("donor does not include Mathlib.Data.Real.Basic with decoded imports")
	}
	shadowTarget := ""
	for _, imp := range realNode.imports {
		if imp != "" && imp != "Init" && imp != "Mathlib.Data.Real.Basic" {
			if dep := c.mods[imp]; dep != nil && dep.status == 2 {
				shadowTarget = imp
				break
			}
		}
	}
	if shadowTarget == "" {
		t.Skip("no external dependency found under Mathlib.Data.Real.Basic to shadow")
	}
	shadowLocal := map[string]bool{shadowTarget: true}
	gotShadow, gotShadowMT, err := c.computeDigestWithMTime(tc, []string{"Init", "Mathlib.Data.Real.Basic"}, shadowLocal)
	if err != nil {
		t.Fatalf("shadowed Mathlib (%s): %v", shadowTarget, err)
	}
	wantShadow, wantShadowMT := referenceComputeExternalDigestAndMTime(t, tc, pkgDirs, []string{"Init", "Mathlib.Data.Real.Basic"}, shadowLocal)
	if gotShadow != wantShadow || !gotShadowMT.Equal(wantShadowMT) {
		t.Fatalf("shadowed Mathlib (%s) got (%s, %v), want (%s, %v)", shadowTarget, gotShadow.Hex(), gotShadowMT, wantShadow.Hex(), wantShadowMT)
	}
	unshadowed, _, err := c.computeDigestWithMTime(tc, []string{"Init", "Mathlib.Data.Real.Basic"}, nil)
	if err != nil {
		t.Fatalf("unshadowed Mathlib: %v", err)
	}
	if gotShadow == unshadowed {
		t.Fatalf("expected shadowing %s to change Mathlib.Data.Real.Basic digest", shadowTarget)
	}
	assertExternalCacheInvariants(t, c)
}
