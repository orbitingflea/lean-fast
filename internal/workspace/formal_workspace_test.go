//go:build formal

package workspace

import (
	"crypto/sha256"
	"encoding/binary"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"testing"

	"github.com/orbitingflea/lean-fast/internal/leanlex"
)

func bools2() []bool { return []bool{false, true} }

func makeTestImportSpec(mod string, importAll, isExported, isMeta bool) ImportSpec {
	return ImportSpec{
		Module:     mod,
		ImportAll:  importAll,
		IsExported: isExported,
		IsMeta:     isMeta,
	}
}

func testHash(label string) Hash256 {
	return Hash256(sha256.Sum256([]byte(label)))
}

// TestFormalModuleCASAndVisibilityLattice exhaustively verifies I2:
//  1. Import visibility lattice (`computeImportAccess`, `BuildLocalArtsForModule`,
//     `levelModuleGraph`, `propagateRuntimeIR`) over all 2^3 module-mode and
//     all (2^3)^2 edge-flag combinations on 3-node chains and diamonds.
//  2. All 64 stored-vs-query strength-flag pairs for `MatchCASArtifactWithExactKey`
//     and `IsCompatibleStrongerModuleCASKey` (exact dominance: stored >= query).
//  3. Complete sensitivity of `ComputeModuleCASKeyForModule` and `metaMatchesModule`
//     to every soundness-relevant input dimension.
func TestFormalModuleCASAndVisibilityLattice(t *testing.T) {
	// Part 1: Exhaustive 3-node chain A -> B -> C over all module flags and edge flags.
	// 2^3 (IsModule for A,B,C) * 2^3 (edge A->B) * 2^3 (edge B->C) = 512 graphs.
	chainGraphs := 0
	for _, aMod := range bools2() {
		for _, bMod := range bools2() {
			for _, cMod := range bools2() {
				for abBits := 0; abBits < 8; abBits++ {
					abAll := abBits&1 != 0
					abExp := abBits&2 != 0
					abMeta := abBits&4 != 0
					for bcBits := 0; bcBits < 8; bcBits++ {
						bcAll := bcBits&1 != 0
						bcExp := bcBits&2 != 0
						bcMeta := bcBits&4 != 0
						chainGraphs++

						hA := ParsedHeader{IsModule: aMod, Imports: []ImportSpec{makeTestImportSpec("B", abAll, abExp, abMeta)}}
						hB := ParsedHeader{IsModule: bMod, Imports: []ImportSpec{makeTestImportSpec("C", bcAll, bcExp, bcMeta)}}
						hC := ParsedHeader{IsModule: cMod}
						depHeaders := map[string]ParsedHeader{"A": hA, "B": hB, "C": hC}

						resolved := map[string]ResolvedModuleArtifact{
							"B": {
								Module:     "B",
								IsModule:   bMod,
								OleanParts: []string{"/lib/B.olean", "/lib/B.olean.server", "/lib/B.olean.private"},
								IRParts:    []string{"/lib/B.ir.sig", "/lib/B.ir"},
							},
							"C": {
								Module:     "C",
								IsModule:   cMod,
								OleanParts: []string{"/lib/C.olean", "/lib/C.olean.server", "/lib/C.olean.private"},
								IRParts:    []string{"/lib/C.ir.sig", "/lib/C.ir"},
							},
						}

						arts, err := BuildLocalArtsForModule(hA, depHeaders, resolved)
						if err != nil {
							t.Fatalf("I2 violation: BuildLocalArtsForModule failed on valid artifacts (aMod=%v bMod=%v cMod=%v ab=%03b bc=%03b): %v",
								aMod, bMod, cMod, abBits, bcBits, err)
						}
						artByMod := make(map[string]LocalArtSpec, len(arts))
						for _, a := range arts {
							artByMod[a.Module] = a
						}

						// Reference reachability for private access:
						// Non-module A sees private exports of all reachable deps (B and C);
						// module A sees private exports of B iff abAll, and of C iff abAll && bcAll.
						wantPrivB := !aMod || abAll
						wantPrivC := !aMod || (abAll && bcAll)

						// A `module` consumer must NEVER receive `.olean.private` without an ImportAll path.
						if bMod {
							bArt := artByMod["B"]
							if wantPrivB && len(bArt.OleanParts) != 3 {
								t.Fatalf("I2 violation: B missing private parts when ImportAll active (aMod=%v ab=%03b): %+v", aMod, abBits, bArt)
							}
							if !wantPrivB && len(bArt.OleanParts) > 1 {
								t.Fatalf("I2 violation: B leaked .olean.private across plain import (aMod=%v ab=%03b): %+v", aMod, abBits, bArt)
							}
						}
						if cMod {
							cArt, hasC := artByMod["C"]
							if hasC && !wantPrivC && len(cArt.OleanParts) > 1 {
								t.Fatalf("I2 violation: C leaked .olean.private across plain transitive import (aMod=%v bMod=%v cMod=%v ab=%03b bc=%03b): %+v",
									aMod, bMod, cMod, abBits, bcBits, cArt)
							}
						}

						// Verify levelModuleGraph bitset DP matches computeImportAccess exactly,
						// and propagateRuntimeIR supplies NeedsRuntimeIR whenever BuildLocalArtsForModule demands IRParts.
						nodes := map[string]*PlannedModule{
							"A": {Module: "A", Header: hA, LocalDeps: []string{"B"}},
							"B": {Module: "B", Header: hB, LocalDeps: []string{"C"}},
							"C": {Module: "C", Header: hC},
						}
						levelNames, err := levelModuleGraph(nodes)
						if err != nil {
							t.Fatalf("I2 violation: levelModuleGraph failed on acyclic chain: %v", err)
						}
						propagateRuntimeIR(nodes, levelNames)

						if nodes["A"].PrivateExportDeps["B"] != wantPrivB {
							t.Fatalf("I2 violation: levelModuleGraph PrivateExportDeps[A][B]=%v want=%v (aMod=%v ab=%03b)",
								nodes["A"].PrivateExportDeps["B"], wantPrivB, aMod, abBits)
						}
						if nodes["A"].PrivateExportDeps["C"] != wantPrivC {
							t.Fatalf("I2 violation: levelModuleGraph PrivateExportDeps[A][C]=%v want=%v (aMod=%v ab=%03b bc=%03b)",
								nodes["A"].PrivateExportDeps["C"], wantPrivC, aMod, abBits, bcBits)
						}
						for _, m := range []string{"B", "C"} {
							if len(artByMod[m].IRParts) > 0 && !nodes[m].NeedsRuntimeIR {
								t.Fatalf("I2 violation: BuildLocalArtsForModule needed IR for %s but propagateRuntimeIR left NeedsRuntimeIR=false (aMod=%v bMod=%v cMod=%v ab=%03b bc=%03b)",
									m, aMod, bMod, cMod, abBits, bcBits)
							}
						}
					}
				}
			}
		}
	}

	// Verify diamond join: A imports B (plain) and C (import all); both import D (C via import all).
	// A (module) must gain PrivateExportDeps[D] via C without B leaking it when C is plain.
	for _, cToDAll := range bools2() {
		hA := ParsedHeader{IsModule: true, Imports: []ImportSpec{
			makeTestImportSpec("B", false, true, false),
			makeTestImportSpec("C", true, true, false),
		}}
		hB := ParsedHeader{IsModule: true, Imports: []ImportSpec{makeTestImportSpec("D", false, true, false)}}
		hC := ParsedHeader{IsModule: true, Imports: []ImportSpec{makeTestImportSpec("D", cToDAll, true, false)}}
		hD := ParsedHeader{IsModule: true}
		nodes := map[string]*PlannedModule{
			"A": {Module: "A", Header: hA, LocalDeps: []string{"B", "C"}},
			"B": {Module: "B", Header: hB, LocalDeps: []string{"D"}},
			"C": {Module: "C", Header: hC, LocalDeps: []string{"D"}},
			"D": {Module: "D", Header: hD},
		}
		if _, err := levelModuleGraph(nodes); err != nil {
			t.Fatalf("I2 violation: diamond levelModuleGraph failed: %v", err)
		}
		if nodes["A"].PrivateExportDeps["D"] != cToDAll {
			t.Fatalf("I2 violation: diamond PrivateExportDeps[A][D]=%v want=%v", nodes["A"].PrivateExportDeps["D"], cToDAll)
		}
	}

	// Verify BuildLocalArtsForModule fails closed when required .olean.private or .ir parts are missing.
	if _, err := BuildLocalArtsForModule(
		ParsedHeader{IsModule: true, Imports: []ImportSpec{makeTestImportSpec("B", true, true, false)}},
		map[string]ParsedHeader{"B": {IsModule: true}},
		map[string]ResolvedModuleArtifact{"B": {Module: "B", IsModule: true, OleanParts: []string{"/lib/B.olean"}}},
	); err == nil {
		t.Fatalf("I2 violation: BuildLocalArtsForModule accepted missing .olean.private for import all")
	}
	if _, err := BuildLocalArtsForModule(
		ParsedHeader{IsModule: true, Imports: []ImportSpec{makeTestImportSpec("B", false, false, true)}},
		map[string]ParsedHeader{"B": {IsModule: true}},
		map[string]ResolvedModuleArtifact{"B": {Module: "B", IsModule: true, OleanParts: []string{"/lib/B.olean"}}},
	); err == nil {
		t.Fatalf("I2 violation: BuildLocalArtsForModule accepted missing .ir parts for meta import")
	}

	// Part 2: Exhaustive 64-pair stronger-key lattice (8 stored flag triples x 8 query flag triples).
	tcDig := testHash("tc-v1")
	baseResolved := map[string]ResolvedModuleArtifact{
		"Dep": {
			Module:            "Dep",
			IsModule:          true,
			OleanExportHash:   "exp-pub-1",
			PrivateExportHash: "exp-priv-1",
			AxiomDigest:       "ax-1",
		},
	}
	basePM := PlannedModule{
		Module:           "App.Main",
		Header:           ParsedHeader{IsModule: true, Imports: []ImportSpec{makeTestImportSpec("Dep", false, true, false)}},
		HeaderRootStatus: HeaderRootListed,
		SourceHash:       testHash("src-1"),
		OptsHash:         testHash("opts-1"),
		LocalDeps:        []string{"Dep"},
		TransitiveDeps:   []string{"Dep"},
	}

	writeCASBundle := func(cacheRoot string, pm PlannedModule, hasStubbed bool) string {
		key := ComputeModuleCASKeyForModule(tcDig, "pkg", pm, baseResolved)
		ovLib := ModuleCASOverlayLib(cacheRoot, key)
		baseOlean := ModuleArtifactBase(string(ovLib), pm.Module)
		if err := os.MkdirAll(filepath.Dir(baseOlean), 0o755); err != nil {
			t.Fatal(err)
		}
		oParts := []string{baseOlean}
		if pm.Header.IsModule {
			oParts = append(oParts, baseOlean+".server", baseOlean+".private")
		}
		for _, p := range oParts {
			if err := os.WriteFile(p, []byte("olean-stub"), 0o644); err != nil {
				t.Fatal(err)
			}
		}
		var iParts []string
		if pm.NeedsRuntimeIR && pm.Header.IsModule {
			stem := baseOlean[:len(baseOlean)-len(".olean")]
			iParts = []string{stem + ".ir.sig", stem + ".ir"}
			for _, p := range iParts {
				if err := os.WriteFile(p, []byte("ir-stub"), 0o644); err != nil {
					t.Fatal(err)
				}
			}
		}
		meta := FastModuleMeta{
			SchemaVersion:        FastMetaSchemaVersion,
			Module:               pm.Module,
			IsModule:             pm.Header.IsModule,
			HeaderPrelude:        pm.Header.Prelude,
			DirectImports:        pm.Header.Imports,
			HeaderRootStatus:     pm.HeaderRootStatus,
			HeaderRootHash:       pm.HeaderRootHash,
			WroteIR:              pm.NeedsRuntimeIR,
			SourceHash:           pm.SourceHash.Hex(),
			SemanticOptsHash:     pm.OptsHash.Hex(),
			UpstreamExportHashes: map[string]string{"Dep": EffectiveUpstreamExportHash(&pm, "Dep", baseResolved["Dep"])},
			OleanExportHash:      "self-exp",
			PrivateExportHash:    "self-priv",
			ModuleAutomationHash: "self-auto",
			AxiomDigest:          "self-ax",
			Unstubbed:            pm.RequireUnstubbed && !hasStubbed,
			BackendCompiled:      pm.NeedsBackendCompile,
			HasStubbedTheorems:   hasStubbed,
			TrackedAssets:        pm.TrackedAssets,
			TrackedEnvVars:       pm.TrackedEnvVars,
			TrackedInputsDigest:  pm.TrackedInputsDigest,
			OleanParts:           oParts,
			IRParts:              iParts,
		}
		if pm.InspectsAxioms {
			meta.UpstreamAxiomDigests = map[string]string{"Dep": baseResolved["Dep"].AxiomDigest}
		}
		if err := SaveFastModuleMeta(ovLib, meta); err != nil {
			t.Fatal(err)
		}
		return key
	}

	strengthPairs := 0
	for sBits := 0; sBits < 8; sBits++ {
		sIR := sBits&1 != 0
		sBack := sBits&2 != 0
		sUnstub := sBits&4 != 0

		cacheRoot := t.TempDir()
		storedPM := basePM
		storedPM.NeedsRuntimeIR = sIR
		storedPM.NeedsBackendCompile = sBack
		storedPM.RequireUnstubbed = sUnstub
		storedKey := writeCASBundle(cacheRoot, storedPM, !sUnstub)

		for qBits := 0; qBits < 8; qBits++ {
			qIR := qBits&1 != 0
			qBack := qBits&2 != 0
			qUnstub := qBits&4 != 0
			strengthPairs++

			queryPM := basePM
			queryPM.NeedsRuntimeIR = qIR
			queryPM.NeedsBackendCompile = qBack
			queryPM.RequireUnstubbed = qUnstub

			wantMatch := (!qIR || sIR) && (!qBack || sBack) && (!qUnstub || sUnstub)
			wantStrictStronger := wantMatch && sBits != qBits

			gotStronger := IsCompatibleStrongerModuleCASKey(tcDig, "pkg", queryPM, baseResolved, storedKey)
			if gotStronger != wantStrictStronger {
				t.Fatalf("I2 violation: IsCompatibleStrongerModuleCASKey(stored=%03b query=%03b)=%v want=%v",
					sBits, qBits, gotStronger, wantStrictStronger)
			}

			exactKey := ComputeModuleCASKeyForModule(tcDig, "pkg", queryPM, baseResolved)
			_, matchedKey, hit := MatchCASArtifactWithExactKey(cacheRoot, tcDig, "pkg", queryPM, baseResolved, exactKey)
			if hit != wantMatch {
				t.Fatalf("I2 violation: MatchCASArtifactWithExactKey(stored=%03b query=%03b) hit=%v want=%v",
					sBits, qBits, hit, wantMatch)
			}
			if hit && matchedKey != storedKey {
				t.Fatalf("I2 violation: matchedKey=%s want=%s (stored=%03b query=%03b)", matchedKey, storedKey, sBits, qBits)
			}
		}
	}

	// Part 3: Exhaustive CAS key sensitivity across every soundness-relevant dimension.
	baseKey := ComputeModuleCASKeyForModule(tcDig, "pkg", basePM, baseResolved)
	type mutationCase struct {
		name      string
		tc        Hash256
		pkg       string
		pm        PlannedModule
		res       map[string]ResolvedModuleArtifact
		wantEqual bool
	}
	cloneRes := func(pub, priv, ax string) map[string]ResolvedModuleArtifact {
		return map[string]ResolvedModuleArtifact{
			"Dep": {Module: "Dep", IsModule: true, OleanExportHash: pub, PrivateExportHash: priv, AxiomDigest: ax},
		}
	}
	cases := []mutationCase{
		{
			name: "tcDigest",
			tc:   testHash("tc-v2"), pkg: "pkg", pm: basePM, res: baseResolved,
		},
		{
			name: "pkgName",
			tc:   tcDig, pkg: "pkg2", pm: basePM, res: baseResolved,
		},
		{
			name: "moduleName",
			tc:   tcDig, pkg: "pkg",
			pm: func() PlannedModule { p := basePM; p.Module = "App.Other"; return p }(), res: baseResolved,
		},
		{
			name: "isModule",
			tc:   tcDig, pkg: "pkg",
			pm: func() PlannedModule { p := basePM; p.Header.IsModule = false; return p }(), res: baseResolved,
		},
		{
			name: "prelude",
			tc:   tcDig, pkg: "pkg",
			pm: func() PlannedModule { p := basePM; p.Header.Prelude = true; return p }(), res: baseResolved,
		},
		{
			name: "headerRootStatus",
			tc:   tcDig, pkg: "pkg",
			pm: func() PlannedModule { p := basePM; p.HeaderRootStatus = HeaderRootUnlisted; return p }(), res: baseResolved,
		},
		{
			name: "headerRootHash",
			tc:   tcDig, pkg: "pkg",
			pm: func() PlannedModule {
				p := basePM
				p.HeaderRootStatus = HeaderRootMalformed
				p.HeaderRootHash = "malformed-1"
				return p
			}(), res: baseResolved,
		},
		{
			name: "sourceHash",
			tc:   tcDig, pkg: "pkg",
			pm: func() PlannedModule { p := basePM; p.SourceHash = testHash("src-2"); return p }(), res: baseResolved,
		},
		{
			name: "optsHash",
			tc:   tcDig, pkg: "pkg",
			pm: func() PlannedModule { p := basePM; p.OptsHash = testHash("opts-2"); return p }(), res: baseResolved,
		},
		{
			name: "directImportFlag",
			tc:   tcDig, pkg: "pkg",
			pm: func() PlannedModule {
				p := basePM
				p.Header.Imports = []ImportSpec{makeTestImportSpec("Dep", false, false, false)}
				return p
			}(), res: baseResolved,
		},
		{
			name: "upstreamPublicExportHash",
			tc:   tcDig, pkg: "pkg", pm: basePM, res: cloneRes("exp-pub-2", "exp-priv-1", "ax-1"),
		},
		{
			// Plain `module` import without PrivateExportDeps must remain insensitive to private-only edits.
			name: "upstreamPrivateExportIgnoredForPlainModule",
			tc:   tcDig, pkg: "pkg", pm: basePM, res: cloneRes("exp-pub-1", "exp-priv-2", "ax-1"),
			wantEqual: true,
		},
		{
			name: "privateExportDepsFlag",
			tc:   tcDig, pkg: "pkg",
			pm: func() PlannedModule { p := basePM; p.PrivateExportDeps = map[string]bool{"Dep": true}; return p }(),
			res: baseResolved,
		},
		{
			name: "inspectsAxiomsFlag",
			tc:   tcDig, pkg: "pkg",
			pm: func() PlannedModule { p := basePM; p.InspectsAxioms = true; return p }(), res: baseResolved,
		},
		{
			name: "trackedInputsDigest",
			tc:   tcDig, pkg: "pkg",
			pm: func() PlannedModule { p := basePM; p.TrackedInputsDigest = "inp-1"; return p }(), res: baseResolved,
		},
	}
	for _, mc := range cases {
		got := ComputeModuleCASKeyForModule(mc.tc, mc.pkg, mc.pm, mc.res)
		if (got == baseKey) != mc.wantEqual {
			t.Fatalf("I2 violation: CAS key sensitivity failed on %s: equal=%v wantEqual=%v", mc.name, got == baseKey, mc.wantEqual)
		}
	}

	// When PrivateExportDeps["Dep"] is true or IsModule is false, PrivateExportHash change MUST change CAS key.
	for _, isMod := range bools2() {
		p := basePM
		p.Header.IsModule = isMod
		if isMod {
			p.PrivateExportDeps = map[string]bool{"Dep": true}
		}
		k1 := ComputeModuleCASKeyForModule(tcDig, "pkg", p, cloneRes("exp-pub-1", "exp-priv-1", "ax-1"))
		k2 := ComputeModuleCASKeyForModule(tcDig, "pkg", p, cloneRes("exp-pub-1", "exp-priv-2", "ax-1"))
		if k1 == k2 {
			t.Fatalf("I2 violation: private export change did not invalidate CAS key (isModule=%v)", isMod)
		}
	}

	// When InspectsAxioms is true, upstream AxiomDigest change MUST change CAS key.
	axPM := basePM
	axPM.InspectsAxioms = true
	if ComputeModuleCASKeyForModule(tcDig, "pkg", axPM, cloneRes("exp-pub-1", "exp-priv-1", "ax-1")) ==
		ComputeModuleCASKeyForModule(tcDig, "pkg", axPM, cloneRes("exp-pub-1", "exp-priv-1", "ax-2")) {
		t.Fatalf("I2 violation: upstream AxiomDigest change did not invalidate InspectsAxioms CAS key")
	}

	// Import ordering invariance: permuted direct imports yield identical CAS key.
	impPM1 := basePM
	impPM1.Header.Imports = []ImportSpec{
		makeTestImportSpec("Alpha", false, true, false),
		makeTestImportSpec("Beta", true, false, true),
	}
	impPM2 := basePM
	impPM2.Header.Imports = []ImportSpec{
		makeTestImportSpec("Beta", true, false, true),
		makeTestImportSpec("Alpha", false, true, false),
	}
	if ComputeModuleCASKeyForModule(tcDig, "pkg", impPM1, baseResolved) !=
		ComputeModuleCASKeyForModule(tcDig, "pkg", impPM2, baseResolved) {
		t.Fatalf("I2 violation: CAS key is not invariant to DirectImports ordering")
	}

	// Volatile modules must NEVER match CAS.
	volRoot := t.TempDir()
	volKey := writeCASBundle(volRoot, basePM, false)
	volPM := basePM
	volPM.IsVolatile = true
	if _, ok := MatchCASArtifactWithKey(volRoot, volKey, volPM, baseResolved); ok {
		t.Fatalf("I2 violation: volatile module matched CAS bundle")
	}

	// Corrupt/tampered .fastmeta files (wrong schema version, mismatched warning_count, unexpected header_root_hash) must be rejected.
	badMetas := []string{
		`{"v":5,"module":"App.Main"}`,
		`{"v":6,"module":"App.Main","header_root_status":0,"header_root_hash":"unexpected"}`,
		`{"v":6,"module":"App.Main","header_root_status":99}`,
		`{"v":6,"module":"App.Main","warning_count":1,"diagnostics":[]}`,
	}
	for i, raw := range badMetas {
		badOv := OverlayLibDir(filepath.Join(t.TempDir(), fmt.Sprintf("bad-meta-%d", i)))
		mp := ModuleMetaPath(badOv, "App.Main")
		if err := os.MkdirAll(filepath.Dir(mp), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(mp, []byte(raw), 0o600); err != nil {
			t.Fatal(err)
		}
		if _, err := loadFastModuleMeta(badOv, "App.Main"); err == nil {
			t.Fatalf("I2 violation: loadFastModuleMeta accepted tampered metadata #%d: %s", i, raw)
		}
	}

	t.Logf("I2 verified %d visibility graphs, %d strength-flag pairs, and %d CAS sensitivity cases",
		chainGraphs, strengthPairs, len(cases))
}

// TestFormalRippleSoundness exhaustively verifies I3 (reverse-dependency ripple
// soundness and minimalism) over all combinations of public export, private
// export, axiom digest, cold-target, and stale-downstream baseline transitions.
func TestFormalRippleSoundness(t *testing.T) {
	// Graph: A <- PubB (module, plain import A)
	//        A <- PrivB (module, import all A) <- PrivC (module, import all PrivB)
	//        A <- NonModB (non-module, import A)
	//        PubB <- AxC (module, plain import PubB, InspectsAxioms=true)
	revDeps := &WorkspaceReverseDeps{
		RevImporters: map[string][]WorkspaceModuleNode{
			"A": {
				{Module: "NonModB", AbsFile: "/p/NonModB.lean"},
				{Module: "PrivB", AbsFile: "/p/PrivB.lean"},
				{Module: "PubB", AbsFile: "/p/PubB.lean"},
			},
			"PrivB": {{Module: "PrivC", AbsFile: "/p/PrivC.lean"}},
			"PubB":  {{Module: "AxC", AbsFile: "/p/AxC.lean"}},
		},
		InspectsAxioms: map[string]bool{"AxC": true},
		Headers: map[string]ParsedHeader{
			"A":       {IsModule: true},
			"PubB":    {IsModule: true, Imports: []ImportSpec{makeTestImportSpec("A", false, true, false)}},
			"PrivB":   {IsModule: true, Imports: []ImportSpec{makeTestImportSpec("A", true, true, false)}},
			"PrivC":   {IsModule: true, Imports: []ImportSpec{makeTestImportSpec("PrivB", true, true, false)}},
			"NonModB": {IsModule: false, Imports: []ImportSpec{makeTestImportSpec("A", false, true, false)}},
			"AxC":     {IsModule: true, Imports: []ImportSpec{makeTestImportSpec("PubB", false, true, false)}},
		},
	}

	plan := &CheckPlan{
		Levels: [][]PlannedModule{{{Module: "A", IsTarget: true}}},
	}

	casesChecked := 0
	for pubChg := 0; pubChg < 2; pubChg++ {
		for privChg := 0; privChg < 2; privChg++ {
			for axChg := 0; axChg < 2; axChg++ {
				for coldSelf := 0; coldSelf < 2; coldSelf++ {
					for staleDown := 0; staleDown < 3; staleDown++ {
						// staleDown: 0 = downstream baselines fresh matching current,
						//            1 = downstream baselines stale (recorded old hash),
						//            2 = downstream unbaselined.
						casesChecked++
						curPub := "pub-1"
						if pubChg == 1 {
							curPub = "pub-2"
						}
						curPriv := "priv-1"
						if privChg == 1 {
							curPriv = "priv-2"
						}
						curAx := "ax-1"
						if axChg == 1 {
							curAx = "ax-2"
						}

						preBaseline := map[string]ModuleBaseline{}
						if coldSelf == 0 {
							preBaseline["A"] = ModuleBaseline{
								OleanExportHash:   "pub-1",
								PrivateExportHash: "priv-1",
								AxiomDigest:       "ax-1",
							}
						}
						if staleDown == 0 {
							preBaseline["PubB"] = ModuleBaseline{UpstreamExportHashes: map[string]string{"A": curPub}}
							preBaseline["PrivB"] = ModuleBaseline{PrivateExportDeps: map[string]bool{"A": true}, UpstreamExportHashes: map[string]string{"A": curPriv}}
							preBaseline["PrivC"] = ModuleBaseline{PrivateExportDeps: map[string]bool{"A": true}, UpstreamExportHashes: map[string]string{"A": curPriv}}
							preBaseline["NonModB"] = ModuleBaseline{PrivateExportDeps: map[string]bool{"A": true}, UpstreamExportHashes: map[string]string{"A": curPriv}}
							preBaseline["AxC"] = ModuleBaseline{UpstreamAxiomDigests: map[string]string{"A": curAx}}
						} else if staleDown == 1 {
							preBaseline["PubB"] = ModuleBaseline{UpstreamExportHashes: map[string]string{"A": "pub-old"}}
							preBaseline["PrivB"] = ModuleBaseline{PrivateExportDeps: map[string]bool{"A": true}, UpstreamExportHashes: map[string]string{"A": "priv-old"}}
							preBaseline["PrivC"] = ModuleBaseline{PrivateExportDeps: map[string]bool{"A": true}, UpstreamExportHashes: map[string]string{"A": "priv-old"}}
							preBaseline["NonModB"] = ModuleBaseline{PrivateExportDeps: map[string]bool{"A": true}, UpstreamExportHashes: map[string]string{"A": "priv-old"}}
							preBaseline["AxC"] = ModuleBaseline{UpstreamAxiomDigests: map[string]string{"A": "ax-old"}}
						}

						waveResolved := map[string]ResolvedModuleArtifact{
							"A": {
								Module:            "A",
								IsModule:          true,
								OleanExportHash:   curPub,
								PrivateExportHash: curPriv,
								AxiomDigest:       curAx,
							},
						}

						revBuilderCalls := 0
						var rdPtr *WorkspaceReverseDeps
						_, gotMods, err := NextRippleTargets(plan, preBaseline, waveResolved, &rdPtr, map[string]bool{"A": true}, func(*ProjectLayout) (*WorkspaceReverseDeps, error) {
							revBuilderCalls++
							return revDeps, nil
						})
						if err != nil {
							t.Fatalf("I3 violation: NextRippleTargets failed: %v", err)
						}

						// Compute exact expected promoted set.
						var want []string
						wantPub := (staleDown == 1) || (staleDown == 2 && (coldSelf == 1 || pubChg == 1))
						wantPriv := (staleDown == 1) || (staleDown == 2 && (coldSelf == 1 || privChg == 1))
						wantAx := (staleDown == 1) || (staleDown == 2 && (coldSelf == 1 || axChg == 1))
						if wantPub {
							want = append(want, "PubB")
						}
						if wantPriv {
							want = append(want, "NonModB", "PrivB", "PrivC")
						}
						if wantAx {
							want = append(want, "AxC")
						}
						slices.Sort(want)

						if !slices.Equal(gotMods, want) {
							t.Fatalf("I3 violation: ripple mismatch (pubChg=%d privChg=%d axChg=%d coldSelf=%d staleDown=%d): got=%v want=%v",
								pubChg, privChg, axChg, coldSelf, staleDown, gotMods, want)
						}

						// Lazy reverse-dep graph check: if nothing changed and no downstream baseline is stale,
						// NextRippleTargets must not even scan the workspace reverse-dep graph.
						if coldSelf == 0 && pubChg == 0 && privChg == 0 && axChg == 0 && staleDown != 1 {
							if revBuilderCalls != 0 {
								t.Fatalf("I3 violation: revDeps scanned unnecessarily when no hash changed (calls=%d)", revBuilderCalls)
							}
						}
					}
				}
			}
		}
	}

	// Verify alreadyPromoted guarantees termination (no duplicate wave promotions).
	rd := revDeps
	_, got, err := NextRippleTargets(
		plan,
		map[string]ModuleBaseline{"A": {OleanExportHash: "pub-1", PrivateExportHash: "priv-1", AxiomDigest: "ax-1"}},
		map[string]ResolvedModuleArtifact{"A": {Module: "A", IsModule: true, OleanExportHash: "pub-2", PrivateExportHash: "priv-2", AxiomDigest: "ax-2"}},
		&rd,
		map[string]bool{"A": true, "PubB": true, "PrivB": true, "PrivC": true, "NonModB": true, "AxC": true},
		nil,
	)
	if err != nil || len(got) != 0 {
		t.Fatalf("I3 violation: alreadyPromoted modules re-emitted: got=%v err=%v", got, err)
	}

	t.Logf("I3 verified %d exhaustive ripple state combinations", casesChecked)
}

// TestFormalAmbientTaintPropagation exhaustively verifies I4:
//   - leanlex.AnalyzeSource comment/string masking vs interpolated expressions
//   - propagateAmbientTaint over all dependency trait x consumer execution-site pairs
//   - LoadProjectConfig strict `.proof-memory.json` lattice and priority order
func TestFormalAmbientTaintPropagation(t *testing.T) {
	// Part 1: Comment/string masking soundness vs interpolated expression detection.
	cleanWrapped := []string{
		"-- IO.FS.readFile \"x\" #eval native_decide unsafe @[init] initialize x <- IO.Process.run",
		"/- IO.FS.readFile #eval @[extern \"foo\"] initialize x <- IO.getEnv k -/\ntheorem ok : True := trivial",
		"def msg : String := \"IO.FS.readFile #eval native_decide unsafe @[init]\"",
		"def rawMsg : String := r#\"IO.FS.readFile #eval native_decide\"#",
	}
	for i, src := range cleanWrapped {
		an := leanlex.AnalyzeSource([]byte(src))
		if an.HasAmbientSource() || an.ExecutesAmbientIO() || an.NeedsDirectNoCache() || an.HasEvalOrRunCmd {
			t.Fatalf("I4 violation: comment/string literal #%d falsely tainted clean source: %+v", i, an)
		}
	}

	// Interpolated string containing ambient call MUST taint.
	interp := leanlex.AnalyzeSource([]byte("def f : IO String := pure s!\"{← IO.FS.readFile \\\"a\\\"}\"\n#eval f"))
	if !interp.HasRelativeIO || !interp.ExecutesAmbientIO() || !interp.NeedsDirectNoCache() {
		t.Fatalf("I4 violation: interpolated string ambient IO missed: %+v", interp)
	}

	// Part 2: Exhaustive Dep -> Consumer taint propagation lattice.
	type depKind struct {
		name              string
		src               string
		expectAmbientDep  bool // ambientMacroDep (taints any importer with NoCache + Exclusive)
		expectExecDep     bool // execMacroDep (taints any importer with NoCache)
		expectAmbientSrc  bool // HasAmbientSource (taints importer that executes eval/meta/native_decide)
		expectTrackedSrc  bool // has literal getEnv/include (taints IO-meta importer with NoCache)
		expectShadowsInit bool // promotes pure initialize in consumer to opaque/NoCache/Exclusive
	}
	deps := []depKind{
		{
			name: "clean",
			src:  "theorem base : True := trivial",
		},
		{
			name: "pure_init",
			src:  "initialize ref : IO.Ref Nat ← IO.mkRef 0",
		},
		{
			name:              "shadows_io",
			src:               "namespace IO\ndef mkRef (x : Nat) := x\nend IO",
			expectShadowsInit: true,
		},
		{
			name:             "opaque_init",
			src:              "initialize x ← IO.FS.readFile \"f\"",
			expectAmbientDep: true,
			expectAmbientSrc: true,
		},
		{
			name:             "attr_init",
			src:              "@[init] def setup : IO Unit := pure ()",
			expectAmbientDep: true,
		},
		{
			name:             "runtime_ambient_def",
			src:              "def readIt : IO String := IO.FS.readFile \"f\"",
			expectAmbientSrc: true,
		},
		{
			name:             "unsafe_def",
			src:              "unsafe def rawPtr : Nat := 1",
			expectAmbientSrc: true,
		},
		{
			name:             "extern_def",
			src:              "@[extern \"c_fn\"] opaque extFn : Nat → Nat",
			expectAmbientSrc: true,
		},
		{
			name:             "dynamic_getenv_def",
			src:              "def getDyn (k : String) : IO (Option String) := IO.getEnv k",
			expectAmbientSrc: true,
		},
		{
			name:             "nonliteral_include",
			src:              "def inc (p : String) := include_str p",
			expectAmbientSrc: true,
		},
		{
			name:             "ambient_elab",
			src:              "elab \"mycmd\" : command => do let _ ← IO.FS.readFile \"a\"; pure ()",
			expectAmbientDep: true,
			expectAmbientSrc: true,
		},
		{
			name:             "tracked_getenv_def",
			src:              "def readEnv : IO (Option String) := IO.getEnv \"MY_FLAG\"",
			expectTrackedSrc: true,
		},
		{
			name:             "tracked_getenv_elab",
			src:              "elab \"myenv\" : command => do let _ ← IO.getEnv \"MY_FLAG\"; pure ()",
			expectExecDep:    true,
			expectTrackedSrc: true,
		},
		{
			name: "pure_macro",
			src:  "macro \"my_trivial\" : tactic => `(tactic| trivial)",
		},
	}

	type consumerKind struct {
		name           string
		src            string
		canRunDep      bool
		isIOMeta       bool
		isPureInit     bool
		inspectsAxioms bool
	}
	consumers := []consumerKind{
		{name: "plain_theorem", src: "theorem t : True := trivial"},
		{name: "eval_cmd", src: "#eval 1 + 1", canRunDep: true},
		{name: "native_decide", src: "theorem nd : 1 = 1 := by native_decide", canRunDep: true},
		{name: "io_elab", src: "elab \"c\" : command => pure ()", canRunDep: true, isIOMeta: true},
		{name: "pure_init", src: "initialize r : IO.Ref Nat ← IO.mkRef 0", isPureInit: true},
		{name: "print_axioms", src: "#print axioms base", inspectsAxioms: true},
	}

	pairsChecked := 0
	for _, d := range deps {
		for _, c := range consumers {
			for _, reqUnstub := range bools2() {
				pairsChecked++
				dAn := leanlex.AnalyzeSource([]byte(d.src))
				cAn := leanlex.AnalyzeSource([]byte(c.src))
				nodes := map[string]*PlannedModule{
					"Dep": {
						Module:                 "Dep",
						Source:                 []byte(d.src),
						HasAnalysis:            true,
						Analysis:               dAn,
						NeedsFailClosedNoCache: dAn.NeedsDirectNoCache(),
						NeedsExclusiveWorker:   dAn.ExecutesAmbientIO(),
					},
					"Cons": {
						Module:                 "Cons",
						Source:                 []byte(c.src),
						LocalDeps:              []string{"Dep"},
						TransitiveDeps:         []string{"Dep"},
						HasAnalysis:            true,
						Analysis:               cAn,
						InspectsAxioms:         cAn.InspectsAxioms,
						NeedsFailClosedNoCache: cAn.NeedsDirectNoCache(),
						NeedsExclusiveWorker:   cAn.ExecutesAmbientIO(),
					},
				}
				propagateAmbientTaint(nodes, reqUnstub)

				wantExclusive := cAn.ExecutesAmbientIO() ||
					d.expectAmbientDep ||
					(c.canRunDep && d.expectAmbientSrc) ||
					(c.isPureInit && d.expectShadowsInit)
				wantNoCache := wantExclusive ||
					cAn.NeedsDirectNoCache() ||
					d.expectExecDep ||
					(c.isIOMeta && d.expectTrackedSrc)
				wantDepUnstub := reqUnstub || c.inspectsAxioms

				if nodes["Cons"].NeedsExclusiveWorker != wantExclusive {
					t.Fatalf("I4 violation: NeedsExclusiveWorker mismatch (dep=%s cons=%s): got=%v want=%v",
						d.name, c.name, nodes["Cons"].NeedsExclusiveWorker, wantExclusive)
				}
				if nodes["Cons"].NeedsFailClosedNoCache != wantNoCache {
					t.Fatalf("I4 violation: NeedsFailClosedNoCache mismatch (dep=%s cons=%s): got=%v want=%v",
						d.name, c.name, nodes["Cons"].NeedsFailClosedNoCache, wantNoCache)
				}
				if nodes["Dep"].RequireUnstubbed != wantDepUnstub {
					t.Fatalf("I4 violation: Dep.RequireUnstubbed mismatch (dep=%s cons=%s reqUnstub=%v): got=%v want=%v",
						d.name, c.name, reqUnstub, nodes["Dep"].RequireUnstubbed, wantDepUnstub)
				}
				if !nodes["Dep"].NeedsBackendCompile || !nodes["Cons"].NeedsBackendCompile {
					t.Fatalf("I4 violation: NeedsBackendCompile must always remain true")
				}
			}
		}
	}

	// Part 3: Exhaustive `.proof-memory.json` lattice in LoadProjectConfig.
	badConfigs := []struct {
		name string
		body string
	}{
		{"empty", ""},
		{"below_min_63", `{"max_private_mb":63}`},
		{"zero", `{"max_private_mb":0}`},
		{"negative", `{"max_private_mb":-10}`},
		{"unknown_field", `{"max_private_mb":128,"extra":1}`},
		{"trailing_json", `{"max_private_mb":128}{}`},
		{"float_value", `{"max_private_mb":128.5}`},
		{"string_value", `{"max_private_mb":"128"}`},
	}
	for _, bc := range badConfigs {
		dir := t.TempDir()
		if err := os.WriteFile(filepath.Join(dir, ProjectConfigFileName), []byte(bc.body), 0o600); err != nil {
			t.Fatal(err)
		}
		if _, _, err := LoadProjectConfig(dir); err == nil {
			t.Fatalf("I4 violation: LoadProjectConfig accepted invalid %s (%s)", bc.name, bc.body)
		}
	}
	// Directory named `.proof-memory.json` must fail.
	dirCfg := t.TempDir()
	if err := os.Mkdir(filepath.Join(dirCfg, ProjectConfigFileName), 0o700); err != nil {
		t.Fatal(err)
	}
	if _, _, err := LoadProjectConfig(dirCfg); err == nil {
		t.Fatalf("I4 violation: LoadProjectConfig accepted directory as config file")
	}
	// Priority order: first directory containing config wins; boundary 64 is accepted.
	d1, d2 := t.TempDir(), t.TempDir()
	if err := os.WriteFile(filepath.Join(d1, ProjectConfigFileName), []byte(`{"max_private_mb":64}`), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(d2, ProjectConfigFileName), []byte(`{"max_private_mb":512}`), 0o600); err != nil {
		t.Fatal(err)
	}
	gotCfg, gotPath, err := LoadProjectConfig(d1, d2)
	if err != nil || gotCfg.MaxInstanceMB != 64 || gotPath != filepath.Join(d1, ProjectConfigFileName) {
		t.Fatalf("I4 violation: LoadProjectConfig priority failed: cfg=%+v path=%q err=%v", gotCfg, gotPath, err)
	}

	t.Logf("I4 verified %d taint propagation pairs and %d project-config cases", pairsChecked, len(badConfigs)+2)
}

// buildSyntheticOlean constructs a valid Lean 4 v2 or empty-trailer v4 `.olean`
// binary image encoding the given import names (supporting both string and numeric segments).
func buildSyntheticOlean(version byte, baseAddr uint64, imports []string) []byte {
	var buf []byte
	var dataStart int
	if version == oleanVersion2 {
		buf = make([]byte, oleanV2HeaderSize)
		dataStart = oleanV2HeaderSize
	} else {
		buf = make([]byte, oleanV4ObjectsOffset)
		dataStart = oleanV4ObjectsOffset
	}
	copy(buf[0:5], []byte(oleanMagicPrefix))
	buf[5] = version
	binary.LittleEndian.PutUint64(buf[80:88], baseAddr)

	appendU64 := func(v uint64) {
		var tmp [8]byte
		binary.LittleEndian.PutUint64(tmp[:], v)
		buf = append(buf, tmp[:]...)
	}
	align8 := func() {
		for len(buf)%8 != 0 {
			buf = append(buf, 0)
		}
	}
	curPtr := func() uint64 { return baseAddr + uint64(len(buf)) }

	writeString := func(s string) uint64 {
		align8()
		p := curPtr()
		hdr := uint64(oleanTagString) << 56
		appendU64(hdr)
		appendU64(uint64(len(s) + 1)) // size including NUL
		appendU64(uint64(len(s) + 1)) // capacity
		appendU64(uint64(len(s)))     // utf8 length
		buf = append(buf, []byte(s)...)
		buf = append(buf, 0)
		align8()
		return p
	}
	writeName := func(mod string) uint64 {
		segs := leanlex.SplitModuleSegments(mod)
		pre := uint64(1) // Name.anonymous = scalar 0 -> (0<<1)|1
		for _, seg := range segs {
			strPtr := writeString(seg)
			align8()
			p := curPtr()
			hdr := (uint64(1) << 56) | (uint64(2) << 48) // tag=1 (Name.str), numObjs=2
			appendU64(hdr)
			appendU64(pre)
			appendU64(strPtr)
			pre = p
		}
		return pre
	}

	impPtrs := make([]uint64, len(imports))
	for i, imp := range imports {
		namePtr := writeName(imp)
		align8()
		p := curPtr()
		hdr := (uint64(0) << 56) | (uint64(1) << 48) // Import struct: tag=0, numObjs=1
		appendU64(hdr)
		appendU64(namePtr)
		impPtrs[i] = p
	}

	// Array Import: header (tag=246), size, capacity, elements...
	align8()
	arrPtr := curPtr()
	appendU64(uint64(oleanTagArray) << 56)
	appendU64(uint64(len(impPtrs)))
	appendU64(uint64(len(impPtrs)))
	for _, ip := range impPtrs {
		appendU64(ip)
	}

	// Root ModuleData: tag=0, numObjs=1, field0=arrPtr
	align8()
	rootPtr := curPtr()
	appendU64(uint64(1) << 48)
	appendU64(arrPtr)

	if version == oleanVersion2 {
		binary.LittleEndian.PutUint64(buf[88:96], rootPtr)
	} else {
		dataSize := uint64(len(buf) - oleanV4DataOffset)
		binary.LittleEndian.PutUint64(buf[88:96], dataSize)
		binary.LittleEndian.PutUint64(buf[96:104], rootPtr)
		// Empty v4 trailer: num_closures=0, num_libs=0.
		buf = append(buf, 0, 0, 0, 0, 0, 0, 0, 0)
	}
	_ = dataStart
	return buf
}

// TestFormalOleanParserSafety exhaustively verifies I5:
// valid v2/v4 `.olean` images decode exact deduplicated imports, non-`olean`
// stubs return (nil, false, nil), and every adversarial/corrupt `olean` binary
// fails closed with an error (never panics or misclassifies).
func TestFormalOleanParserSafety(t *testing.T) {
	dir := t.TempDir()
	writeTmp := func(name string, data []byte) string {
		p := filepath.Join(dir, name)
		if err := os.WriteFile(p, data, 0o600); err != nil {
			t.Fatal(err)
		}
		return p
	}

	// 1. Valid v2 and v4 images (empty imports, nested names, duplicate imports).
	importSets := [][]string{
		nil,
		{"Init"},
		{"Init", "Mathlib.Data.Nat.Basic", "Init", "Lean.Meta.Tactic"},
	}
	for _, ver := range []byte{oleanVersion2, oleanVersion4} {
		for idx, imps := range importSets {
			img := buildSyntheticOlean(ver, 0x100000, imps)
			p := writeTmp(fmt.Sprintf("valid-v%d-%d.olean", ver, idx), img)
			got, isOlean, err := readOleanImports(p)
			if err != nil || !isOlean {
				t.Fatalf("I5 violation: valid v%d image #%d failed: isOlean=%v err=%v", ver, idx, isOlean, err)
			}
			var want []string
			for _, m := range imps {
				if !slices.Contains(want, m) {
					want = append(want, m)
				}
			}
			if !slices.Equal(got, want) {
				t.Fatalf("I5 violation: valid v%d image #%d decoded %v want %v", ver, idx, got, want)
			}
		}
	}

	// 2. Non-olean stubs must return (nil, false, nil).
	for i, stub := range [][]byte{{}, []byte("abc"), []byte("not-an-olean-file")} {
		p := writeTmp(fmt.Sprintf("stub-%d.olean", i), stub)
		got, isOlean, err := readOleanImports(p)
		if err != nil || isOlean || len(got) != 0 {
			t.Fatalf("I5 violation: non-olean stub #%d returned (%v, %v, %v)", i, got, isOlean, err)
		}
	}

	// 3. Exhaustive corrupt/adversarial `olean`-magic lattice must ALWAYS fail closed (isOlean=false, err!=nil).
	baseV2 := buildSyntheticOlean(oleanVersion2, 0x100000, []string{"Init"})
	baseV4 := buildSyntheticOlean(oleanVersion4, 0x100000, []string{"Init"})

	clone := func(b []byte) []byte { return append([]byte(nil), b...) }
	adversarial := []struct {
		name string
		data []byte
	}{
		{"magic_only_5b", []byte("olean")},
		{"truncated_v2_header", baseV2[:oleanV2HeaderSize-1]},
		{"truncated_v4_header", baseV4[:oleanV4MinFileSize-1]},
		{"bad_ver_0", func() []byte { b := clone(baseV2); b[5] = 0; return b }()},
		{"bad_ver_1", func() []byte { b := clone(baseV2); b[5] = 1; return b }()},
		{"bad_ver_3", func() []byte { b := clone(baseV2); b[5] = 3; return b }()},
		{"bad_ver_5", func() []byte { b := clone(baseV2); b[5] = 5; return b }()},
		{"bad_ver_255", func() []byte { b := clone(baseV2); b[5] = 255; return b }()},
		{"v4_datasize_mismatch", func() []byte {
			b := clone(baseV4)
			binary.LittleEndian.PutUint64(b[88:96], 8)
			return b
		}()},
		{"v4_nonzero_closures", func() []byte {
			b := clone(baseV4)
			binary.LittleEndian.PutUint32(b[len(b)-8:len(b)-4], 1)
			return b
		}()},
		{"v4_nonzero_libs", func() []byte {
			b := clone(baseV4)
			binary.LittleEndian.PutUint32(b[len(b)-4:], 1)
			return b
		}()},
		{"scalar_root_ptr", func() []byte {
			b := clone(baseV2)
			binary.LittleEndian.PutUint64(b[88:96], 1)
			return b
		}()},
		{"root_below_base", func() []byte {
			b := clone(baseV2)
			binary.LittleEndian.PutUint64(b[88:96], 0x1000)
			return b
		}()},
		{"root_past_eof", func() []byte {
			b := clone(baseV2)
			binary.LittleEndian.PutUint64(b[88:96], 0x100000+uint64(len(b))+64)
			return b
		}()},
		{"root_ptr_overflow", func() []byte {
			b := clone(baseV2)
			binary.LittleEndian.PutUint64(b[88:96], ^uint64(0)-1)
			return b
		}()},
		{"bad_root_tag", func() []byte {
			b := clone(baseV2)
			rootOff := binary.LittleEndian.Uint64(b[88:96]) - 0x100000
			binary.LittleEndian.PutUint64(b[rootOff:rootOff+8], (uint64(9)<<56)|(uint64(1)<<48))
			return b
		}()},
		{"bad_array_tag", func() []byte {
			b := clone(baseV2)
			rootOff := binary.LittleEndian.Uint64(b[88:96]) - 0x100000
			arrOff := binary.LittleEndian.Uint64(b[rootOff+8:rootOff+16]) - 0x100000
			binary.LittleEndian.PutUint64(b[arrOff:arrOff+8], uint64(7)<<56)
			return b
		}()},
		{"oversized_import_array", func() []byte {
			b := clone(baseV2)
			rootOff := binary.LittleEndian.Uint64(b[88:96]) - 0x100000
			arrOff := binary.LittleEndian.Uint64(b[rootOff+8:rootOff+16]) - 0x100000
			binary.LittleEndian.PutUint64(b[arrOff+8:arrOff+16], oleanMaxImports+1)
			return b
		}()},
		{"cyclic_name_ptr", func() []byte {
			b := clone(baseV2)
			rootOff := binary.LittleEndian.Uint64(b[88:96]) - 0x100000
			arrOff := binary.LittleEndian.Uint64(b[rootOff+8:rootOff+16]) - 0x100000
			impOff := binary.LittleEndian.Uint64(b[arrOff+24:arrOff+32]) - 0x100000
			namePtr := binary.LittleEndian.Uint64(b[impOff+8 : impOff+16])
			nameOff := namePtr - 0x100000
			// Make Name.str.pre point back to itself (cycle).
			binary.LittleEndian.PutUint64(b[nameOff+8:nameOff+16], namePtr)
			return b
		}()},
		{"zero_size_string", func() []byte {
			b := clone(baseV2)
			rootOff := binary.LittleEndian.Uint64(b[88:96]) - 0x100000
			arrOff := binary.LittleEndian.Uint64(b[rootOff+8:rootOff+16]) - 0x100000
			impOff := binary.LittleEndian.Uint64(b[arrOff+24:arrOff+32]) - 0x100000
			nameOff := binary.LittleEndian.Uint64(b[impOff+8:impOff+16]) - 0x100000
			strOff := binary.LittleEndian.Uint64(b[nameOff+16:nameOff+24]) - 0x100000
			binary.LittleEndian.PutUint64(b[strOff+8:strOff+16], 0)
			return b
		}()},
		{"oversized_string", func() []byte {
			b := clone(baseV2)
			rootOff := binary.LittleEndian.Uint64(b[88:96]) - 0x100000
			arrOff := binary.LittleEndian.Uint64(b[rootOff+8:rootOff+16]) - 0x100000
			impOff := binary.LittleEndian.Uint64(b[arrOff+24:arrOff+32]) - 0x100000
			nameOff := binary.LittleEndian.Uint64(b[impOff+8:impOff+16]) - 0x100000
			strOff := binary.LittleEndian.Uint64(b[nameOff+16:nameOff+24]) - 0x100000
			binary.LittleEndian.PutUint64(b[strOff+8:strOff+16], oleanMaxStringBytes+1)
			return b
		}()},
	}

	for _, tc := range adversarial {
		p := writeTmp("bad-"+tc.name+".olean", tc.data)
		got, isOlean, err := readOleanImports(p)
		if err == nil || isOlean || len(got) != 0 {
			t.Fatalf("I5 violation: adversarial olean %q did not fail closed: got=(%v, %v, %v)", tc.name, got, isOlean, err)
		}
	}

	// 4. Module segment path-safety lattice.
	badSegLists := [][]string{
		nil,
		{""},
		{"."},
		{".."},
		{"A", "..", "B"},
		{"A/B"},
		{"A\\B"},
		{"A\x00B"},
	}
	for _, segs := range badSegLists {
		if hasSafeModuleSegments(segs) {
			t.Fatalf("I5 violation: hasSafeModuleSegments accepted unsafe segments %q", segs)
		}
	}
	if !hasSafeModuleSegments([]string{"Mathlib", "Data", "Nat"}) {
		t.Fatalf("I5 violation: hasSafeModuleSegments rejected valid segments")
	}

	t.Logf("I5 verified %d valid images, %d adversarial olean payloads, and %d segment cases",
		2*len(importSets), len(adversarial), len(badSegLists)+1)
}
