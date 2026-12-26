package workspace

import (
	"context"
	"crypto/sha256"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func seedStrongerCASBundle(
	t *testing.T,
	cacheRoot string,
	tcDigest Hash256,
	pkgName string,
	pm PlannedModule,
	resolved map[string]ResolvedModuleArtifact,
	expHash string,
	unstubbed bool,
	wroteIR bool,
	withIRFiles bool,
) string {
	t.Helper()
	casKey := ComputeModuleCASKeyForModule(tcDigest, pkgName, pm, resolved)
	ovLib := ModuleCASOverlayLib(cacheRoot, casKey)
	base := ModuleArtifactBase(string(ovLib), pm.Module)
	if err := os.MkdirAll(filepath.Dir(base), 0o755); err != nil {
		t.Fatal(err)
	}
	oParts := []string{base}
	if pm.Header.IsModule {
		oParts = append(oParts, base+".server", base+".private")
	}
	for _, p := range oParts {
		if err := os.WriteFile(p, []byte("olean-"+expHash), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	var iParts []string
	if pm.Header.IsModule && withIRFiles {
		sigP := strings.TrimSuffix(base, ".olean") + ".ir.sig"
		irP := strings.TrimSuffix(base, ".olean") + ".ir"
		iParts = []string{sigP, irP}
		for _, p := range iParts {
			if err := os.WriteFile(p, []byte("ir-"+expHash), 0o644); err != nil {
				t.Fatal(err)
			}
		}
	}
	upExp := make(map[string]string, len(pm.TransitiveDeps))
	for _, td := range pm.TransitiveDeps {
		upExp[td] = EffectiveUpstreamExportHash(&pm, td, resolved[td])
	}
	meta := FastModuleMeta{
		SchemaVersion:        FastMetaSchemaVersion,
		Module:               pm.Module,
		IsModule:             pm.Header.IsModule,
		HeaderPrelude:        pm.Header.Prelude,
		DirectImports:        pm.Header.Imports,
		HeaderRootStatus:     pm.HeaderRootStatus,
		HeaderRootHash:       pm.HeaderRootHash,
		WroteIR:              wroteIR,
		SourceHash:           pm.SourceHash.Hex(),
		SemanticOptsHash:     pm.OptsHash.Hex(),
		UpstreamExportHashes: upExp,
		OleanExportHash:      expHash,
		PrivateExportHash:    expHash,
		ModuleAutomationHash: "auto-" + expHash,
		AxiomDigest:          "ax-" + expHash,
		Unstubbed:            unstubbed,
		BackendCompiled:      pm.NeedsBackendCompile,
		HasStubbedTheorems:   !unstubbed,
		OleanParts:           oParts,
		IRParts:              iParts,
	}
	if err := SaveFastModuleMeta(ovLib, meta); err != nil {
		t.Fatal(err)
	}
	return casKey
}

func TestMatchCASArtifactStrongerProbingDirections(t *testing.T) {
	tcDigest := Hash256(sha256.Sum256([]byte("tc-stronger-probe")))
	basePM := PlannedModule{
		Module:              "Demo.Base",
		Header:              ParsedHeader{IsModule: true},
		HeaderRootStatus:    HeaderRootListed,
		SourceHash:          Hash256(sha256.Sum256([]byte("module\npublic def x := 1\n"))),
		OptsHash:            Hash256(sha256.Sum256([]byte("opts"))),
		NeedsBackendCompile: true,
	}

	makePM := func(ir, backend, unstub bool) PlannedModule {
		pm := basePM
		pm.NeedsRuntimeIR = ir
		pm.NeedsBackendCompile = backend
		pm.RequireUnstubbed = unstub
		return pm
	}

	keys := map[string]string{
		"000": ComputeModuleCASKeyForModule(tcDigest, "demo", makePM(false, false, false), nil),
		"010": ComputeModuleCASKeyForModule(tcDigest, "demo", makePM(false, true, false), nil),
		"011": ComputeModuleCASKeyForModule(tcDigest, "demo", makePM(false, true, true), nil),
		"110": ComputeModuleCASKeyForModule(tcDigest, "demo", makePM(true, true, false), nil),
		"111": ComputeModuleCASKeyForModule(tcDigest, "demo", makePM(true, true, true), nil),
	}
	seenKeys := make(map[string]string, len(keys))
	for label, k := range keys {
		if prev, dup := seenKeys[k]; dup {
			t.Fatalf("expected distinct physical module cache keys, %s collided with %s (%s)", label, prev, k)
		}
		seenKeys[k] = label
	}

	type flagTriple struct {
		ir, backend, unstub bool
	}
	allFlags := []flagTriple{
		{false, false, false},
		{false, true, false},
		{false, true, true},
		{true, true, false},
		{true, true, true},
	}

	for _, stored := range allFlags {
		for _, query := range allFlags {
			cacheRoot := t.TempDir()
			storedPM := makePM(stored.ir, stored.backend, stored.unstub)
			queryPM := makePM(query.ir, query.backend, query.unstub)

			storedKey := seedStrongerCASBundle(t, cacheRoot, tcDigest, "demo", storedPM, nil, "exp-stored", true, true, true)
			wantMatch := (!query.ir || stored.ir) && (!query.backend || stored.backend) && (!query.unstub || stored.unstub)

			art, matchedKey, ok := MatchCASArtifact(cacheRoot, tcDigest, "demo", queryPM, nil, "")
			if ok != wantMatch {
				t.Fatalf("stored=%+v query=%+v: MatchCASArtifact ok=%v, want %v", stored, query, ok, wantMatch)
			}
			if wantMatch {
				if matchedKey != storedKey {
					t.Fatalf("stored=%+v query=%+v: matchedKey=%q, want %q", stored, query, matchedKey, storedKey)
				}
				if art.OleanExportHash != "exp-stored" {
					t.Fatalf("stored=%+v query=%+v: got export hash %q", stored, query, art.OleanExportHash)
				}
			}

			queryExact := ComputeModuleCASKeyForModule(tcDigest, "demo", queryPM, nil)
			art2, matchedKey2, ok2 := MatchCASArtifact(cacheRoot, tcDigest, "demo", queryPM, nil, queryExact)
			if ok2 != wantMatch || (wantMatch && (matchedKey2 != matchedKey || art2.OleanExportHash != art.OleanExportHash)) {
				t.Fatalf("stored=%+v query=%+v: MatchCASArtifact(exactKey) mismatch ok2=%v key2=%q", stored, query, ok2, matchedKey2)
			}

			strictlyStronger := wantMatch && stored != query
			if got := IsCompatibleStrongerModuleCASKey(tcDigest, "demo", queryPM, nil, storedKey); got != strictlyStronger {
				t.Fatalf("stored=%+v query=%+v: IsCompatibleStrongerModuleCASKey=%v, want %v", stored, query, got, strictlyStronger)
			}
		}
	}

	t.Run("exact_key_takes_precedence_over_stronger_key", func(t *testing.T) {
		cacheRoot := t.TempDir()
		weakPM := makePM(false, true, false)
		strongPM := makePM(true, true, true)
		weakKey := seedStrongerCASBundle(t, cacheRoot, tcDigest, "demo", weakPM, nil, "exp-weak", false, true, true)
		seedStrongerCASBundle(t, cacheRoot, tcDigest, "demo", strongPM, nil, "exp-strong", true, true, true)

		art, matchedKey, ok := MatchCASArtifact(cacheRoot, tcDigest, "demo", weakPM, nil, "")
		if !ok || matchedKey != weakKey || art.OleanExportHash != "exp-weak" {
			t.Fatalf("expected exact weak key hit first, got ok=%v key=%q hash=%q", ok, matchedKey, art.OleanExportHash)
		}
	})

	t.Run("volatile_never_matches_stronger_key", func(t *testing.T) {
		cacheRoot := t.TempDir()
		strongPM := makePM(true, true, true)
		strongKey := seedStrongerCASBundle(t, cacheRoot, tcDigest, "demo", strongPM, nil, "exp-strong", true, true, true)
		volPM := makePM(false, true, false)
		volPM.IsVolatile = true
		if _, _, ok := MatchCASArtifact(cacheRoot, tcDigest, "demo", volPM, nil, ""); ok {
			t.Fatalf("volatile module must not match stronger CAS key")
		}
		if IsCompatibleStrongerModuleCASKey(tcDigest, "demo", volPM, nil, strongKey) {
			t.Fatalf("volatile module must not report compatible stronger key")
		}
	})
}

func TestPlanCheckPreservesStrongerMatchedCASKeyForSingleFileAfterAll(t *testing.T) {
	ctx := context.Background()
	tmp := t.TempDir()
	tcDir := filepath.Join(tmp, "tc")
	for _, sub := range []string{"bin", "lib/lean"} {
		if err := os.MkdirAll(filepath.Join(tcDir, sub), 0o755); err != nil {
			t.Fatal(err)
		}
	}
	for _, bin := range []string{"lean", "leanc", "lake"} {
		if err := os.WriteFile(filepath.Join(tcDir, "bin", bin), []byte("#!/bin/sh\nexit 0\n"), 0o755); err != nil {
			t.Fatal(err)
		}
	}
	if err := os.WriteFile(filepath.Join(tcDir, "lib/lean/Init.olean"), []byte("init"), 0o644); err != nil {
		t.Fatal(err)
	}
	elanHome := filepath.Join(tmp, "elan")
	tcID := "leanprover/lean4:v4.99.0-stronger"
	tcLink := filepath.Join(elanHome, "toolchains", "leanprover--lean4---v4.99.0-stronger")
	if err := os.MkdirAll(filepath.Dir(tcLink), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(tcDir, tcLink); err != nil {
		t.Fatal(err)
	}

	proj := filepath.Join(tmp, "proj")
	for rel, content := range map[string]string{
		"lean-toolchain":  tcID + "\n",
		"lakefile.toml":   "name = \"demo\"\ndefaultTargets = [\"Demo\"]\n\n[[lean_lib]]\nname = \"Demo\"\n",
		"Demo/Base.lean":  "module\npublic def baseVal : Nat := 1\n",
		"Demo/Mid.lean":   "module\npublic import Demo.Base\npublic def midVal : Nat := baseVal + 1\n",
		"Demo/Audit.lean": "import Demo.Mid\n#print axioms midVal\n",
	} {
		p := filepath.Join(proj, filepath.FromSlash(rel))
		if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(p, []byte(content), 0o644); err != nil {
			t.Fatal(err)
		}
	}

	cacheRoot := filepath.Join(tmp, "cache")
	env := map[string]string{"ELAN_HOME": elanHome}

	allPlan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
		WorktreeDir: proj,
		All:         true,
		ClientEnv:   env,
	})
	if err != nil {
		t.Fatalf("PlanCheck --all: %v", err)
	}
	resolved := make(map[string]ResolvedModuleArtifact)
	strongKeys := make(map[string]string)
	for _, lvl := range allPlan.Levels {
		for _, pm := range lvl {
			exp := "exp-" + pm.Module
			k := seedStrongerCASBundle(t, cacheRoot, allPlan.Layout.Toolchain.Digest, allPlan.Layout.PackageName, pm, resolved, exp, true, true, true)
			strongKeys[pm.Module] = k
			ovLib := ModuleCASOverlayLib(cacheRoot, k)
			base := ModuleArtifactBase(string(ovLib), pm.Module)
			oParts := []string{base}
			var iParts []string
			if pm.Header.IsModule {
				oParts = append(oParts, base+".server", base+".private")
				iParts = []string{strings.TrimSuffix(base, ".olean") + ".ir.sig", strings.TrimSuffix(base, ".olean") + ".ir"}
			}
			resolved[pm.Module] = ResolvedModuleArtifact{
				Module:               pm.Module,
				IsModule:             pm.Header.IsModule,
				BaseOleanPath:        oParts[0],
				OleanParts:           oParts,
				IRParts:              iParts,
				OleanExportHash:      exp,
				PrivateExportHash:    exp,
				ModuleAutomationHash: "auto-" + exp,
				AxiomDigest:          "ax-" + exp,
				Unstubbed:            true,
				BackendCompiled:      true,
			}
		}
	}

	singlePlan, err := PlanCheck(ctx, cacheRoot, CheckPlanInput{
		WorktreeDir: proj,
		Targets:     []string{"Demo/Mid.lean"},
		ClientEnv:   env,
	})
	if err != nil {
		t.Fatalf("PlanCheck single file: %v", err)
	}
	singleResolved := make(map[string]ResolvedModuleArtifact)
	for _, lvl := range singlePlan.Levels {
		for _, pm := range lvl {
			if pm.RequireUnstubbed || pm.NeedsRuntimeIR {
				t.Fatalf("%s: expected weaker single-file requirements, got ir=%v unstub=%v", pm.Module, pm.NeedsRuntimeIR, pm.RequireUnstubbed)
			}
			weakKey := ComputeModuleCASKeyForModule(singlePlan.Layout.Toolchain.Digest, singlePlan.Layout.PackageName, pm, singleResolved)
			if weakKey == strongKeys[pm.Module] {
				t.Fatalf("%s: expected distinct weak and strong physical keys", pm.Module)
			}
			if pm.InitialPlan != PlanSkipOverlay || pm.PreResolved == nil {
				t.Fatalf("%s: expected PlanSkipOverlay from stronger CAS entry, got %s", pm.Module, pm.InitialPlan)
			}
			if pm.PreResolvedCASKey != strongKeys[pm.Module] {
				t.Fatalf("%s: PreResolvedCASKey=%q, want strong key %q", pm.Module, pm.PreResolvedCASKey, strongKeys[pm.Module])
			}
			singleResolved[pm.Module] = *pm.PreResolved
		}
	}
}
