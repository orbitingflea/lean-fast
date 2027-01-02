package check

import (
	"context"
	"encoding/json"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/store"
	"github.com/orbitingflea/lean-fast/internal/workspace"
)

func TestFastModuleMetaUpstreamAxiomDigests(t *testing.T) {
	resolved := map[string]workspace.ResolvedModuleArtifact{
		"Demo.A": {Module: "Demo.A", OleanExportHash: "exp-a", AxiomDigest: "ax-a"},
		"Demo.B": {Module: "Demo.B", OleanExportHash: "exp-b", AxiomDigest: "ax-b"},
	}

	makeChecked := func(inspectsAxioms bool) checkedModule {
		return checkedModule{
			pm: workspace.PlannedModule{
				Module:         "Demo.C",
				TransitiveDeps: []string{"Demo.A", "Demo.B"},
				InspectsAxioms: inspectsAxioms,
			},
			resp: workerCheckResp{
				OleanExportHash:      "exp-c",
				PrivateExportHash:    "priv-c",
				ModuleAutomationHash: "auto-c",
				AxiomDigest:          "ax-c",
				OleanParts:           []string{"Demo/C.olean"},
			},
		}
	}

	wantExpDigest, ok := workspace.ComputeUpstreamExportsDigest(makeChecked(false).pm, resolved)
	if !ok || len(wantExpDigest) != 64 {
		t.Fatalf("ComputeUpstreamExportsDigest = (%q, %v), want 64-hex ok", wantExpDigest, ok)
	}
	wantAxDigest, ok := workspace.ComputeUpstreamAxiomsDigest([]string{"Demo.A", "Demo.B"}, resolved)
	if !ok || len(wantAxDigest) != 64 {
		t.Fatalf("ComputeUpstreamAxiomsDigest = (%q, %v), want 64-hex ok", wantAxDigest, ok)
	}

	normalMeta := makeChecked(false).fastModuleMeta(resolved)
	if normalMeta.SchemaVersion != workspace.FastMetaSchemaVersion {
		t.Fatalf("schema version = %d, want %d", normalMeta.SchemaVersion, workspace.FastMetaSchemaVersion)
	}
	if normalMeta.UpstreamAxiomsDigest != "" {
		t.Fatalf("expected empty UpstreamAxiomsDigest when InspectsAxioms=false, got %q", normalMeta.UpstreamAxiomsDigest)
	}
	if normalMeta.UpstreamExportsDigest != wantExpDigest {
		t.Fatalf("UpstreamExportsDigest = %q, want %q", normalMeta.UpstreamExportsDigest, wantExpDigest)
	}
	if normalMeta.AxiomDigest != "ax-c" {
		t.Fatalf("expected AxiomDigest preserved, got %q", normalMeta.AxiomDigest)
	}
	normalJSON, err := json.Marshal(normalMeta)
	if err != nil {
		t.Fatalf("marshal normal meta: %v", err)
	}
	if strings.Contains(string(normalJSON), "upstream_axioms_digest") ||
		strings.Contains(string(normalJSON), "upstream_export_hashes") ||
		strings.Contains(string(normalJSON), "upstream_axiom_digests") {
		t.Fatalf("expected upstream maps and unused axiom digest omitted from JSON when InspectsAxioms=false: %s", normalJSON)
	}

	inspectorMeta := makeChecked(true).fastModuleMeta(resolved)
	if inspectorMeta.SchemaVersion != workspace.FastMetaSchemaVersion {
		t.Fatalf("schema version = %d, want %d", inspectorMeta.SchemaVersion, workspace.FastMetaSchemaVersion)
	}
	if inspectorMeta.UpstreamAxiomsDigest != wantAxDigest {
		t.Fatalf("UpstreamAxiomsDigest = %q, want %q", inspectorMeta.UpstreamAxiomsDigest, wantAxDigest)
	}
	if inspectorMeta.UpstreamExportsDigest != wantExpDigest {
		t.Fatalf("UpstreamExportsDigest = %q, want %q", inspectorMeta.UpstreamExportsDigest, wantExpDigest)
	}
	inspectorJSON, err := json.Marshal(inspectorMeta)
	if err != nil {
		t.Fatalf("marshal inspector meta: %v", err)
	}
	if !strings.Contains(string(inspectorJSON), `"upstream_axioms_digest"`) {
		t.Fatalf("expected upstream_axioms_digest present in JSON when InspectsAxioms=true: %s", inspectorJSON)
	}
}

func TestFastModuleMetaWroteIRReflectsBackendCompile(t *testing.T) {
	base := checkedModule{
		pm: workspace.PlannedModule{
			Module: "Demo.A",
		},
		resp: workerCheckResp{
			OleanExportHash:      "exp-a",
			ModuleAutomationHash: "auto-a",
			AxiomDigest:          "ax-a",
			OleanParts:           []string{"Demo/A.olean"},
		},
	}
	if m := base.fastModuleMeta(nil); m.WroteIR {
		t.Fatalf("expected WroteIR=false when NeedsRuntimeIR=false, NeedsBackendCompile=false, and IRParts empty")
	}

	backendCompiled := base
	backendCompiled.pm.NeedsBackendCompile = true
	if m := backendCompiled.fastModuleMeta(nil); !m.WroteIR {
		t.Fatalf("expected WroteIR=true when NeedsBackendCompile=true even with empty IRParts")
	}

	withIRParts := base
	withIRParts.resp.IRParts = []string{"Demo/A.ir.sig", "Demo/A.ir"}
	if m := withIRParts.fastModuleMeta(nil); !m.WroteIR {
		t.Fatalf("expected WroteIR=true when resp.IRParts is non-empty")
	}
}

func findModuleFastMetaFiles(t testing.TB, cacheDir string) map[string]string {
	t.Helper()
	out := make(map[string]string)
	modDir := filepath.Join(cacheDir, store.ModulesDirName)
	err := filepath.WalkDir(modDir, func(p string, d fs.DirEntry, wErr error) error {
		if wErr != nil || d.IsDir() || !strings.HasSuffix(p, ".fastmeta") {
			return wErr
		}
		raw, err := os.ReadFile(p)
		if err != nil {
			return err
		}
		var meta workspace.FastModuleMeta
		if err := json.Unmarshal(raw, &meta); err != nil {
			return err
		}
		out[meta.Module] = p
		return nil
	})
	if err != nil {
		t.Fatalf("walk modules dir: %v", err)
	}
	return out
}

func totalFastMetaBytes(t testing.TB, cacheDir string) (int64, int) {
	t.Helper()
	var total int64
	var count int
	modDir := filepath.Join(cacheDir, store.ModulesDirName)
	err := filepath.WalkDir(modDir, func(p string, d fs.DirEntry, wErr error) error {
		if wErr != nil || d.IsDir() || !strings.HasSuffix(p, ".fastmeta") {
			return wErr
		}
		info, err := d.Info()
		if err != nil {
			return err
		}
		total += info.Size()
		count++
		return nil
	})
	if err != nil {
		t.Fatalf("walk fastmeta bytes: %v", err)
	}
	return total, count
}

func TestCheckFastMetaOmitsUnusedUpstreamAxiomDigests(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "def a : Nat := 1\n",
		"Demo/B.lean": "import Demo.A\ndef b : Nat := a + 1\n",
		"Demo/C.lean": "import Demo.B\n#print axioms b\n",
	})
	cfg := abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)}
	expHashes := map[string]string{
		"Demo.A": "exp-a",
		"Demo.B": "exp-b",
		"Demo.C": "exp-c",
	}
	v1Bin := makeFakeWorker(t, fakeWorkerSpec{
		ExportHashByMod: expHashes,
		AxiomDigest:     "ax-v1",
	})

	cold := Check(context.Background(), cfg, abstract.CheckRequest{CheckAll: true}, WithBaseEnv(baseEnv), withWorkerBinary(v1Bin))
	if !cold.Passed || cold.Failure != nil || len(cold.Modules) != 3 {
		t.Fatalf("cold check failed: %+v", cold)
	}

	metaPaths := findModuleFastMetaFiles(t, cacheDir)
	for _, mod := range []string{"Demo.A", "Demo.B", "Demo.C"} {
		if metaPaths[mod] == "" {
			t.Fatalf("missing .fastmeta for %s (found %v)", mod, metaPaths)
		}
	}

	rawB, err := os.ReadFile(metaPaths["Demo.B"])
	if err != nil {
		t.Fatalf("read Demo.B fastmeta: %v", err)
	}
	if strings.Contains(string(rawB), "upstream_axioms_digest") {
		t.Fatalf("expected Demo.B .fastmeta to omit upstream_axioms_digest: %s", rawB)
	}
	var metaB workspace.FastModuleMeta
	if err := json.Unmarshal(rawB, &metaB); err != nil {
		t.Fatalf("unmarshal Demo.B fastmeta: %v", err)
	}
	if len(metaB.UpstreamExportsDigest) != 64 || metaB.AxiomDigest != "ax-v1" {
		t.Fatalf("Demo.B fastmeta missing upstream exports digest or axiom digest: %+v", metaB)
	}

	rawC, err := os.ReadFile(metaPaths["Demo.C"])
	if err != nil {
		t.Fatalf("read Demo.C fastmeta: %v", err)
	}
	var metaC workspace.FastModuleMeta
	if err := json.Unmarshal(rawC, &metaC); err != nil {
		t.Fatalf("unmarshal Demo.C fastmeta: %v", err)
	}
	wantCAx, ok := workspace.ComputeUpstreamAxiomsDigest([]string{"Demo.A", "Demo.B"}, map[string]workspace.ResolvedModuleArtifact{
		"Demo.A": {AxiomDigest: "ax-v1"},
		"Demo.B": {AxiomDigest: "ax-v1"},
	})
	if !ok || metaC.UpstreamAxiomsDigest != wantCAx {
		t.Fatalf("expected Demo.C .fastmeta UpstreamAxiomsDigest=%q, got %q", wantCAx, metaC.UpstreamAxiomsDigest)
	}

	warm := Check(context.Background(), cfg, abstract.CheckRequest{CheckAll: true}, WithBaseEnv(baseEnv), withWorkerBinary(v1Bin))
	if !warm.Passed || warm.Failure != nil || len(warm.Modules) != 3 {
		t.Fatalf("warm check failed: %+v", warm)
	}
	for _, m := range warm.Modules {
		if !m.ModuleCacheHit {
			t.Fatalf("expected cache hit for %s, got %+v", m.Module, m)
		}
	}

	metaB.UpstreamAxiomsDigest = "extra-unused-ax-digest"
	legacyRawB, err := json.Marshal(metaB)
	if err != nil {
		t.Fatalf("marshal Demo.B fastmeta with extra axiom digest: %v", err)
	}
	if err := os.WriteFile(metaPaths["Demo.B"], legacyRawB, 0o600); err != nil {
		t.Fatalf("write Demo.B fastmeta: %v", err)
	}
	legacyWarm := Check(context.Background(), cfg, abstract.CheckRequest{CheckAll: true}, WithBaseEnv(baseEnv), withWorkerBinary(v1Bin))
	if !legacyWarm.Passed || legacyWarm.Failure != nil || len(legacyWarm.Modules) != 3 {
		t.Fatalf("extra axiom digest compatibility check failed: %+v", legacyWarm)
	}
	for _, m := range legacyWarm.Modules {
		if !m.ModuleCacheHit {
			t.Fatalf("expected cache hit for %s, got %+v", m.Module, m)
		}
	}

	if err := os.WriteFile(filepath.Join(projDir, "Demo", "A.lean"), []byte("def a : Nat := 1 -- axiom change\n"), 0o644); err != nil {
		t.Fatalf("edit Demo/A.lean: %v", err)
	}
	v2Bin := makeFakeWorker(t, fakeWorkerSpec{
		ExportHashByMod: expHashes,
		AxiomDigest:     "ax-v2",
	})
	afterAxChange := Check(context.Background(), cfg, abstract.CheckRequest{CheckAll: true}, WithBaseEnv(baseEnv), withWorkerBinary(v2Bin))
	if !afterAxChange.Passed || afterAxChange.Failure != nil || len(afterAxChange.Modules) != 3 {
		t.Fatalf("check after axiom digest change failed: %+v", afterAxChange)
	}
	hits := make(map[string]bool, 3)
	for _, m := range afterAxChange.Modules {
		hits[string(m.Module)] = m.ModuleCacheHit
	}
	if hits["Demo.A"] {
		t.Fatalf("expected Demo.A cache miss after edit")
	}
	if !hits["Demo.B"] {
		t.Fatalf("expected Demo.B cache hit when only Demo.A axiom digest changed")
	}
	if hits["Demo.C"] {
		t.Fatalf("expected Demo.C cache miss when upstream Demo.A axiom digest changed")
	}

	if err := os.WriteFile(filepath.Join(projDir, "Demo", "B.lean"), []byte("import Demo.A\ndef b : Nat := a + 1\n#print axioms b\n"), 0o644); err != nil {
		t.Fatalf("edit Demo/B.lean to inspect axioms: %v", err)
	}
	flipped := Check(context.Background(), cfg, abstract.CheckRequest{CheckAll: true}, WithBaseEnv(baseEnv), withWorkerBinary(v2Bin))
	if !flipped.Passed || flipped.Failure != nil || len(flipped.Modules) != 3 {
		t.Fatalf("check after enabling InspectsAxioms on Demo.B failed: %+v", flipped)
	}
	for _, m := range flipped.Modules {
		if m.Module == "Demo.B" && m.ModuleCacheHit {
			t.Fatalf("expected Demo.B cache miss after adding #print axioms")
		}
	}
	var flippedMetaB workspace.FastModuleMeta
	foundFlippedB := false
	if err := filepath.WalkDir(filepath.Join(cacheDir, store.ModulesDirName), func(p string, d fs.DirEntry, wErr error) error {
		if wErr != nil || d.IsDir() || !strings.HasSuffix(p, ".fastmeta") || p == metaPaths["Demo.B"] {
			return wErr
		}
		raw, rErr := os.ReadFile(p)
		if rErr != nil {
			return rErr
		}
		var m workspace.FastModuleMeta
		if json.Unmarshal(raw, &m) == nil && m.Module == "Demo.B" {
			flippedMetaB = m
			foundFlippedB = true
		}
		return nil
	}); err != nil {
		t.Fatalf("walk modules dir after flipping Demo.B: %v", err)
	}
	if !foundFlippedB {
		t.Fatalf("missing newly published .fastmeta for Demo.B after enabling InspectsAxioms")
	}
	wantBAx, ok := workspace.ComputeUpstreamAxiomsDigest([]string{"Demo.A"}, map[string]workspace.ResolvedModuleArtifact{
		"Demo.A": {AxiomDigest: "ax-v2"},
	})
	if !ok || flippedMetaB.UpstreamAxiomsDigest != wantBAx {
		t.Fatalf("expected new Demo.B .fastmeta UpstreamAxiomsDigest=%q, got %q", wantBAx, flippedMetaB.UpstreamAxiomsDigest)
	}
}

func TestPublishStagedCASAtomicAndNonDestructive(t *testing.T) {
	ctx, cacheDir, pm := context.Background(), t.TempDir(), workspace.PlannedModule{Module: "Demo.A"}
	casKey := workspace.ComputeModuleCASKeyForModule(workspace.Hash256{}, "demo", pm, nil)
	targetLib := workspace.ModuleCASOverlayLib(cacheDir, casKey)
	targetOlean := workspace.ModuleArtifactBase(string(targetLib), pm.Module)
	_ = os.MkdirAll(filepath.Dir(targetOlean), 0o700)
	_ = os.WriteFile(targetOlean, []byte("old-stubbed"), 0o600)
	oldChecked := checkedModule{pm: pm, resp: workerCheckResp{OleanExportHash: "exp-a", AxiomDigest: "ax-a", OleanParts: []string{targetOlean}}, hasStubbed: true}
	if err := workspace.SaveFastModuleMeta(targetLib, oldChecked.fastModuleMeta(nil)); err != nil {
		t.Fatal(err)
	}
	makeStage := func(body string) (string, string, string, checkedModule) {
		root := filepath.Join(cacheDir, store.ModulesDirName, fmt.Sprintf("tmp.test.%d", runScratchSeq.Add(1)))
		lib := filepath.Join(root, "lib", "lean")
		ol := workspace.ModuleArtifactBase(lib, pm.Module)
		_ = os.MkdirAll(filepath.Dir(ol), 0o700)
		_ = os.WriteFile(ol, []byte(body), 0o600)
		return root, lib, ol, checkedModule{pm: pm, resp: workerCheckResp{OleanExportHash: "exp-a", AxiomDigest: "ax-a", OleanParts: []string{ol}}}
	}

	sr1, sl1, so1, cm1 := makeStage("new-unstubbed")
	job := &moduleJob{w: &waveExecContext{cacheDir: cacheDir}, layout: &workspace.ProjectLayout{}, pm: &pm, needUnstubbed: true, casKey: casKey, stageRoot: sr1, stageLib: sl1, targetOverlayLib: targetLib}
	if gotArt, pub, _, cons := job.publishStagedCAS(ctx, cm1, cm1.resolvedArtifact()); pub || cons || gotArt.BaseOleanPath != so1 {
		t.Fatalf("expected non-destructive fallback over live stubbed bundle, got pub=%v cons=%v", pub, cons)
	}
	if raw, _ := os.ReadFile(targetOlean); string(raw) != "old-stubbed" {
		t.Fatalf("live bundle modified: %q", raw)
	}
	if raw, _ := os.ReadFile(so1); string(raw) != "new-unstubbed" {
		t.Fatalf("stageRoot damaged: %q", raw)
	}
	_ = os.RemoveAll(sr1)

	staleExtra := targetOlean + ".server"
	_ = os.WriteFile(staleExtra, []byte("stale"), 0o600)
	_ = os.Remove(workspace.ModuleMetaPath(targetLib, pm.Module))
	sr2, sl2, _, cm2 := makeStage("new-clean")
	job.stageRoot, job.stageLib = sr2, sl2
	if _, pub, _, cons := job.publishStagedCAS(ctx, cm2, cm2.resolvedArtifact()); !pub || !cons {
		t.Fatalf("expected atomic swap of broken bundle, got pub=%v cons=%v", pub, cons)
	}
	if raw, _ := os.ReadFile(targetOlean); string(raw) != "new-clean" {
		t.Fatalf("replaced olean = %q, want new-clean", raw)
	}
	if _, err := os.Stat(staleExtra); !os.IsNotExist(err) {
		t.Fatalf("expected stale companion removed, err=%v", err)
	}
}

func TestPublishStagedCASReplacesCorruptAndIncompleteBundles(t *testing.T) {
	ctx := context.Background()

	t.Run("corrupt_fastmeta_and_missing_olean", func(t *testing.T) {
		cacheDir := t.TempDir()
		pm := workspace.PlannedModule{Module: "Demo.A"}
		casKey := workspace.ComputeModuleCASKeyForModule(workspace.Hash256{}, "demo", pm, nil)
		targetLib := workspace.ModuleCASOverlayLib(cacheDir, casKey)
		targetOlean := workspace.ModuleArtifactBase(string(targetLib), pm.Module)
		metaPath := workspace.ModuleMetaPath(targetLib, pm.Module)

		makeStage := func(body string) (string, string, checkedModule) {
			root := filepath.Join(cacheDir, store.ModulesDirName, fmt.Sprintf("tmp.test.%d", runScratchSeq.Add(1)))
			lib := filepath.Join(root, "lib", "lean")
			ol := workspace.ModuleArtifactBase(lib, pm.Module)
			if err := os.MkdirAll(filepath.Dir(ol), 0o700); err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(ol, []byte(body), 0o600); err != nil {
				t.Fatal(err)
			}
			return root, lib, checkedModule{
				pm:   pm,
				resp: workerCheckResp{OleanExportHash: "exp-a", AxiomDigest: "ax-a", OleanParts: []string{ol}},
			}
		}

		if err := os.MkdirAll(filepath.Dir(targetOlean), 0o700); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(targetOlean, []byte("stale-olean"), 0o600); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(metaPath, []byte("{corrupt"), 0o600); err != nil {
			t.Fatal(err)
		}

		sr1, sl1, cm1 := makeStage("repaired-corrupt-meta")
		job := &moduleJob{
			w:                &waveExecContext{cacheDir: cacheDir},
			layout:           &workspace.ProjectLayout{},
			pm:               &pm,
			casKey:           casKey,
			stageRoot:        sr1,
			stageLib:         sl1,
			targetOverlayLib: targetLib,
		}
		if _, pub, _, cons := job.publishStagedCAS(ctx, cm1, cm1.resolvedArtifact()); !pub || !cons {
			t.Fatalf("expected corrupt .fastmeta bundle to be replaced, got pub=%v cons=%v", pub, cons)
		}
		if raw, err := os.ReadFile(targetOlean); err != nil || string(raw) != "repaired-corrupt-meta" {
			t.Fatalf("repaired olean = (%q, %v), want repaired-corrupt-meta", raw, err)
		}
		if _, _, ok := job.matchCAS(ctx, false); !ok {
			t.Fatal("expected matchCAS hit after replacing corrupt .fastmeta")
		}

		if err := os.Remove(targetOlean); err != nil {
			t.Fatal(err)
		}
		sr2, sl2, cm2 := makeStage("repaired-missing-olean")
		job.stageRoot, job.stageLib = sr2, sl2
		if _, pub, _, cons := job.publishStagedCAS(ctx, cm2, cm2.resolvedArtifact()); !pub || !cons {
			t.Fatalf("expected missing-.olean bundle to be replaced, got pub=%v cons=%v", pub, cons)
		}
		if raw, err := os.ReadFile(targetOlean); err != nil || string(raw) != "repaired-missing-olean" {
			t.Fatalf("repaired olean = (%q, %v), want repaired-missing-olean", raw, err)
		}
		if _, _, ok := job.matchCAS(ctx, false); !ok {
			t.Fatal("expected matchCAS hit after replacing missing-.olean bundle")
		}
	})

	t.Run("missing_required_ir_part", func(t *testing.T) {
		cacheDir := t.TempDir()
		pm := workspace.PlannedModule{
			Module:         "Demo.M",
			Header:         workspace.ParsedHeader{IsModule: true},
			NeedsRuntimeIR: true,
		}
		casKey := workspace.ComputeModuleCASKeyForModule(workspace.Hash256{}, "demo", pm, nil)
		targetLib := workspace.ModuleCASOverlayLib(cacheDir, casKey)
		targetOlean := workspace.ModuleArtifactBase(string(targetLib), pm.Module)
		targetStem := strings.TrimSuffix(targetOlean, ".olean")
		if err := os.MkdirAll(filepath.Dir(targetOlean), 0o700); err != nil {
			t.Fatal(err)
		}
		oldOleanParts := []string{targetOlean, targetOlean + ".server", targetOlean + ".private"}
		for _, p := range oldOleanParts {
			if err := os.WriteFile(p, []byte("old"), 0o600); err != nil {
				t.Fatal(err)
			}
		}
		oldIRParts := []string{targetStem + ".ir.sig", targetStem + ".ir"}
		if err := os.WriteFile(oldIRParts[1], []byte("old-ir"), 0o600); err != nil {
			t.Fatal(err)
		}
		oldChecked := checkedModule{
			pm: pm,
			resp: workerCheckResp{
				OleanExportHash: "exp-m",
				AxiomDigest:     "ax-m",
				OleanParts:      oldOleanParts,
				IRParts:         oldIRParts,
			},
		}
		if err := workspace.SaveFastModuleMeta(targetLib, oldChecked.fastModuleMeta(nil)); err != nil {
			t.Fatal(err)
		}

		root := filepath.Join(cacheDir, store.ModulesDirName, fmt.Sprintf("tmp.test.%d", runScratchSeq.Add(1)))
		lib := filepath.Join(root, "lib", "lean")
		ol := workspace.ModuleArtifactBase(lib, pm.Module)
		stem := strings.TrimSuffix(ol, ".olean")
		if err := os.MkdirAll(filepath.Dir(ol), 0o700); err != nil {
			t.Fatal(err)
		}
		newOleanParts := []string{ol, ol + ".server", ol + ".private"}
		newIRParts := []string{stem + ".ir.sig", stem + ".ir"}
		for _, p := range append(append([]string(nil), newOleanParts...), newIRParts...) {
			if err := os.WriteFile(p, []byte("repaired-ir"), 0o600); err != nil {
				t.Fatal(err)
			}
		}
		cm := checkedModule{
			pm: pm,
			resp: workerCheckResp{
				OleanExportHash: "exp-m",
				AxiomDigest:     "ax-m",
				OleanParts:      newOleanParts,
				IRParts:         newIRParts,
			},
		}
		job := &moduleJob{
			w:                &waveExecContext{cacheDir: cacheDir},
			layout:           &workspace.ProjectLayout{},
			pm:               &pm,
			casKey:           casKey,
			stageRoot:        root,
			stageLib:         lib,
			targetOverlayLib: targetLib,
		}
		if _, pub, _, cons := job.publishStagedCAS(ctx, cm, cm.resolvedArtifact()); !pub || !cons {
			t.Fatalf("expected missing-.ir.sig bundle to be replaced, got pub=%v cons=%v", pub, cons)
		}
		if _, _, ok := job.matchCAS(ctx, false); !ok {
			t.Fatal("expected matchCAS hit after replacing missing-.ir.sig bundle")
		}
	})

	t.Run("end_to_end_check_repairs_corrupt_and_missing_artifacts", func(t *testing.T) {
		for _, breakMode := range []string{"corrupt_meta", "missing_olean"} {
			t.Run(breakMode, func(t *testing.T) {
				projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
					"Demo/A.lean": "def a : Nat := 1\n",
				})
				cfg := abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)}
				bin := makeFakeWorker(t, fakeWorkerSpec{ExportHash: "exp-a"})
				req := abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, SkipReverseDeps: true}

				cold := Check(ctx, cfg, req, WithBaseEnv(baseEnv), withWorkerBinary(bin))
				if !cold.Passed || len(cold.Modules) != 1 || cold.Modules[0].ModuleCacheHit {
					t.Fatalf("cold check failed: %+v", cold)
				}

				var metaPath, oleanPath string
				_ = filepath.WalkDir(filepath.Join(cacheDir, store.ModulesDirName), func(p string, d fs.DirEntry, wErr error) error {
					if wErr != nil || d.IsDir() {
						return nil
					}
					if strings.HasSuffix(p, ".fastmeta") {
						metaPath = p
					}
					if strings.HasSuffix(p, ".olean") {
						oleanPath = p
					}
					return nil
				})
				if metaPath == "" || oleanPath == "" {
					t.Fatalf("missing CAS files: meta=%q olean=%q", metaPath, oleanPath)
				}
				if breakMode == "corrupt_meta" {
					if err := os.WriteFile(metaPath, []byte("not-json"), 0o600); err != nil {
						t.Fatal(err)
					}
				} else {
					if err := os.Remove(oleanPath); err != nil {
						t.Fatal(err)
					}
				}

				repair := Check(ctx, cfg, req, WithBaseEnv(baseEnv), withWorkerBinary(bin))
				if !repair.Passed || len(repair.Modules) != 1 || repair.Modules[0].ModuleCacheHit {
					t.Fatalf("repair check failed: %+v", repair)
				}

				warm := Check(ctx, cfg, req, WithBaseEnv(baseEnv), withWorkerBinary(bin))
				if !warm.Passed || len(warm.Modules) != 1 || !warm.Modules[0].ModuleCacheHit {
					t.Fatalf("expected warm CAS hit after repair, got %+v", warm)
				}
			})
		}
	})
}

func TestFastMetaSizeBoundedInDeepChain(t *testing.T) {
	const count = 40
	files := make(map[string]string, count)
	for i := 0; i < count; i++ {
		name := fmt.Sprintf("Demo/M%03d.lean", i)
		if i == 0 {
			files[name] = "def m0 : Nat := 0\n"
		} else {
			files[name] = fmt.Sprintf("import Demo.M%03d\ndef m%d : Nat := m%d + 1\n", i-1, i, i-1)
		}
	}
	projDir, cacheDir, baseEnv := makeFakeProject(t, files)
	cfg := abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)}
	bin := makeFakeWorker(t, fakeWorkerSpec{})

	cold := Check(context.Background(), cfg, abstract.CheckRequest{CheckAll: true}, WithBaseEnv(baseEnv), withWorkerBinary(bin))
	if !cold.Passed || cold.Failure != nil || len(cold.Modules) != count {
		t.Fatalf("cold chain check failed: passed=%v mods=%d failure=%+v", cold.Passed, len(cold.Modules), cold.Failure)
	}

	metaPaths := findModuleFastMetaFiles(t, cacheDir)
	if len(metaPaths) != count {
		t.Fatalf("expected %d .fastmeta files, got %d", count, len(metaPaths))
	}
	stShallow, err := os.Stat(metaPaths["Demo.M001"])
	if err != nil {
		t.Fatalf("stat shallow .fastmeta: %v", err)
	}
	stDeep, err := os.Stat(metaPaths[fmt.Sprintf("Demo.M%03d", count-1)])
	if err != nil {
		t.Fatalf("stat deep .fastmeta: %v", err)
	}
	diff := stDeep.Size() - stShallow.Size()
	if diff < 0 {
		diff = -diff
	}
	if diff > 128 {
		t.Fatalf("deep .fastmeta size (%d B) grew relative to shallow (%d B); expected O(1) size", stDeep.Size(), stShallow.Size())
	}

	warm := Check(context.Background(), cfg, abstract.CheckRequest{CheckAll: true}, WithBaseEnv(baseEnv), withWorkerBinary(bin))
	if !warm.Passed || warm.Failure != nil || len(warm.Modules) != count {
		t.Fatalf("warm chain check failed: passed=%v mods=%d failure=%+v", warm.Passed, len(warm.Modules), warm.Failure)
	}
	for _, m := range warm.Modules {
		if !m.ModuleCacheHit {
			t.Fatalf("expected warm cache hit for %s", m.Module)
		}
	}
}

func BenchmarkCheckWarmAllDeepGraph(b *testing.B) {
	setupChain := func(b *testing.B, count int) (string, string, []string, string, int64) {
		b.Helper()
		files := make(map[string]string, count)
		for i := 0; i < count; i++ {
			name := fmt.Sprintf("Demo/M%04d.lean", i)
			if i == 0 {
				files[name] = "def m0 : Nat := 0\n"
			} else {
				files[name] = fmt.Sprintf("import Demo.M%04d\ndef m%d : Nat := m%d + 1\n", i-1, i, i-1)
			}
		}
		projDir, cacheDir, baseEnv := makeFakeProject(b, files)
		cfg := abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)}
		workerBin := makeFakeWorker(b, fakeWorkerSpec{})
		cold := Check(context.Background(), cfg, abstract.CheckRequest{CheckAll: true}, WithBaseEnv(baseEnv), withWorkerBinary(workerBin))
		if !cold.Passed || cold.Failure != nil || len(cold.Modules) != count {
			b.Fatalf("cold chain setup failed: passed=%v mods=%d failure=%+v", cold.Passed, len(cold.Modules), cold.Failure)
		}
		metaBytes, metaCount := totalFastMetaBytes(b, cacheDir)
		if metaCount != count {
			b.Fatalf("expected %d .fastmeta files, got %d", count, metaCount)
		}
		return projDir, cacheDir, baseEnv, workerBin, metaBytes
	}

	setupLayeredDAG := func(b *testing.B, layers, width int, topInspectsAxioms bool) (string, string, []string, string, int64) {
		b.Helper()
		count := layers * width
		files := make(map[string]string, count)
		for l := 0; l < layers; l++ {
			for w := 0; w < width; w++ {
				var sb strings.Builder
				if l > 0 {
					for pw := 0; pw < width; pw++ {
						fmt.Fprintf(&sb, "import Demo.L%03d_W%d\n", l-1, pw)
					}
				}
				fmt.Fprintf(&sb, "def v_%d_%d : Nat := %d\n", l, w, l*width+w)
				if topInspectsAxioms && l == layers-1 {
					fmt.Fprintf(&sb, "#print axioms v_%d_%d\n", l, w)
				}
				files[fmt.Sprintf("Demo/L%03d_W%d.lean", l, w)] = sb.String()
			}
		}
		projDir, cacheDir, baseEnv := makeFakeProject(b, files)
		cfg := abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)}
		workerBin := makeFakeWorker(b, fakeWorkerSpec{})
		cold := Check(context.Background(), cfg, abstract.CheckRequest{CheckAll: true}, WithBaseEnv(baseEnv), withWorkerBinary(workerBin))
		if !cold.Passed || cold.Failure != nil || len(cold.Modules) != count {
			b.Fatalf("cold layered DAG setup failed: passed=%v mods=%d failure=%+v", cold.Passed, len(cold.Modules), cold.Failure)
		}
		metaBytes, metaCount := totalFastMetaBytes(b, cacheDir)
		if metaCount != count {
			b.Fatalf("expected %d .fastmeta files, got %d", count, metaCount)
		}
		return projDir, cacheDir, baseEnv, workerBin, metaBytes
	}

	runWarmAll := func(b *testing.B, projDir, cacheDir string, baseEnv []string, workerBin string, count int, metaBytes int64) {
		cfg := abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)}
		req := abstract.CheckRequest{CheckAll: true}
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			res := Check(context.Background(), cfg, req, WithBaseEnv(baseEnv), withWorkerBinary(workerBin))
			if !res.Passed || res.Failure != nil || len(res.Modules) != count {
				b.Fatalf("unexpected warm --all result: passed=%v mods=%d failure=%+v", res.Passed, len(res.Modules), res.Failure)
			}
			for _, m := range res.Modules {
				if !m.ModuleCacheHit {
					b.Fatalf("expected cache hit for %s", m.Module)
				}
			}
		}
		b.StopTimer()
		b.ReportMetric(float64(metaBytes), "fastmeta-bytes")
	}

	b.Run("Chain400", func(b *testing.B) {
		const count = 400
		projDir, cacheDir, baseEnv, workerBin, metaBytes := setupChain(b, count)
		runWarmAll(b, projDir, cacheDir, baseEnv, workerBin, count, metaBytes)
	})

	b.Run("LayeredDAG400_Mixed", func(b *testing.B) {
		const layers, width = 100, 4
		projDir, cacheDir, baseEnv, workerBin, metaBytes := setupLayeredDAG(b, layers, width, true)
		runWarmAll(b, projDir, cacheDir, baseEnv, workerBin, layers*width, metaBytes)
	})
}
