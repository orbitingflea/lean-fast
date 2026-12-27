package worker

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

func TestWorkerLean438Compat(t *testing.T) {
	if testing.Short() {
		t.Skip("skipping live Lean 4.38 worker test in -short mode")
	}
	tcID := strings.TrimSpace(os.Getenv("LEAN_FAST_TEST_LEAN438_TOOLCHAIN"))
	if tcID == "" {
		tcID = "leanprover/lean4:v4.38.0-rc2"
	}
	projDir := t.TempDir()
	if err := os.WriteFile(filepath.Join(projDir, "lean-toolchain"), []byte(tcID+"\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	ctx := context.Background()
	tc, err := toolchain.Resolve(ctx, projDir, toolchain.ResolveOptions{})
	if err != nil {
		if os.Getenv("LEAN_FAST_REQUIRE_LEAN438_TESTS") == "1" {
			t.Fatalf("Lean 4.38 toolchain %s required: %v", tcID, err)
		}
		t.Skipf("skipping Lean 4.38 compat test: %s not available: %v", tcID, err)
	}

	strictTC, countFile := strictLeanToolchain(t, tc)
	binPath, err := EnsureWorkerBinary(ctx, t.TempDir(), strictTC)
	if err != nil {
		t.Fatalf("EnsureWorkerBinary (%s): %v", tcID, err)
	}
	if countFile != "" {
		rawCount, rErr := os.ReadFile(countFile)
		if rErr != nil {
			t.Fatalf("read lean invocation log: %v", rErr)
		}
		if got := len(strings.Fields(string(rawCount))); got != len(workerModuleOrder) {
			t.Fatalf("expected %d lean invocations, got %d", len(workerModuleOrder), got)
		}
	}

	t.Run("byte_array_literal_and_inductive_flags_digests", func(t *testing.T) {
		buildDir := t.TempDir()
		pkgDir := filepath.Join(buildDir, "Worker")
		if err := os.MkdirAll(pkgDir, 0o700); err != nil {
			t.Fatal(err)
		}
		for _, mod := range []string{"Crypto", "Compat", "EnvHash"} {
			src, rErr := embeddedWorkerFS.ReadFile("src/Worker/" + mod + ".lean")
			if rErr != nil {
				t.Fatal(rErr)
			}
			if wErr := os.WriteFile(filepath.Join(pkgDir, mod+".lean"), src, 0o600); wErr != nil {
				t.Fatal(wErr)
			}
		}
		cSupport := filepath.Join(buildDir, "worker_io.c")
		if err := os.WriteFile(cSupport, embeddedWorkerCSupport, 0o600); err != nil {
			t.Fatal(err)
		}
		driverSrc := strings.Join([]string{
			"import Lean",
			"import Worker.Crypto",
			"import Worker.Compat",
			"import Worker.EnvHash",
			"",
			"open Lean LeanFastWorker",
			"",
			"private def assertDistinct (label : String) (xs : Array String) : IO Unit := do",
			"  for i in [0:xs.size] do",
			"    for j in [i+1:xs.size] do",
			"      if xs[i]! == xs[j]! then",
			"        throw <| IO.userError s!\"{label}: collision at {i} and {j}: {xs[i]!}\"",
			"",
			"def main : IO Unit := do",
			"  let lits := #[",
			"    exprStructHex (.lit (.byteArrayVal (ByteArray.mk #[]))),",
			"    exprStructHex (.lit (.byteArrayVal (ByteArray.mk #[65, 66]))),",
			"    exprStructHex (.lit (.byteArrayVal (ByteArray.mk #[65, 67]))),",
			"    exprStructHex (.lit (.byteArrayVal (ByteArray.mk #[65, 66, 0]))),",
			"    exprStructHex (.lit (.strVal \"AB\")),",
			"    exprStructHex (.lit (.natVal 65))",
			"  ]",
			"  assertDistinct \"literals\" lits",
			"  let base : InductiveVal := {",
			"    name := `T, levelParams := [], type := .sort .zero,",
			"    numParams := 0, numIndices := 0, all := [`T], ctors := [],",
			"    numNested := 0, isRec := false, isUnsafe := false,",
			"    isImpredicative := false, isK := false, hasProjections := false,",
			"    hasEta := false, hasLargeElim := false",
			"  }",
			"  let vals := #[",
			"    base,",
			"    { base with isImpredicative := true },",
			"    { base with isK := true },",
			"    { base with hasProjections := true },",
			"    { base with hasEta := true },",
			"    { base with hasLargeElim := true }",
			"  ]",
			"  assertDistinct \"inductive_flags\" (vals.map fun v => bytesToHex (putInductiveFlags HashBuf.empty v))",
			"",
		}, "\n")
		driverLean := filepath.Join(buildDir, "Main.lean")
		if err := os.WriteFile(driverLean, []byte(driverSrc), 0o600); err != nil {
			t.Fatal(err)
		}
		cleanEnv := workerBuildEnv(os.Environ(), buildDir)
		cFiles := []string{cSupport}
		for _, spec := range []struct{ src, olean, c string }{
			{filepath.Join(pkgDir, "Crypto.lean"), filepath.Join(pkgDir, "Crypto.olean"), filepath.Join(pkgDir, "Crypto.c")},
			{filepath.Join(pkgDir, "Compat.lean"), filepath.Join(pkgDir, "Compat.olean"), filepath.Join(pkgDir, "Compat.c")},
			{filepath.Join(pkgDir, "EnvHash.lean"), filepath.Join(pkgDir, "EnvHash.olean"), filepath.Join(pkgDir, "EnvHash.c")},
			{driverLean, filepath.Join(buildDir, "Main.olean"), filepath.Join(buildDir, "Main.c")},
		} {
			cmd := exec.CommandContext(ctx, tc.Sysroot.BinLean(), "-DwarningAsError=true", "-R", buildDir, "-Dweak.compiler.postponeCompile=false", "-o", spec.olean, "-c", spec.c, spec.src)
			cmd.Dir = buildDir
			cmd.Env = cleanEnv
			if out, cErr := cmd.CombinedOutput(); cErr != nil {
				t.Fatalf("compile %s: %v\n%s", filepath.Base(spec.src), cErr, string(out))
			}
			cFiles = append(cFiles, spec.c)
		}
		driverBin := filepath.Join(buildDir, "compat-driver")
		if runtime.GOOS == "windows" {
			driverBin += ".exe"
		}
		libDir := string(tc.Sysroot.LibLeanDir())
		leancArgs := append([]string{"-O2"}, cFiles...)
		leancArgs = append(leancArgs, "-L"+libDir, "-lleanshared", "-Wl,-rpath,"+libDir, "-o", driverBin)
		linkCmd := exec.CommandContext(ctx, tc.Sysroot.BinLeanc(), leancArgs...)
		linkCmd.Dir = buildDir
		linkCmd.Env = cleanEnv
		if out, lErr := linkCmd.CombinedOutput(); lErr != nil {
			t.Fatalf("link compat-driver: %v\n%s", lErr, string(out))
		}
		runCmd := exec.CommandContext(ctx, driverBin)
		runCmd.Env = cleanEnv
		if out, rErr := runCmd.CombinedOutput(); rErr != nil {
			t.Fatalf("run compat-driver: %v\n%s", rErr, string(out))
		}
	})

	t.Run("unresolved_module_imports_affect_axiom_digest", func(t *testing.T) {
		outDir := t.TempDir()
		depBase := filepath.Join(outDir, "Dep.olean")
		depRes := runWorkerCheckFrames(t, ctx, binPath, tc, map[string]string{},
			map[string]any{
				"op": "init", "toolchain_digest": tc.Digest.Hex(), "external_env_digest": "test-ext",
				"is_module": true, "prelude": false, "imports": []any{}, "local_arts": []any{}, "semantic_opts": []any{},
			},
			map[string]any{
				"op": "check", "req_id": 1, "module": "Dep", "file_name": "Dep.lean",
				"content":         "module\npublic theorem t1 : True := trivial\npublic theorem t2 : True := trivial\n",
				"local_modules":   []any{},
				"emit_olean_base": depBase,
				"write_ir":        true,
			},
		)
		if !depRes.OK {
			t.Fatalf("Dep check failed: %+v", depRes)
		}
		depParts := []string{depBase}
		checkUse := func(target string, proofs map[string]string) workerCheckResp {
			res := runWorkerCheckFrames(t, ctx, binPath, tc, proofs,
				map[string]any{
					"op": "init", "toolchain_digest": tc.Digest.Hex(), "external_env_digest": "test-ext",
					"is_module": true, "prelude": false,
					"imports":       []map[string]any{{"module": "Dep", "is_exported": false, "import_all": false, "is_meta": false}},
					"local_arts":    []map[string]any{{"module": "Dep", "olean_parts": depParts, "ir_parts": []any{}}},
					"semantic_opts": []any{},
				},
				map[string]any{
					"op": "check", "req_id": 1, "module": "Use", "file_name": "Use.lean",
					"content":       "module\nimport Dep\ndef anchor : Nat := 0\npublic theorem u : True := by exact " + target + "\n",
					"local_modules": []string{"Dep"},
				},
			)
			if !res.OK {
				t.Fatalf("Use(%s) check failed: %+v", target, res)
			}
			if res.AxiomDigest == "" {
				t.Fatalf("Use(%s) returned empty axiom_digest: %+v", target, res)
			}
			return res
		}
		proofs := map[string]string{}
		r1 := checkUse("t1", proofs)
		r1Warm := checkUse("t1", proofs)
		if r1Warm.TheoremHits != 1 || r1Warm.AxiomDigest != r1.AxiomDigest {
			t.Fatalf("expected warm hit preserving axiom_digest %q, got hits=%d digest=%q", r1.AxiomDigest, r1Warm.TheoremHits, r1Warm.AxiomDigest)
		}
		r2 := checkUse("t2", map[string]string{})
		if r1.AxiomDigest == r2.AxiomDigest {
			t.Fatalf("expected distinct axiom_digest for unresolved imported theorems t1 vs t2, both %q", r1.AxiomDigest)
		}
	})
}
