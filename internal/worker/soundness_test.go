package worker

import (
	"bufio"
	"context"
	"encoding/json"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

type workerCheckResp struct {
	Op            string `json:"op"`
	ReqID         int    `json:"req_id"`
	OK            bool   `json:"ok"`
	Cancelled     bool   `json:"cancelled"`
	TheoremsTotal int    `json:"theorems_total"`
	TheoremHits   int    `json:"theorem_hits"`
	TheoremMisses int    `json:"theorem_misses"`
	StoredProofs  []struct {
		Key     string `json:"key"`
		Payload string `json:"payload"`
	} `json:"stored_proofs"`
	Diags []struct {
		Severity string `json:"severity"`
		Message  string `json:"message"`
	} `json:"diags"`
}

func runWorkerCheckWithProofCache(
	t *testing.T,
	ctx context.Context,
	binPath string,
	tc toolchain.Toolchain,
	proofs map[string]string,
	semOpts []map[string]any,
	content string,
) workerCheckResp {
	t.Helper()
	if semOpts == nil {
		semOpts = []map[string]any{}
	}
	outR, outW, err := os.Pipe()
	if err != nil {
		t.Fatal(err)
	}
	defer outR.Close()

	cmd := exec.CommandContext(ctx, binPath, "--sysroot", tc.Sysroot.String(), "--out-fd", "3", "--proof-cache-rpc")
	cmd.Env = toolchain.StripUnsafeToolchainEnv(nil, toolchain.SanitizeClientEnv(os.Environ(), nil, nil))
	cmd.ExtraFiles = []*os.File{outW}
	stdin, err := cmd.StdinPipe()
	if err != nil {
		outW.Close()
		t.Fatal(err)
	}
	var stderr strings.Builder
	cmd.Stderr = &stderr
	if err := cmd.Start(); err != nil {
		outW.Close()
		t.Fatalf("start worker: %v", err)
	}
	_ = outW.Close()

	var writeMu sync.Mutex
	sendJSON := func(v any) {
		b, mErr := json.Marshal(v)
		if mErr != nil {
			t.Fatalf("marshal frame: %v", mErr)
		}
		writeMu.Lock()
		defer writeMu.Unlock()
		if _, wErr := stdin.Write(append(b, '\n')); wErr != nil {
			t.Fatalf("write frame: %v", wErr)
		}
	}

	sendJSON(map[string]any{
		"op":                  "init",
		"toolchain_digest":    tc.Digest.Hex(),
		"external_env_digest": "test-ext",
		"is_module":           false,
		"prelude":             false,
		"imports":             []any{},
		"local_arts":          []any{},
		"semantic_opts":       semOpts,
	})

	scanner := bufio.NewScanner(outR)
	scanner.Buffer(make([]byte, 64*1024), 8*1024*1024)

	var resp workerCheckResp
	gotCheck := false
	for scanner.Scan() {
		line := scanner.Bytes()
		var hdr struct {
			Op      string `json:"op"`
			OK      bool   `json:"ok"`
			Fatal   string `json:"fatal_err"`
			ID      int    `json:"id"`
			Key     string `json:"key"`
		}
		if err := json.Unmarshal(line, &hdr); err != nil {
			t.Fatalf("decode worker frame %q: %v", string(line), err)
		}
		switch hdr.Op {
		case "init_ack":
			if !hdr.OK {
				t.Fatalf("worker init failed: %s (stderr: %s)", hdr.Fatal, stderr.String())
			}
			sendJSON(map[string]any{
				"op":            "check",
				"req_id":        1,
				"module":        "TestMod",
				"file_name":     "TestMod.lean",
				"content":       content,
				"local_modules": []string{},
			})
		case "proof_get":
			payload, found := proofs[hdr.Key]
			sendJSON(map[string]any{
				"op":      "proof_get_resp",
				"id":      hdr.ID,
				"found":   found,
				"payload": payload,
			})
		case "check_resp":
			if err := json.Unmarshal(line, &resp); err != nil {
				t.Fatalf("decode check_resp: %v", err)
			}
			gotCheck = true
			sendJSON(map[string]any{"op": "shutdown"})
		}
	}
	_ = stdin.Close()
	if err := cmd.Wait(); err != nil {
		t.Fatalf("worker wait: %v (stderr: %s)", err, stderr.String())
	}
	if !gotCheck {
		t.Fatalf("worker exited without check_resp (stderr: %s)", stderr.String())
	}
	for _, sp := range resp.StoredProofs {
		proofs[sp.Key] = sp.Payload
	}
	return resp
}

func TestWorkerProofCacheSoundnessWithLean(t *testing.T) {
	if testing.Short() {
		t.Skip("skipping live Lean worker soundness tests in -short mode")
	}
	projDir := t.TempDir()
	const tcID = "leanprover/lean4:v4.36.0"
	if err := os.WriteFile(filepath.Join(projDir, "lean-toolchain"), []byte(tcID+"\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 3*time.Minute)
	defer cancel()
	tc, err := toolchain.Resolve(ctx, projDir, toolchain.ResolveOptions{})
	if err != nil {
		skipWithoutLean(t, "skipping live Lean worker soundness test: %s not available: %v", tcID, err)
	}
	binPath, err := EnsureWorkerBinary(ctx, t.TempDir(), tc)
	if err != nil {
		t.Fatalf("EnsureWorkerBinary: %v", err)
	}

	t.Run("unattributed_rfl_to_by_rfl_invalidates_downstream", func(t *testing.T) {
		proofs := make(map[string]string)
		v1 := strings.Join([]string{
			"def f (x : Nat) : Nat := x + 1",
			"theorem h (x : Nat) : f x = x + 1 := rfl",
			"theorem useH (x : Nat) : f x = x + 1 := by dsimp [h]",
			"",
		}, "\n")
		r1 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, proofs, nil, v1)
		if !r1.OK || len(proofs) == 0 {
			t.Fatalf("v1 should pass and store proofs, ok=%v stored=%d diags=%+v", r1.OK, len(proofs), r1.Diags)
		}
		v2 := strings.Join([]string{
			"def f (x : Nat) : Nat := x + 1",
			"theorem h (x : Nat) : f x = x + 1 := by rfl",
			"theorem useH (x : Nat) : f x = x + 1 := by dsimp [h]",
			"",
		}, "\n")
		r2 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, proofs, nil, v2)
		if r2.OK {
			t.Fatalf("v2 must fail when unattributed rfl becomes by rfl, got ok=true hits=%d", r2.TheoremHits)
		}
	})

	t.Run("tactic_erased_plain_value_decl_invalidates_cached_theorem", func(t *testing.T) {
		proofs := make(map[string]string)
		v1 := strings.Join([]string{
			"def anchor : Nat := 0",
			"def cfg : Nat := 1",
			"theorem useCfg : True := by",
			"  have : cfg = 1 := rfl",
			"  trivial",
			"",
		}, "\n")
		r1 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, proofs, nil, v1)
		if !r1.OK || len(proofs) == 0 {
			t.Fatalf("v1 should pass and store proofs, ok=%v stored=%d diags=%+v", r1.OK, len(proofs), r1.Diags)
		}
		v2 := strings.Join([]string{
			"def anchor : Nat := 0",
			"def cfg : Nat := 2",
			"theorem useCfg : True := by",
			"  have : cfg = 1 := rfl",
			"  trivial",
			"",
		}, "\n")
		r2 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, proofs, nil, v2)
		if r2.OK {
			t.Fatalf("v2 must fail when tactic-erased plainValueDecl cfg changes, got ok=true hits=%d", r2.TheoremHits)
		}
	})

	t.Run("guard_msgs_print_disables_stub_replay", func(t *testing.T) {
		proofs := make(map[string]string)
		v1 := strings.Join([]string{
			"def anchor : Nat := 0",
			"theorem simple : True := True.intro",
			"/--",
			"info: theorem simple : True :=",
			"sorry",
			"-/",
			"#guard_msgs in",
			"#print simple",
			"def tailEdit := 1",
			"",
		}, "\n")
		r1 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, proofs, nil, v1)
		if r1.OK {
			t.Fatalf("v1 must fail because #print simple outputs True.intro, not sorry")
		}
		v2 := strings.Replace(v1, "def tailEdit := 1", "def tailEdit := 2", 1)
		r2 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, proofs, nil, v2)
		if r2.OK || r2.TheoremHits != 0 {
			t.Fatalf("v2 must still fail with zero stub hits, got ok=%v hits=%d", r2.OK, r2.TheoremHits)
		}
	})

	t.Run("backward_dsimp_useDefEqAttr_false_gates_stubbing", func(t *testing.T) {
		proofs := make(map[string]string)
		v1 := strings.Join([]string{
			"def anchor : Nat := 0",
			"theorem eq1 : 1 + 1 = 2 := by exact Eq.refl 2",
			"theorem useEq1 : 1 + 1 = 2 := by dsimp [eq1]",
			"def tail := 1",
			"",
		}, "\n")
		opts := []map[string]any{
			{"name": "backward.dsimp.useDefEqAttr", "value": false},
		}
		r1 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, proofs, opts, v1)
		if !r1.OK {
			t.Fatalf("v1 with -Dbackward.dsimp.useDefEqAttr=false should pass, diags=%+v", r1.Diags)
		}
		v2 := strings.Replace(v1, "def tail := 1", "def tail := 2", 1)
		r2 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, proofs, opts, v2)
		if !r2.OK || r2.TheoremHits != 0 {
			t.Fatalf("v2 with -Dbackward.dsimp.useDefEqAttr=false must pass without stubbing, got ok=%v hits=%d diags=%+v", r2.OK, r2.TheoremHits, r2.Diags)
		}

		proofs2 := make(map[string]string)
		v1Inline := strings.Join([]string{
			"def anchor : Nat := 0",
			"theorem eq1 : 1 + 1 = 2 := by exact Eq.refl 2",
			"set_option backward.dsimp.useDefEqAttr false",
			"theorem useEq1 : 1 + 1 = 2 := by dsimp [eq1]",
			"def tail := 1",
			"",
		}, "\n")
		r1i := runWorkerCheckWithProofCache(t, ctx, binPath, tc, proofs2, nil, v1Inline)
		if !r1i.OK {
			t.Fatalf("v1Inline should pass, diags=%+v", r1i.Diags)
		}
		v2Inline := strings.Replace(v1Inline, "def tail := 1", "def tail := 2", 1)
		r2i := runWorkerCheckWithProofCache(t, ctx, binPath, tc, proofs2, nil, v2Inline)
		if !r2i.OK || r2i.TheoremHits != 0 {
			t.Fatalf("v2Inline must pass without stubbing, got ok=%v hits=%d diags=%+v", r2i.OK, r2i.TheoremHits, r2i.Diags)
		}
	})

	t.Run("mutual_cycle_does_not_poison_merkle_memo", func(t *testing.T) {
		proofs := make(map[string]string)
		v1 := strings.Join([]string{
			"def anchor : Nat := 0",
			"mutual",
			"  def mA : Nat → Nat",
			"    | 0 => 1",
			"    | n + 1 => mB n",
			"  def mB : Nat → Nat",
			"    | 0 => 0",
			"    | n + 1 => mA n",
			"end",
			"theorem tA : True := by",
			"  have _ := mA 0",
			"  trivial",
			"theorem tB : mB 1 = 1 := rfl",
			"",
		}, "\n")
		r1 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, proofs, nil, v1)
		if !r1.OK || len(proofs) < 2 {
			t.Fatalf("v1 should pass and store both theorems, ok=%v stored=%d diags=%+v", r1.OK, len(proofs), r1.Diags)
		}
		v2 := strings.Replace(v1, "| 0 => 1", "| 0 => 2", 1)
		r2 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, proofs, nil, v2)
		if r2.OK {
			t.Fatalf("v2 must fail because mB 1 = mA 0 = 2 != 1, got ok=true hits=%d", r2.TheoremHits)
		}
	})

	t.Run("stdin_eof_triggers_active_cancels", func(t *testing.T) {
		outR, outW, err := os.Pipe()
		if err != nil {
			t.Fatal(err)
		}
		defer outR.Close()

		cmd := exec.CommandContext(ctx, binPath, "--sysroot", tc.Sysroot.String(), "--out-fd", "3")
		cmd.Env = toolchain.StripUnsafeToolchainEnv(nil, toolchain.SanitizeClientEnv(os.Environ(), nil, nil))
		cmd.ExtraFiles = []*os.File{outW}
		stdin, err := cmd.StdinPipe()
		if err != nil {
			outW.Close()
			t.Fatal(err)
		}
		if err := cmd.Start(); err != nil {
			outW.Close()
			t.Fatalf("start worker: %v", err)
		}
		_ = outW.Close()

		initMsg := `{"op":"init","is_module":false,"prelude":false,"imports":[],"local_arts":[],"semantic_opts":[]}` + "\n"
		if _, err := io.WriteString(stdin, initMsg); err != nil {
			t.Fatal(err)
		}
		scanner := bufio.NewScanner(outR)
		if !scanner.Scan() {
			t.Fatal("missing init_ack")
		}

		slowSrc := strings.Join([]string{
			"set_option maxRecDepth 10000000",
			"set_option maxHeartbeats 0",
			"def spin : Nat → Nat",
			"  | 0 => 0",
			"  | n + 1 => spin n + spin n",
			"theorem slow : spin 40 = 0 := by decide",
			"",
		}, "\n")
		checkPayload, err := json.Marshal(map[string]any{
			"op":            "check",
			"req_id":        1,
			"module":        "SlowMod",
			"file_name":     "SlowMod.lean",
			"content":       slowSrc,
			"local_modules": []string{},
		})
		if err != nil {
			t.Fatal(err)
		}
		if _, err := stdin.Write(append(checkPayload, '\n')); err != nil {
			t.Fatal(err)
		}
		time.Sleep(150 * time.Millisecond)
		startClose := time.Now()
		_ = stdin.Close()

		done := make(chan error, 1)
		go func() {
			for scanner.Scan() {
			}
			done <- cmd.Wait()
		}()
		select {
		case err := <-done:
			if err != nil {
				t.Fatalf("worker exited with error on stdin EOF: %v", err)
			}
			if elapsed := time.Since(startClose); elapsed > 10*time.Second {
				t.Fatalf("worker took too long (%v) to cancel on stdin EOF", elapsed)
			}
		case <-time.After(15 * time.Second):
			_ = cmd.Process.Kill()
			t.Fatal("worker did not cancel in-flight check on stdin EOF")
		}
	})
}
