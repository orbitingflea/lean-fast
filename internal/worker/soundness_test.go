package worker

import (
	"bufio"
	"context"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

type workerCheckResp struct {
	Op                   string   `json:"op"`
	ReqID                int      `json:"req_id"`
	OK                   bool     `json:"ok"`
	Cancelled            bool     `json:"cancelled"`
	TheoremsTotal        int      `json:"theorems_total"`
	TheoremHits          int      `json:"theorem_hits"`
	ModuleAutomationHash string   `json:"module_automation_hash"`
	AxiomDigest          string   `json:"axiom_digest"`
	OleanParts           []string `json:"olean_parts"`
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
	initFrame := map[string]any{
		"op":                  "init",
		"toolchain_digest":    tc.Digest.Hex(),
		"external_env_digest": "test-ext",
		"is_module":           false,
		"prelude":             false,
		"imports":             []any{},
		"local_arts":          []any{},
		"semantic_opts":       semOpts,
	}
	checkFrame := map[string]any{
		"op":            "check",
		"req_id":        1,
		"module":        "TestMod",
		"file_name":     "TestMod.lean",
		"content":       content,
		"local_modules": []string{},
	}
	return runWorkerCheckFrames(t, ctx, binPath, tc, proofs, initFrame, checkFrame)
}

func runWorkerCheckFrames(
	t *testing.T,
	ctx context.Context,
	binPath string,
	tc toolchain.Toolchain,
	proofs map[string]string,
	initFrame map[string]any,
	checkFrame map[string]any,
	extraEnv ...string,
) workerCheckResp {
	t.Helper()
	outR, outW, err := os.Pipe()
	if err != nil {
		t.Fatal(err)
	}
	defer outR.Close()

	cmd := exec.CommandContext(ctx, binPath, "--sysroot", tc.Sysroot.String(), "--out-fd", "3", "--proof-cache-rpc")
	cmd.Env = append(toolchain.StripUnsafeToolchainEnv(os.Environ(), nil), extraEnv...)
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

	sendJSON(initFrame)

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
			sendJSON(checkFrame)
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

	const plusOne = "def Nat.plusOne (n : Nat) := n + 1\n"
	const countProof = "theorem useDot (n : Count) : n + 1 > n := by\n  change n.plusOne > n\n  exact Nat.lt_succ_self n\n"
	const alias = plusOne + "abbrev Count := Nat\n"
	const opened = alias + "def Foo.other := 5\nopen Foo\n"
	const competing = opened + "def Bar.other := 5\nopen Bar\ndef Foo.Count.plusOne (n : Count) := n + 2\n"
	const optional = alias + "axiom counter (α : Type := Count) : α\n"
	const aliasOptional = alias + "abbrev CounterFn := optParam Unit () → Count\naxiom counter : CounterFn\n"
	const overloadBase = "def A.Nat.pick : Nat := 1\nopen A B\n"
	const hierarchy = "structure Base where\n  x : Nat\nstructure Mid extends Base\nstructure Child extends Mid\n" +
		"def Base.plusOne (b : Base) := b.x + 1\n"
	const overloadedRecv = "def A.x : Nat := 0\ndef B.x : Bool := true\ndef Nat.pick (n : Nat) : Nat := n\nopen A B\n"
	const overloadedChain = "structure S1 where\n  v : Nat\nstructure S2 where\n  v : Bool\n" +
		"def S1.a (s : S1) : Nat := s.v\ndef S2.a (s : S2) : Bool := s.v\n" +
		"def Nat.b (n : Nat) : Nat := n\n" +
		"def A.x : S1 := ⟨0⟩\ndef B.x : S2 := ⟨true⟩\nopen A B\n"
	const overloadedGenericChain = "structure Box (α : Type) where\n  val : α\n" +
		"def Nat.pick (n : Nat) : Nat := n\n" +
		"def A.x : Box Nat := ⟨0⟩\ndef B.x : Box Bool := ⟨true⟩\nopen A B\n"
	const outParamRecv = hierarchy +
		"class HasVal (β : outParam Type) where\n  val : β\n" +
		"instance : HasVal Child where\n  val := { x := 1 }\n" +
		"def getVal {β : Type} [HasVal β] : β := HasVal.val\n"
	const localOutParamRecv = hierarchy +
		"class HasVal (β : outParam Type) where\n  val : β\n" +
		"def getVal {β : Type} [HasVal β] : β := HasVal.val\n"
	for _, test := range []struct {
		name, before, after, proof string
	}{
		{"method_body", plusOne, "def Nat.plusOne (n : Nat) := n + 2\n",
			"theorem useDot (n : Nat) : n + 1 > n := by\n  change n.plusOne > n\n  exact Nat.lt_succ_self n\n"},
		{"alias_shadow", alias, alias + "def Count.plusOne (n : Count) := n + 2\n", countProof},
		{"open_shadow", opened, opened + "def Foo.Count.plusOne (n : Count) := n + 2\n", countProof},
		{"removed_competing_method", competing + "def Bar.Count.plusOne (n : Count) := n + 3\n", competing, countProof},
		{"optional_arg_shadow", optional, optional + "def Count.plusOne (n : Count) := n + 2\n",
			"theorem useDot : counter + 1 > counter := by\n  change counter.plusOne > counter\n  exact Nat.lt_succ_self counter\n"},
		{"alias_optional_arg_shadow", aliasOptional, aliasOptional + "def Count.plusOne (n : Count) := n + 2\n",
			"theorem useDot : counter () + 1 > counter () := by\n  change counter.plusOne > counter ()\n  exact Nat.lt_succ_self (counter ())\n"},
		{"competing_overload_type_change",
			"def B.Nat.pick : Bool := true\n" + overloadBase,
			"def B.Nat.pick : Nat := 2\n" + overloadBase,
			"theorem useDot : True := by\n  have : (.pick : Nat) = 1 := rfl\n  trivial\n"},
		{"parent_shadow", hierarchy, hierarchy + "def Mid.plusOne (b : Mid) := b.x + 2\n",
			"theorem useDot (b : Child) : b.x + 1 > b.x := by\n  change b.plusOne > b.x\n  exact Nat.lt_succ_self b.x\n"},
		{"expected_type_shadow", alias, alias + "def Count.zero : Count := 2\n",
			"theorem useDot : True := by\n  have : (.zero : Count) = 0 := rfl\n  trivial\n"},
		{"overloaded_receiver_dot_shadow", overloadedRecv, overloadedRecv + "def Bool.pick (b : Bool) : Nat := 0\n",
			"theorem useDot : True := by\n  have : x.pick = 0 := rfl\n  trivial\n"},
		{"overloaded_receiver_pipe_dot_shadow", overloadedRecv, overloadedRecv + "def Bool.pick (b : Bool) : Nat := 0\n",
			"theorem useDot : True := by\n  have : (x |>.pick) = 0 := rfl\n  trivial\n"},
		{"overloaded_chained_dot_shadow", overloadedChain, overloadedChain + "def Bool.b (b : Bool) : Nat := 0\n",
			"theorem useDot : True := by\n  have : x.a.b = 0 := rfl\n  trivial\n"},
		{"overloaded_chained_pipe_dot_shadow", overloadedChain, overloadedChain + "def Bool.b (b : Bool) : Nat := 0\n",
			"theorem useDot : True := by\n  have : (x |>.a |>.b) = 0 := rfl\n  trivial\n"},
		{"overloaded_generic_chained_dot_shadow", overloadedGenericChain, overloadedGenericChain + "def Bool.pick (b : Bool) : Nat := 0\n",
			"theorem useDot : True := by\n  have : x.val.pick = 0 := rfl\n  trivial\n"},
		{"overloaded_generic_chained_pipe_dot_shadow", overloadedGenericChain, overloadedGenericChain + "def Bool.pick (b : Bool) : Nat := 0\n",
			"theorem useDot : True := by\n  have : (x |>.val |>.pick) = 0 := rfl\n  trivial\n"},
		{"outparam_instance_receiver_dot_shadow", outParamRecv, outParamRecv + "def Mid.plusOne (b : Mid) := b.x + 2\n",
			"theorem useDot : getVal.x + 1 > getVal.x := by\n  change getVal.plusOne > getVal.x\n  exact Nat.lt_succ_self getVal.x\n"},
		{"local_outparam_instance_receiver_dot_shadow", localOutParamRecv, localOutParamRecv + "def Mid.plusOne (b : Mid) := b.x + 2\n",
			"theorem useDot [HasVal Child] : getVal.x + 1 > getVal.x := by\n  change getVal.plusOne > getVal.x\n  exact Nat.lt_succ_self getVal.x\n"},
		{"guard_expr_plain_def",
			"def cfg : Nat := 1\n",
			"def cfg : Nat := 2\n",
			"theorem useGuard : True := by\n  guard_expr cfg =~ 1\n  trivial\n"},
		{"guard_expr_dot_notation",
			plusOne,
			"def Nat.plusOne (n : Nat) := n + 2\n",
			"theorem useGuard (n : Nat) : True := by\n  guard_expr n.plusOne =~ n + 1\n  trivial\n"},
		{"guard_expr_synthesized_inhabited_instance",
			"structure Box where\n  val : Nat\ndef helper : Nat := 1\ninstance : Inhabited Box := ⟨⟨helper⟩⟩\n",
			"structure Box where\n  val : Nat\ndef helper : Nat := 2\ninstance : Inhabited Box := ⟨⟨helper⟩⟩\n",
			"theorem useGuard : True := by\n  guard_expr (default : Box).val =~ 1\n  trivial\n"},
		{"guard_expr_synthesized_ofnat_instance",
			"structure Box where\n  val : Nat\ndef helper : Nat := 1\ninstance : OfNat Box 0 := ⟨⟨helper⟩⟩\n",
			"structure Box where\n  val : Nat\ndef helper : Nat := 2\ninstance : OfNat Box 0 := ⟨⟨helper⟩⟩\n",
			"theorem useGuard : True := by\n  guard_expr (0 : Box).val =~ 1\n  trivial\n"},
		{"guard_expr_synthesized_coe_instance",
			"structure Box where\n  val : Nat\ndef helper : Nat := 1\ninstance : Coe Nat Box := ⟨fun n => ⟨n + helper⟩⟩\n",
			"structure Box where\n  val : Nat\ndef helper : Nat := 2\ninstance : Coe Nat Box := ⟨fun n => ⟨n + helper⟩⟩\n",
			"theorem useGuard : True := by\n  guard_expr ((0 : Nat) : Box).val =~ 1\n  trivial\n"},
		{"guard_expr_synthesized_hadd_instance",
			"structure Box where\n  val : Nat\ndef helper : Nat := 1\ninstance : HAdd Box Nat Box := ⟨fun b n => ⟨b.val + n + helper⟩⟩\n",
			"structure Box where\n  val : Nat\ndef helper : Nat := 2\ninstance : HAdd Box Nat Box := ⟨fun b n => ⟨b.val + n + helper⟩⟩\n",
			"theorem useGuard : True := by\n  guard_expr (Box.mk 0 + 0).val =~ 1\n  trivial\n"},
		{"abbrev_instance_override",
			"abbrev Key := Bool\nclass Foo (α : Type) where x : Nat\ninstance instBase : Foo Nat := ⟨0⟩\ninstance instOverride : Foo Key := ⟨1⟩\n",
			"abbrev Key := Nat\nclass Foo (α : Type) where x : Nat\ninstance instBase : Foo Nat := ⟨0⟩\ninstance instOverride : Foo Key := ⟨1⟩\n",
			"theorem useInst : (0 : Nat) = 0 := by\n  have h : Foo.x Nat = 0 := rfl\n  exact h\n"},
		{"abbrev_simp_theorem",
			"abbrev K := Bool\nopaque wrap (α : Type) (x : α) : α := x\naxiom wrap_eq (α : Type) (x : α) : wrap α x = x\n@[simp] theorem simp_wrap (x : K) : wrap K x = x := wrap_eq K x\n",
			"abbrev K := Nat\nopaque wrap (α : Type) (x : α) : α := x\naxiom wrap_eq (α : Type) (x : α) : wrap α x = x\n@[simp] theorem simp_wrap (x : K) : wrap K x = x := wrap_eq K x\n",
			"theorem useSimp (h : wrap Nat 0 = 1) : wrap Nat (0 + 0) = 1 := by\n  simp\n  exact h\n"},
		{"abbrev_attribute_simp",
			"abbrev K := Bool\nopaque wrap (α : Type) (x : α) : α := x\naxiom wrap_eq (α : Type) (x : α) : wrap α x = x\ntheorem simp_wrap (x : K) : wrap K x = x := wrap_eq K x\nattribute [simp] simp_wrap\n",
			"abbrev K := Nat\nopaque wrap (α : Type) (x : α) : α := x\naxiom wrap_eq (α : Type) (x : α) : wrap α x = x\ntheorem simp_wrap (x : K) : wrap K x = x := wrap_eq K x\nattribute [simp] simp_wrap\n",
			"theorem useAttrSimp (h : wrap Nat 0 = 1) : wrap Nat (0 + 0) = 1 := by\n  simp\n  exact h\n"},
		{"multi_target_attribute_ext",
			"abbrev K := Bool\nstructure S where\n  a : Nat\n@[ext] structure Box (α : Type) where\n  val : α\naxiom my_ext (x y : Box K) : x = y\nattribute [ext (iff := false)] S my_ext\n",
			"abbrev K := Nat\nstructure S where\n  a : Nat\n@[ext] structure Box (α : Type) where\n  val : α\naxiom my_ext (x y : Box K) : x = y\nattribute [ext (iff := false)] S my_ext\n",
			"theorem useExt (x y : Box Nat) (h : x.val = y.val) : x = y := by\n  ext\n  exact h\n"},
		{"macro_multi_target_attribute_ext",
			"abbrev K := Bool\nstructure S where\n  a : Nat\n@[ext] structure Box (α : Type) where\n  val : α\naxiom my_ext (x y : Box K) : x = y\nmacro \"mark_ext\" s:ident t:ident : command => `(attribute [ext (iff := false)] $s $t)\nmark_ext S my_ext\n",
			"abbrev K := Nat\nstructure S where\n  a : Nat\n@[ext] structure Box (α : Type) where\n  val : α\naxiom my_ext (x y : Box K) : x = y\nmacro \"mark_ext\" s:ident t:ident : command => `(attribute [ext (iff := false)] $s $t)\nmark_ext S my_ext\n",
			"theorem useExt (x y : Box Nat) (h : x.val = y.val) : x = y := by\n  ext\n  exact h\n"},
		{"zero_arg_macro_attribute_ext",
			"macro \"mark_my_ext\" : command => do\n  let s := Lean.mkIdent `S\n  let t := Lean.mkIdent `my_ext\n  `(attribute [ext (iff := false)] $s $t)\nabbrev K := Bool\nstructure S where\n  a : Nat\n@[ext] structure Box (α : Type) where\n  val : α\naxiom my_ext (x y : Box K) : x = y\nmark_my_ext\n",
			"macro \"mark_my_ext\" : command => do\n  let s := Lean.mkIdent `S\n  let t := Lean.mkIdent `my_ext\n  `(attribute [ext (iff := false)] $s $t)\nabbrev K := Nat\nstructure S where\n  a : Nat\n@[ext] structure Box (α : Type) where\n  val : α\naxiom my_ext (x y : Box K) : x = y\nmark_my_ext\n",
			"theorem useExt (x y : Box Nat) (h : x.val = y.val) : x = y := by\n  ext\n  exact h\n"},
		{"mutual_underscore_named_simp_theorem",
			"abbrev K := Bool\nopaque wrap (α : Type) (x : α) : α := x\naxiom wrap_eq (α : Type) (x : α) : wrap α x = x\nmutual\n  theorem t : True := trivial\n  @[simp] theorem t._rule (x : K) : wrap K x = x := wrap_eq K x\nend\n",
			"abbrev K := Nat\nopaque wrap (α : Type) (x : α) : α := x\naxiom wrap_eq (α : Type) (x : α) : wrap α x = x\nmutual\n  theorem t : True := trivial\n  @[simp] theorem t._rule (x : K) : wrap K x = x := wrap_eq K x\nend\n",
			"theorem useSimp (h : wrap Nat 0 = 1) : wrap Nat (0 + 0) = 1 := by\n  simp\n  exact h\n"},
	} {
		t.Run(test.name, func(t *testing.T) {
			proofs := make(map[string]string)
			check := func(src string) workerCheckResp {
				return runWorkerCheckWithProofCache(t, ctx, binPath, tc, proofs, nil, src+test.proof)
			}
			if r := check(test.before); !r.OK || len(proofs) == 0 {
				t.Fatalf("expected a stored proof, got %+v", r.Diags)
			}
			if r := check(test.before + "def Other.plusOne (n : Nat) := n + 3\n"); !r.OK || r.TheoremHits != r.TheoremsTotal {
				t.Fatalf("expected all %d theorem(s) to hit cache after unrelated edit, got hits=%d diags=%+v", r.TheoremsTotal, r.TheoremHits, r.Diags)
			}
			if r := check(test.after); r.OK || r.TheoremHits != 0 {
				t.Fatalf("expected proof to fail, got ok=%v hits=%d", r.OK, r.TheoremHits)
			}
		})
	}

	t.Run("abbrev_simp_proof_only_edit_preserves_downstream_hit", func(t *testing.T) {
		proofs := make(map[string]string)
		mkSrc := func(proofBody string) string {
			return strings.Join([]string{
				"abbrev K := Bool",
				"opaque wrap (α : Type) (x : α) : α := x",
				"axiom wrap_eq (α : Type) (x : α) : wrap α x = x",
				"@[simp] theorem simp_wrap (x : K) : wrap K x = x := " + proofBody,
				"theorem useSimp (h : wrap Nat 0 = 1) : wrap Nat (0 + 0) = 1 := by",
				"  simp",
				"  exact h",
				"",
			}, "\n")
		}
		r1 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, proofs, nil, mkSrc("wrap_eq K x"))
		if !r1.OK || r1.TheoremsTotal != 2 || len(proofs) < 2 {
			t.Fatalf("v1 should pass and store 2 proofs, ok=%v total=%d stored=%d diags=%+v", r1.OK, r1.TheoremsTotal, len(proofs), r1.Diags)
		}
		r2 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, proofs, nil, mkSrc("by exact wrap_eq K x"))
		if !r2.OK || r2.TheoremHits != 1 {
			t.Fatalf("proof-only edit of @[simp] theorem should preserve downstream hit, ok=%v hits=%d diags=%+v", r2.OK, r2.TheoremHits, r2.Diags)
		}
	})

	t.Run("plain_theorem_def_edit_preserves_unrelated_downstream_hits", func(t *testing.T) {
		proofs := make(map[string]string)
		mkSrc := func(body string) string {
			return strings.Join([]string{
				"def helper (n : Nat) : Nat := " + body,
				"theorem t1 : helper 0 = 1 := by",
				"  unfold helper",
				"  rfl",
				"theorem t2 : 2 + 2 = 4 := by rfl",
				"theorem t3 : 3 + 3 = 6 := by rfl",
				"theorem t4 : 4 + 4 = 8 := by rfl",
				"",
			}, "\n")
		}
		r1 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, proofs, nil, mkSrc("n + 1"))
		if !r1.OK || r1.TheoremsTotal != 4 || len(proofs) < 4 {
			t.Fatalf("v1 should pass and store 4 proofs, ok=%v total=%d stored=%d diags=%+v", r1.OK, r1.TheoremsTotal, len(proofs), r1.Diags)
		}
		r2 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, proofs, nil, mkSrc("1 + n"))
		if !r2.OK || r2.TheoremHits != 3 {
			t.Fatalf("editing def used only in plain non-rfl theorem should preserve 3 downstream hits, ok=%v hits=%d diags=%+v", r2.OK, r2.TheoremHits, r2.Diags)
		}
		if r1.ModuleAutomationHash != r2.ModuleAutomationHash {
			t.Fatalf("plain non-rfl theorem edit should not change module_automation_hash (%s != %s)", r1.ModuleAutomationHash, r2.ModuleAutomationHash)
		}
	})

	t.Run("structure_local_binder_does_not_alias_global_def", func(t *testing.T) {
		proofs := make(map[string]string)
		mkSrc := func(val string) string {
			return strings.Join([]string{
				"def n : Nat := " + val,
				"structure S (n : Nat) where",
				"  v : Fin n",
				"theorem unrelated : 1 + 1 = 2 := rfl",
				"",
			}, "\n")
		}
		r1 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, proofs, nil, mkSrc("1"))
		if !r1.OK || r1.TheoremsTotal != 1 || len(proofs) == 0 {
			t.Fatalf("v1 should pass and store proof, ok=%v total=%d stored=%d diags=%+v", r1.OK, r1.TheoremsTotal, len(proofs), r1.Diags)
		}
		r2 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, proofs, nil, mkSrc("2"))
		if !r2.OK || r2.TheoremHits != 1 {
			t.Fatalf("editing unrelated global def shadowed by structure binder must preserve hit, ok=%v hits=%d diags=%+v", r2.OK, r2.TheoremHits, r2.Diags)
		}
	})

	t.Run("dense_mutual_clique_does_not_stall_worker", func(t *testing.T) {
		proofs := make(map[string]string)
		src := strings.Join([]string{
			"mutual",
			"  unsafe def c0 : Nat → Nat | 0 => 0 | n + 1 => c1 n + c2 n + c3 n + c4 n + c5 n + c6 n + c7 n + c8 n + c9 n + c10 n",
			"  unsafe def c1 : Nat → Nat | 0 => 0 | n + 1 => c0 n + c2 n + c3 n + c4 n + c5 n + c6 n + c7 n + c8 n + c9 n + c10 n",
			"  unsafe def c2 : Nat → Nat | 0 => 0 | n + 1 => c0 n + c1 n + c3 n + c4 n + c5 n + c6 n + c7 n + c8 n + c9 n + c10 n",
			"  unsafe def c3 : Nat → Nat | 0 => 0 | n + 1 => c0 n + c1 n + c2 n + c4 n + c5 n + c6 n + c7 n + c8 n + c9 n + c10 n",
			"  unsafe def c4 : Nat → Nat | 0 => 0 | n + 1 => c0 n + c1 n + c2 n + c3 n + c5 n + c6 n + c7 n + c8 n + c9 n + c10 n",
			"  unsafe def c5 : Nat → Nat | 0 => 0 | n + 1 => c0 n + c1 n + c2 n + c3 n + c4 n + c6 n + c7 n + c8 n + c9 n + c10 n",
			"  unsafe def c6 : Nat → Nat | 0 => 0 | n + 1 => c0 n + c1 n + c2 n + c3 n + c4 n + c5 n + c7 n + c8 n + c9 n + c10 n",
			"  unsafe def c7 : Nat → Nat | 0 => 0 | n + 1 => c0 n + c1 n + c2 n + c3 n + c4 n + c5 n + c6 n + c8 n + c9 n + c10 n",
			"  unsafe def c8 : Nat → Nat | 0 => 0 | n + 1 => c0 n + c1 n + c2 n + c3 n + c4 n + c5 n + c6 n + c7 n + c9 n + c10 n",
			"  unsafe def c9 : Nat → Nat | 0 => 0 | n + 1 => c0 n + c1 n + c2 n + c3 n + c4 n + c5 n + c6 n + c7 n + c8 n + c10 n",
			"  unsafe def c10 : Nat → Nat | 0 => 0 | n + 1 => c0 n + c1 n + c2 n + c3 n + c4 n + c5 n + c6 n + c7 n + c8 n + c9 n",
			"end",
			"theorem afterClique : 1 + 1 = 2 := rfl",
			"",
		}, "\n")
		cliqueCtx, cliqueCancel := context.WithTimeout(ctx, 15*time.Second)
		defer cliqueCancel()
		r1 := runWorkerCheckWithProofCache(t, cliqueCtx, binPath, tc, proofs, nil, src)
		if !r1.OK || r1.TheoremsTotal != 1 {
			t.Fatalf("dense mutual clique should complete cleanly, ok=%v total=%d diags=%+v", r1.OK, r1.TheoremsTotal, r1.Diags)
		}
	})

	t.Run("instance_chain_reuses_merkle_memo_without_quadratic_blowup", func(t *testing.T) {
		proofs := make(map[string]string)
		var b strings.Builder
		b.WriteString("class Tag (n : Nat) where val : Nat\n")
		b.WriteString("def d0 : Nat := 1\n")
		for i := 1; i <= 80; i++ {
			fmt.Fprintf(&b, "def d%d : Nat := d%d + 1\n", i, i-1)
		}
		for i := 1; i <= 80; i++ {
			fmt.Fprintf(&b, "instance inst%d : Tag %d := ⟨d80⟩\n", i, i)
		}
		b.WriteString("theorem useChain : (Tag.val 80) = d80 := rfl\n")
		chainCtx, chainCancel := context.WithTimeout(ctx, 20*time.Second)
		defer chainCancel()
		r1 := runWorkerCheckWithProofCache(t, chainCtx, binPath, tc, proofs, nil, b.String())
		if !r1.OK || r1.TheoremsTotal != 1 {
			t.Fatalf("instance chain should complete cleanly, ok=%v total=%d diags=%+v", r1.OK, r1.TheoremsTotal, r1.Diags)
		}
	})

	t.Run("mutual_def_local_binder_does_not_alias_global_def", func(t *testing.T) {
		proofs := make(map[string]string)
		mkSrc := func(val string) string {
			return strings.Join([]string{
				"def n : Nat := " + val,
				"mutual",
				"  def evenF (n : Nat) : Bool := match n with | 0 => true | k + 1 => oddF k",
				"  def oddF (n : Nat) : Bool := match n with | 0 => false | k + 1 => evenF k",
				"end",
				"theorem unrelated : 1 + 1 = 2 := rfl",
				"",
			}, "\n")
		}
		r1 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, proofs, nil, mkSrc("1"))
		if !r1.OK || r1.TheoremsTotal != 1 || len(proofs) == 0 {
			t.Fatalf("v1 should pass and store proof, ok=%v total=%d stored=%d diags=%+v", r1.OK, r1.TheoremsTotal, len(proofs), r1.Diags)
		}
		r2 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, proofs, nil, mkSrc("2"))
		if !r2.OK || r2.TheoremHits != 1 {
			t.Fatalf("editing unrelated global def shadowed by mutual def binder must preserve hit, ok=%v hits=%d diags=%+v", r2.OK, r2.TheoremHits, r2.Diags)
		}
	})

	t.Run("named_section_does_not_alias_global_def", func(t *testing.T) {
		proofs := make(map[string]string)
		mkSrc := func(val string) string {
			return strings.Join([]string{
				"def secName : Nat := " + val,
				"section secName",
				"  theorem insideSec : 1 + 1 = 2 := rfl",
				"end secName",
				"theorem afterSec : 2 + 2 = 4 := rfl",
				"",
			}, "\n")
		}
		r1 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, proofs, nil, mkSrc("1"))
		if !r1.OK || r1.TheoremsTotal != 2 || len(proofs) < 2 {
			t.Fatalf("v1 should pass and store 2 proofs, ok=%v total=%d stored=%d diags=%+v", r1.OK, r1.TheoremsTotal, len(proofs), r1.Diags)
		}
		r2 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, proofs, nil, mkSrc("2"))
		if !r2.OK || r2.TheoremHits != 2 {
			t.Fatalf("editing unrelated def sharing a section name must preserve both hits, ok=%v hits=%d diags=%+v", r2.OK, r2.TheoremHits, r2.Diags)
		}
	})

	t.Run("non_safe_attr_decl_binder_does_not_alias_global_def", func(t *testing.T) {
		proofs := make(map[string]string)
		mkSrc := func(nVal string) string {
			return strings.Join([]string{
				"def n : Nat := " + nVal,
				"@[macro_inline] def f (n : Nat) := n",
				"theorem unrelated : 1 + 1 = 2 := rfl",
				"",
			}, "\n")
		}
		r1 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, proofs, nil, mkSrc("1"))
		if !r1.OK || r1.TheoremsTotal != 1 || len(proofs) == 0 {
			t.Fatalf("v1 should pass and store proof, ok=%v total=%d stored=%d diags=%+v", r1.OK, r1.TheoremsTotal, len(proofs), r1.Diags)
		}
		r2 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, proofs, nil, mkSrc("2"))
		if !r2.OK || r2.TheoremHits != 1 {
			t.Fatalf("editing unrelated global def shadowed by @[macro_inline] def binder must preserve hit, ok=%v hits=%d diags=%+v", r2.OK, r2.TheoremHits, r2.Diags)
		}

		implProofs := make(map[string]string)
		mkImplSrc := func(nVal, implBody string) string {
			return strings.Join([]string{
				"def n : Nat := " + nVal,
				"def impl (x : Nat) : Nat := " + implBody,
				"@[implemented_by impl] def g (n : Nat) : Nat := n",
				"theorem downstream : 2 + 2 = 4 := rfl",
				"",
			}, "\n")
		}
		ri1 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, implProofs, nil, mkImplSrc("1", "x + 1"))
		if !ri1.OK || ri1.TheoremsTotal != 1 || len(implProofs) == 0 {
			t.Fatalf("impl v1 should pass and store proof, ok=%v total=%d stored=%d diags=%+v", ri1.OK, ri1.TheoremsTotal, len(implProofs), ri1.Diags)
		}
		ri2 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, implProofs, nil, mkImplSrc("2", "x + 1"))
		if !ri2.OK || ri2.TheoremHits != 1 {
			t.Fatalf("editing unrelated global def shadowed by @[implemented_by] def binder must preserve hit, ok=%v hits=%d diags=%+v", ri2.OK, ri2.TheoremHits, ri2.Diags)
		}
		ri3 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, implProofs, nil, mkImplSrc("2", "x + 2"))
		if !ri3.OK || ri3.TheoremHits != 0 {
			t.Fatalf("editing @[implemented_by] target impl must invalidate downstream proof, ok=%v hits=%d diags=%+v", ri3.OK, ri3.TheoremHits, ri3.Diags)
		}

		specProofs := make(map[string]string)
		mkSpecSrc := func(nVal string) string {
			return strings.Join([]string{
				"def n : Nat := " + nVal,
				"@[specialize n] def h (n : Nat) := n",
				"@[deprecated (since := \"2026-01-01\")] def d (n : Nat) := n",
				"theorem specDownstream : 3 + 3 = 6 := rfl",
				"",
			}, "\n")
		}
		rs1 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, specProofs, nil, mkSpecSrc("1"))
		if !rs1.OK || rs1.TheoremsTotal != 1 || len(specProofs) == 0 {
			t.Fatalf("spec v1 should pass and store proof, ok=%v total=%d stored=%d diags=%+v", rs1.OK, rs1.TheoremsTotal, len(specProofs), rs1.Diags)
		}
		rs2 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, specProofs, nil, mkSpecSrc("2"))
		if !rs2.OK || rs2.TheoremHits != 1 {
			t.Fatalf("editing unrelated global def shadowed by @[specialize n] or @[deprecated] decl binder must preserve hit, ok=%v hits=%d diags=%+v", rs2.OK, rs2.TheoremHits, rs2.Diags)
		}
	})

	t.Run("dotted_decl_non_safe_attr_resolves_in_decl_namespace", func(t *testing.T) {
		runWithPropagator := func(proofs map[string]string, content string) workerCheckResp {
			initFrame := map[string]any{
				"op":                  "init",
				"toolchain_digest":    tc.Digest.Hex(),
				"external_env_digest": "test-ext",
				"is_module":           false,
				"prelude":             false,
				"imports":             []any{map[string]any{"module": "Lean.Meta.Tactic.Grind.PropagatorAttr"}},
				"local_arts":          []any{},
				"semantic_opts":       []any{},
			}
			checkFrame := map[string]any{
				"op":            "check",
				"req_id":        1,
				"module":        "TestMod",
				"file_name":     "TestMod.lean",
				"content":       content,
				"local_modules": []string{},
			}
			return runWorkerCheckFrames(t, ctx, binPath, tc, proofs, initFrame, checkFrame)
		}

		proofs := make(map[string]string)
		mkSrc := func(nVal, targetBody string) string {
			return strings.Join([]string{
				"import Lean.Meta.Tactic.Grind.PropagatorAttr",
				"def n : Nat := " + nVal,
				"namespace Foo",
				"def target (x : Nat) : Nat := " + targetBody,
				"end Foo",
				"@[builtin_grind_propagator ↑target] def Foo.prop : Lean.Meta.Grind.Propagator := fun n => let _ := n; pure ()",
				"theorem downstream : 2 + 2 = 4 := rfl",
				"",
			}, "\n")
		}
		r1 := runWithPropagator(proofs, mkSrc("1", "x + 1"))
		if !r1.OK || r1.TheoremsTotal != 1 || len(proofs) == 0 {
			t.Fatalf("dotted v1 should pass and store proof, ok=%v total=%d stored=%d diags=%+v", r1.OK, r1.TheoremsTotal, len(proofs), r1.Diags)
		}
		r2 := runWithPropagator(proofs, mkSrc("2", "x + 1"))
		if !r2.OK || r2.TheoremHits != 1 {
			t.Fatalf("editing unrelated global def shadowed by dotted decl binder must preserve hit, ok=%v hits=%d diags=%+v", r2.OK, r2.TheoremHits, r2.Diags)
		}
		r3 := runWithPropagator(proofs, mkSrc("2", "x + 2"))
		if !r3.OK || r3.TheoremHits != 0 {
			t.Fatalf("editing Foo.target targeted via @[builtin_grind_propagator ↑target] on Foo.prop must invalidate downstream proof, ok=%v hits=%d diags=%+v", r3.OK, r3.TheoremHits, r3.Diags)
		}

		nestedProofs := make(map[string]string)
		mkNestedSrc := func(nVal, targetBody string) string {
			return strings.Join([]string{
				"import Lean.Meta.Tactic.Grind.PropagatorAttr",
				"def n : Nat := " + nVal,
				"namespace Outer",
				"namespace Foo",
				"def target (x : Nat) : Nat := " + targetBody,
				"end Foo",
				"@[builtin_grind_propagator ↑target] def Foo.prop : Lean.Meta.Grind.Propagator := fun n => let _ := n; pure ()",
				"end Outer",
				"theorem nestedDownstream : 3 + 3 = 6 := rfl",
				"",
			}, "\n")
		}
		rn1 := runWithPropagator(nestedProofs, mkNestedSrc("1", "x + 1"))
		if !rn1.OK || rn1.TheoremsTotal != 1 || len(nestedProofs) == 0 {
			t.Fatalf("nested v1 should pass and store proof, ok=%v total=%d stored=%d diags=%+v", rn1.OK, rn1.TheoremsTotal, len(nestedProofs), rn1.Diags)
		}
		rn2 := runWithPropagator(nestedProofs, mkNestedSrc("2", "x + 1"))
		if !rn2.OK || rn2.TheoremHits != 1 {
			t.Fatalf("editing unrelated global def shadowed by nested dotted decl binder must preserve hit, ok=%v hits=%d diags=%+v", rn2.OK, rn2.TheoremHits, rn2.Diags)
		}
		rn3 := runWithPropagator(nestedProofs, mkNestedSrc("2", "x + 2"))
		if !rn3.OK || rn3.TheoremHits != 0 {
			t.Fatalf("editing Outer.Foo.target targeted via @[builtin_grind_propagator ↑target] on nested Foo.prop must invalidate downstream proof, ok=%v hits=%d diags=%+v", rn3.OK, rn3.TheoremHits, rn3.Diags)
		}

		univProofs := make(map[string]string)
		mkUnivSrc := func(nVal string) string {
			return strings.Join([]string{
				"def n : Nat := " + nVal,
				"namespace Foo",
				"def impl.{u} (x : PUnit.{u + 1}) : PUnit.{u + 1} := x",
				"end Foo",
				"@[implemented_by impl] def Foo.g.{n} (x : PUnit.{n + 1}) : PUnit.{n + 1} := x",
				"theorem univDownstream : 4 + 4 = 8 := rfl",
				"",
			}, "\n")
		}
		ru1 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, univProofs, nil, mkUnivSrc("1"))
		if !ru1.OK || ru1.TheoremsTotal != 1 || len(univProofs) == 0 {
			t.Fatalf("univ v1 should pass and store proof, ok=%v total=%d stored=%d diags=%+v", ru1.OK, ru1.TheoremsTotal, len(univProofs), ru1.Diags)
		}
		ru2 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, univProofs, nil, mkUnivSrc("2"))
		if !ru2.OK || ru2.TheoremHits != 1 {
			t.Fatalf("editing unrelated global def shadowed by dotted decl universe param must preserve hit, ok=%v hits=%d diags=%+v", ru2.OK, ru2.TheoremHits, ru2.Diags)
		}
	})

	t.Run("attribute_irreducible_after_hashed_def_invalidates_downstream", func(t *testing.T) {
		mkReducibleSrc := func(warmProof string) string {
			return strings.Join([]string{
				"def base : Nat := 1",
				"class RedTag (n : Nat) : Prop where ok : True",
				"instance : RedTag 1 := ⟨trivial⟩",
				"theorem warm : True := " + warmProof,
				"attribute [reducible] base",
				"theorem useBase : RedTag base := inferInstance",
				"",
			}, "\n")
		}
		coldWarm := mkReducibleSrc("trivial")
		touchBaseWarm := mkReducibleSrc("by\n  have : base = 1 := rfl\n  trivial")

		phase1Proofs := make(map[string]string)
		if r := runWorkerCheckWithProofCache(t, ctx, binPath, tc, phase1Proofs, nil, coldWarm); !r.OK || r.TheoremsTotal != 2 || len(phase1Proofs) < 2 {
			t.Fatalf("phase1 seed failed: ok=%v total=%d stored=%d diags=%+v", r.OK, r.TheoremsTotal, len(phase1Proofs), r.Diags)
		}
		if r := runWorkerCheckWithProofCache(t, ctx, binPath, tc, phase1Proofs, nil, touchBaseWarm); !r.OK || r.TheoremHits != 1 {
			t.Fatalf("phase1 warm populate expected 1 hit (useBase), ok=%v hits=%d diags=%+v", r.OK, r.TheoremHits, r.Diags)
		}
		if r := runWorkerCheckWithProofCache(t, ctx, binPath, tc, phase1Proofs, nil, touchBaseWarm); !r.OK || r.TheoremHits != 2 {
			t.Fatalf("phase1 replay after attribute [reducible] must reset loop memo so both theorems hit, ok=%v hits=%d diags=%+v", r.OK, r.TheoremHits, r.Diags)
		}

		phase2Proofs := make(map[string]string)
		if r := runWorkerCheckWithProofCache(t, ctx, binPath, tc, phase2Proofs, nil, touchBaseWarm); !r.OK || r.TheoremsTotal != 2 || len(phase2Proofs) < 2 {
			t.Fatalf("phase2 seed failed: ok=%v total=%d stored=%d diags=%+v", r.OK, r.TheoremsTotal, len(phase2Proofs), r.Diags)
		}
		if r := runWorkerCheckWithProofCache(t, ctx, binPath, tc, phase2Proofs, nil, coldWarm); !r.OK || r.TheoremHits != 1 {
			t.Fatalf("phase2 store after attribute [reducible] must reset phase2 memo so useBase hits, ok=%v hits=%d diags=%+v", r.OK, r.TheoremHits, r.Diags)
		}

		irredProofs := make(map[string]string)
		mkIrredSrc := func(attrLine string) string {
			return strings.Join([]string{
				"def base : Nat := 1",
				"theorem warmBase : base = 1 := rfl",
				attrLine,
				"theorem useBase : base = 1 := rfl",
				"",
			}, "\n")
		}
		r1 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, irredProofs, nil, mkIrredSrc("def pad : Nat := 0"))
		if !r1.OK || r1.TheoremsTotal != 2 || len(irredProofs) < 2 {
			t.Fatalf("initial run should pass and store both proofs, ok=%v total=%d stored=%d diags=%+v", r1.OK, r1.TheoremsTotal, len(irredProofs), r1.Diags)
		}
		r2 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, irredProofs, nil, mkIrredSrc("attribute [irreducible] base"))
		if r2.OK || r2.TheoremHits != 1 {
			t.Fatalf("attribute [irreducible] must invalidate useBase while reusing warmBase, got ok=%v hits=%d diags=%+v", r2.OK, r2.TheoremHits, r2.Diags)
		}
	})

	t.Run("cross_module_abbrev_instance_invalidates_downstream", func(t *testing.T) {
		for _, tcCase := range []struct {
			name   string
			modA   func(keyType string) string
			modB   string
			expectAModAutoChange bool
		}{
			{
				name: "instance_in_upstream_module",
				modA: func(keyType string) string {
					return strings.Join([]string{
						"abbrev Key := " + keyType,
						"class Foo (α : Type) where x : Nat",
						"instance instBase : Foo Nat := ⟨0⟩",
						"instance instOverride : Foo Key := ⟨1⟩",
						"",
					}, "\n")
				},
				modB: strings.Join([]string{
					"import UpMod",
					"def dummy := 0",
					"theorem useUp : (0 : Nat) = 0 := by",
					"  have h : Foo.x Nat = 0 := rfl",
					"  exact h",
					"",
				}, "\n"),
				expectAModAutoChange: true,
			},
			{
				name: "abbrev_in_upstream_instance_in_downstream",
				modA: func(keyType string) string {
					return "abbrev Key := " + keyType + "\n"
				},
				modB: strings.Join([]string{
					"import UpMod",
					"class Foo (α : Type) where x : Nat",
					"instance instBase : Foo Nat := ⟨0⟩",
					"instance instOverride : Foo Key := ⟨1⟩",
					"theorem useDown : (0 : Nat) = 0 := by",
					"  have h : Foo.x Nat = 0 := rfl",
					"  exact h",
					"",
				}, "\n"),
				expectAModAutoChange: false,
			},
		} {
			t.Run(tcCase.name, func(t *testing.T) {
				proofs := make(map[string]string)
				checkPair := func(keyType string) (workerCheckResp, workerCheckResp) {
					outDir := t.TempDir()
					upOlean := filepath.Join(outDir, "UpMod.olean")
					initA := map[string]any{
						"op":                  "init",
						"toolchain_digest":    tc.Digest.Hex(),
						"external_env_digest": "test-ext",
						"is_module":           false,
						"prelude":             false,
						"imports":             []any{},
						"local_arts":          []any{},
						"semantic_opts":       []any{},
					}
					checkA := map[string]any{
						"op":              "check",
						"req_id":          1,
						"module":          "UpMod",
						"file_name":       "UpMod.lean",
						"content":         tcCase.modA(keyType),
						"local_modules":   []string{},
						"emit_olean_base": upOlean,
					}
					rA := runWorkerCheckFrames(t, ctx, binPath, tc, proofs, initA, checkA)
					if !rA.OK || len(rA.OleanParts) == 0 {
						t.Fatalf("UpMod(%s) failed: ok=%v diags=%+v", keyType, rA.OK, rA.Diags)
					}
					initB := map[string]any{
						"op":                  "init",
						"toolchain_digest":    tc.Digest.Hex(),
						"external_env_digest": "test-ext",
						"is_module":           false,
						"prelude":             false,
						"imports":             []any{map[string]any{"module": "UpMod"}},
						"local_arts":          []any{map[string]any{"module": "UpMod", "olean_parts": rA.OleanParts, "ir_parts": []string{}}},
						"semantic_opts":       []any{},
					}
					checkB := map[string]any{
						"op":                       "check",
						"req_id":                   2,
						"module":                   "DownMod",
						"file_name":                "DownMod.lean",
						"content":                  tcCase.modB,
						"local_modules":            []string{"UpMod"},
						"local_module_auto_digest": rA.ModuleAutomationHash,
					}
					rB := runWorkerCheckFrames(t, ctx, binPath, tc, proofs, initB, checkB)
					return rA, rB
				}

				rA1, rB1 := checkPair("Bool")
				if !rB1.OK || rB1.TheoremsTotal != 1 || len(proofs) == 0 {
					t.Fatalf("Bool pair should pass and store proof, ok=%v total=%d stored=%d diags=%+v", rB1.OK, rB1.TheoremsTotal, len(proofs), rB1.Diags)
				}
				rA2, rB2 := checkPair("Nat")
				if tcCase.expectAModAutoChange && rA1.ModuleAutomationHash == rA2.ModuleAutomationHash {
					t.Fatalf("expected UpMod module_automation_hash to change when abbrev Key changed (stayed %s)", rA1.ModuleAutomationHash)
				}
				if rB2.OK || rB2.TheoremHits != 0 {
					t.Fatalf("DownMod must fail without stale cache hit after UpMod Key edit, got ok=%v hits=%d", rB2.OK, rB2.TheoremHits)
				}
			})
		}
	})

	t.Run("decl_namespace_shadowing_invalidates_cached_theorem", func(t *testing.T) {
		proofs := make(map[string]string)
		v1 := strings.Join([]string{
			"def cfg : Nat := 1",
			"theorem N.useCfg : True := by",
			"  have : cfg = 1 := rfl",
			"  trivial",
			"",
		}, "\n")
		r1 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, proofs, nil, v1)
		if !r1.OK || len(proofs) == 0 {
			t.Fatalf("v1 should pass and store proofs, ok=%v stored=%d diags=%+v", r1.OK, len(proofs), r1.Diags)
		}
		v2 := strings.Join([]string{
			"def cfg : Nat := 1",
			"def N.cfg : Nat := 2",
			"theorem N.useCfg : True := by",
			"  have : cfg = 1 := rfl",
			"  trivial",
			"",
		}, "\n")
		r2 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, proofs, nil, v2)
		if r2.OK {
			t.Fatalf("v2 must fail when N.cfg shadows global cfg in N.useCfg, got ok=true hits=%d", r2.TheoremHits)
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

	t.Run("function_receiver_dot_notation_caches_and_replays", func(t *testing.T) {
		proofs := make(map[string]string)
		v1 := strings.Join([]string{
			"def f (n : Nat) : Nat := n + 1",
			"def g (n : Nat) : Nat := n * 2",
			"theorem useComp (n : Nat) : (f.comp g) n = n * 2 + 1 := rfl",
			"def tail := 1",
			"",
		}, "\n")
		r1 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, proofs, nil, v1)
		if !r1.OK || len(proofs) == 0 {
			t.Fatalf("v1 should pass and store proof for f.comp g, ok=%v stored=%d diags=%+v", r1.OK, len(proofs), r1.Diags)
		}
		v2 := strings.Replace(v1, "def tail := 1", "def tail := 2", 1)
		r2 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, proofs, nil, v2)
		if !r2.OK || r2.TheoremHits != 1 {
			t.Fatalf("v2 should replay cached theorem using f.comp g, got ok=%v hits=%d diags=%+v", r2.OK, r2.TheoremHits, r2.Diags)
		}
	})

	t.Run("nested_where_and_let_rec_attrs_invalidate_downstream", func(t *testing.T) {
		for _, tcCase := range []struct {
			name, before, after, tail string
		}{
			{
				name:   "def_where_simp",
				before: "def anchor := 0\ndef f (n : Nat) : Nat := helper n\nwhere\n  @[simp] helper (k : Nat) : Nat := k + 1\n",
				after:  "def anchor := 0\ndef f (n : Nat) : Nat := helper n\nwhere\n  helper (k : Nat) : Nat := k + 1\n",
				tail:   "theorem useHelper (n : Nat) : f.helper n = n + 1 := by simp\n",
			},
			{
				name:   "def_let_rec_simp",
				before: "def anchor := 0\ndef f (n : Nat) : Nat :=\n  let rec @[simp] helper (k : Nat) : Nat := k + 1\n  helper n\n",
				after:  "def anchor := 0\ndef f (n : Nat) : Nat :=\n  let rec helper (k : Nat) : Nat := k + 1\n  helper n\n",
				tail:   "theorem useHelper (n : Nat) : f.helper n = n + 1 := by simp\n",
			},
			{
				name:   "theorem_where_simp",
				before: "opaque g : Nat → Nat\naxiom hg (k : Nat) : g k = k\nset_option Elab.async false in\ntheorem t (n : Nat) : g n = n := helper n\nwhere\n  @[simp] helper (k : Nat) : g k = k := hg k\n",
				after:  "opaque g : Nat → Nat\naxiom hg (k : Nat) : g k = k\nset_option Elab.async false in\ntheorem t (n : Nat) : g n = n := helper n\nwhere\n  helper (k : Nat) : g k = k := hg k\n",
				tail:   "theorem useHelper (n : Nat) : g n = n := by simp\n",
			},
		} {
			t.Run(tcCase.name, func(t *testing.T) {
				proofs := make(map[string]string)
				r1 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, proofs, nil, tcCase.before+tcCase.tail)
				if !r1.OK || len(proofs) == 0 {
					t.Fatalf("v1 should pass and store proofs, ok=%v stored=%d diags=%+v", r1.OK, len(proofs), r1.Diags)
				}
				r2 := runWorkerCheckWithProofCache(t, ctx, binPath, tc, proofs, nil, tcCase.after+tcCase.tail)
				if r2.OK || r2.TheoremHits != 0 {
					t.Fatalf("v2 must fail without stale cache hit after removing nested @[simp], got ok=%v hits=%d", r2.OK, r2.TheoremHits)
				}
			})
		}
	})

	t.Run("mutual_cycle_does_not_poison_merkle_or_axiom_memo_and_private_dot_zero", func(t *testing.T) {
		buildDir := t.TempDir()
		pkgDir := filepath.Join(buildDir, "Worker")
		if err := os.MkdirAll(pkgDir, 0o700); err != nil {
			t.Fatal(err)
		}
		for _, mod := range []string{"Crypto", "Compat", "EnvHash", "ElabDeps", "Elab", "ProofCache"} {
			src, rErr := embeddedWorkerFS.ReadFile("src/Worker/" + mod + ".lean")
			if rErr != nil {
				t.Fatal(rErr)
			}
			if wErr := os.WriteFile(filepath.Join(pkgDir, mod+".lean"), src, 0o600); wErr != nil {
				t.Fatal(wErr)
			}
		}
		cSupportFile := filepath.Join(buildDir, "worker_io.c")
		if err := os.WriteFile(cSupportFile, embeddedWorkerCSupport, 0o600); err != nil {
			t.Fatal(err)
		}
		fixtureSrc := strings.Join([]string{
			"noncomputable section",
			"axiom myAx : Nat",
			"def acyc : Nat := myAx",
			"mutual",
			"  unsafe def mA : Nat → Nat",
			"    | 0 => myAx",
			"    | n + 1 => mB n",
			"  unsafe def mB : Nat → Nat",
			"    | 0 => 0",
			"    | n + 1 => mA n",
			"end",
			"unsafe def aboveCycle (n : Nat) : Nat := mA n + mA (n + 1)",
			"mutual",
			"  unsafe def c0 : Nat → Nat | 0 => myAx | n + 1 => c1 n + c2 n + c3 n + c4 n + c5 n + c6 n + c7 n + c8 n + c9 n + c10 n",
			"  unsafe def c1 : Nat → Nat | 0 => 0 | n + 1 => c0 n + c2 n + c3 n + c4 n + c5 n + c6 n + c7 n + c8 n + c9 n + c10 n",
			"  unsafe def c2 : Nat → Nat | 0 => 0 | n + 1 => c0 n + c1 n + c3 n + c4 n + c5 n + c6 n + c7 n + c8 n + c9 n + c10 n",
			"  unsafe def c3 : Nat → Nat | 0 => 0 | n + 1 => c0 n + c1 n + c2 n + c4 n + c5 n + c6 n + c7 n + c8 n + c9 n + c10 n",
			"  unsafe def c4 : Nat → Nat | 0 => 0 | n + 1 => c0 n + c1 n + c2 n + c3 n + c5 n + c6 n + c7 n + c8 n + c9 n + c10 n",
			"  unsafe def c5 : Nat → Nat | 0 => 0 | n + 1 => c0 n + c1 n + c2 n + c3 n + c4 n + c6 n + c7 n + c8 n + c9 n + c10 n",
			"  unsafe def c6 : Nat → Nat | 0 => 0 | n + 1 => c0 n + c1 n + c2 n + c3 n + c4 n + c5 n + c7 n + c8 n + c9 n + c10 n",
			"  unsafe def c7 : Nat → Nat | 0 => 0 | n + 1 => c0 n + c1 n + c2 n + c3 n + c4 n + c5 n + c6 n + c8 n + c9 n + c10 n",
			"  unsafe def c8 : Nat → Nat | 0 => 0 | n + 1 => c0 n + c1 n + c2 n + c3 n + c4 n + c5 n + c6 n + c7 n + c9 n + c10 n",
			"  unsafe def c9 : Nat → Nat | 0 => 0 | n + 1 => c0 n + c1 n + c2 n + c3 n + c4 n + c5 n + c6 n + c7 n + c8 n + c10 n",
			"  unsafe def c10 : Nat → Nat | 0 => 0 | n + 1 => c0 n + c1 n + c2 n + c3 n + c4 n + c5 n + c6 n + c7 n + c8 n + c9 n",
			"end",
			"",
		}, "\n")
		fixtureLean := filepath.Join(buildDir, "CycleFixture.lean")
		if err := os.WriteFile(fixtureLean, []byte(fixtureSrc), 0o600); err != nil {
			t.Fatal(err)
		}
		driverSrc := strings.Join([]string{
			"import Lean",
			"import Worker.Crypto",
			"import Worker.EnvHash",
			"import Worker.Elab",
			"import Worker.ProofCache",
			"",
			"open Lean LeanFastWorker",
			"",
			"unsafe def main (args : List String) : IO Unit := do",
			"  let [sysroot, searchDir] := args | throw <| IO.userError \"expected <sysroot> <searchDir>\"",
			"  Lean.initSearchPath sysroot [searchDir]",
			"  Lean.enableInitializersExecution",
			"  let env ← importModules #[{ module := `CycleFixture }] {}",
			"  let some idx := env.getModuleIdx? `CycleFixture | throw <| IO.userError \"missing CycleFixture\"",
			"  let localMods : Std.HashSet ModuleIdx := ({} : Std.HashSet ModuleIdx).insert idx",
			"  let envPriv := env.setExporting false",
			"  let envPub := env.setExporting true",
			"  let sharedMemo ← IO.mkRef ({} : MerkleState)",
			"  let freshMemo ← IO.mkRef ({} : MerkleState)",
			"  let some _ ← computeMerkleConstSig envPriv envPub localMods sharedMemo `acyc | throw <| IO.userError \"missing acyc\"",
			"  let some _ ← computeMerkleConstSig envPriv envPub localMods sharedMemo `mA | throw <| IO.userError \"missing mA\"",
			"  let stAfterA ← sharedMemo.get",
			"  if !stAfterA.memo.contains `acyc then throw <| IO.userError \"expected acyc memoized\"",
			"  if !stAfterA.memo.contains `mA || !stAfterA.memo.contains `mB then",
			"    throw <| IO.userError \"expected complete mutual SCC constants memoized\"",
			"  let some dBShared ← computeMerkleConstSig envPriv envPub localMods sharedMemo `mB | throw <| IO.userError \"missing mB shared\"",
			"  let some dBFresh ← computeMerkleConstSig envPriv envPub localMods freshMemo `mB | throw <| IO.userError \"missing mB fresh\"",
			"  if dBShared != dBFresh then",
			"    throw <| IO.userError s!\"shared memo diverged from fresh: {bytesToHex dBShared} != {bytesToHex dBFresh}\"",
			"  let merkleClique ← IO.mkRef ({} : MerkleState)",
			"  for cn in #[`c0, `c1, `c2, `c3, `c4, `c5, `c6, `c7, `c8, `c9, `c10] do",
			"    let some _ ← computeMerkleConstSig envPriv envPub localMods merkleClique cn | throw <| IO.userError s!\"missing clique sig for {cn}\"",
			"  -- Verify AxiomCollectorState does not memoize cycle-truncated mutual recursion.",
			"  Lean.enableInitializersExecution",
			"  let some localEnv ← Elab.runFrontend (← IO.FS.readFile (System.FilePath.mk searchDir / \"CycleFixture.lean\")) {} \"CycleFixture.lean\" `LocalCycle | throw <| IO.userError \"runFrontend failed\"",
			"  let localPriv := localEnv.setExporting false",
			"  let axShared ← IO.mkRef ({} : AxiomCollectorState)",
			"  let axFresh ← IO.mkRef ({} : AxiomCollectorState)",
			"  let _ ← collectDeclAxiomsMemo localPriv {} axShared `acyc",
			"  let axA ← collectDeclAxiomsMemo localPriv {} axShared `mA",
			"  let axSt ← axShared.get",
			"  if !axSt.memo.contains `acyc then throw <| IO.userError \"expected acyc axiom memoized\"",
			"  if !axSt.memo.contains `mA then throw <| IO.userError \"expected complete SCC root mA memoized\"",
			"  if axSt.memo.find? `mB != some #[`myAx] then",
			"    throw <| IO.userError s!\"expected mutual SCC member mB memoized with complete axioms, got {axSt.memo.find? `mB}\"",
			"  let axAbove ← collectDeclAxiomsMemo localPriv {} axShared `aboveCycle",
			"  if !(← axShared.get).memo.contains `aboveCycle then",
			"    throw <| IO.userError \"acyclic caller aboveCycle above mutual recursion was not memoized\"",
			"  let axBShared ← collectDeclAxiomsMemo localPriv {} axShared `mB",
			"  let axBFresh ← collectDeclAxiomsMemo localPriv {} axFresh `mB",
			"  if axA != #[`myAx] || axAbove != #[`myAx] || axBShared != #[`myAx] || axBShared != axBFresh then",
			"    throw <| IO.userError s!\"axiom mismatch: A={axA} above={axAbove} BShared={axBShared} BFresh={axBFresh}\"",
			"  let axClique ← IO.mkRef ({} : AxiomCollectorState)",
			"  for cn in #[`c0, `c1, `c2, `c3, `c4, `c5, `c6, `c7, `c8, `c9, `c10] do",
			"    let axs ← collectDeclAxiomsMemo localPriv {} axClique cn",
			"    if axs != #[`myAx] then",
			"      throw <| IO.userError s!\"clique axiom mismatch for {cn}: {axs}\"",
			"  -- Verify privateDeclModule? parses from root downward even when the private name ends in .0.",
			"  let localPrivDotZero := Name.num (Lean.mkPrivateNameCore `MyMod `foo) 0",
			"  let foreignPrivDotZero := Name.num (Lean.mkPrivateNameCore `OtherMod `foo) 0",
			"  if privateDeclModule? localPrivDotZero != some `MyMod then",
			"    throw <| IO.userError s!\"bad privateDeclModule? for local .0: {privateDeclModule? localPrivDotZero}\"",
			"  if isForeignPrivateDecl `MyMod localPrivDotZero then",
			"    throw <| IO.userError \"local private name ending in .0 misclassified as foreign\"",
			"  if !isForeignPrivateDecl `MyMod foreignPrivDotZero then",
			"    throw <| IO.userError \"foreign private name ending in .0 misclassified as local\"",
			"  let mkStub (n : Name) (ty : Expr) : AuxThmStub :=",
			"    { name := n, levelParams := [], type := ty, typeJson := Json.null, isExported := true }",
			"  let p1 := `thm._proof_1",
			"  let p2 := `thm._proof_2",
			"  let p3 := `thm._proof_3",
			"  let p10 := `thm._proof_10",
			"  let tTrue := mkConst ``True",
			"  let ty2 := tTrue",
			"  let ty3 := mkApp3 (mkConst ``Eq [.zero]) tTrue (mkConst p2) (mkConst p2)",
			"  let ty10 := mkApp3 (mkConst ``Eq [.zero]) ty3 (mkConst p3) (mkConst p3)",
			"  let s1 := mkStub p1 tTrue",
			"  let s2 := mkStub p2 ty2",
			"  let s3 := mkStub p3 ty3",
			"  let s10 := mkStub p10 ty10",
			"  let topo := sortAuxStubsTopo localEnv #[s10, s3, s2, s1]",
			"  let names := topo.map (·.name)",
			"  if names != #[p1, p2, p3, p10] then",
			"    throw <| IO.userError s!\"sortAuxStubsTopo bad order: {names}\"",
			"  let mut kenv := localEnv",
			"  let activeTk ← RequestCancelState.new",
			"  for aux in topo do",
			"    let val := mkApp2 (mkConst ``sorryAx [.zero]) aux.type (mkConst ``Bool.true)",
			"    let decl := Declaration.thmDecl { name := aux.name, levelParams := aux.levelParams, type := aux.type, value := val }",
			"    match kenv.addDeclCore 0 0 decl (some activeTk.token) with",
			"    | .ok next => kenv := next",
			"    | .error _ => throw <| IO.userError s!\"kernel rejected topo-ordered aux {aux.name}\"",
			"  let badDecl := Declaration.thmDecl {",
			"    name := p10, levelParams := [], type := ty10,",
			"    value := mkApp2 (mkConst ``sorryAx [.zero]) ty10 (mkConst ``Bool.true)",
			"  }",
			"  match localEnv.addDeclCore 0 0 badDecl (some activeTk.token) with",
			"  | .ok _ => throw <| IO.userError \"expected unsorted aux p10 before p3 to fail kernel check\"",
			"  | .error _ => pure ()",
			"  let preCancel ← RequestCancelState.new",
			"  preCancel.trigger",
			"  let okDecl := Declaration.thmDecl {",
			"    name := p2, levelParams := [], type := ty2,",
			"    value := mkApp2 (mkConst ``sorryAx [.zero]) ty2 (mkConst ``Bool.true)",
			"  }",
			"  match localEnv.addDeclCore 0 0 okDecl (some preCancel.token) with",
			"  | .ok _ => throw <| IO.userError \"expected cancelled addDeclCore to fail\"",
			"  | .error .interrupted => pure ()",
			"  | .error _ => throw <| IO.userError \"expected .interrupted from cancelled addDeclCore\"",
			"",
		}, "\n")
		driverLean := filepath.Join(buildDir, "Main.lean")
		if err := os.WriteFile(driverLean, []byte(driverSrc), 0o600); err != nil {
			t.Fatal(err)
		}
		cleanEnv := workerBuildEnv(os.Environ(), buildDir)
		fixCmd := exec.CommandContext(ctx, tc.Sysroot.BinLean(), "-R", buildDir, "-o", filepath.Join(buildDir, "CycleFixture.olean"), fixtureLean)
		fixCmd.Dir = buildDir
		fixCmd.Env = cleanEnv
		if out, err := fixCmd.CombinedOutput(); err != nil {
			t.Fatalf("compile CycleFixture.lean: %v\n%s", err, string(out))
		}
		var cFiles []string
		cFiles = append(cFiles, cSupportFile)
		for _, spec := range []struct{ src, olean, c string }{
			{filepath.Join(pkgDir, "Crypto.lean"), filepath.Join(pkgDir, "Crypto.olean"), filepath.Join(pkgDir, "Crypto.c")},
			{filepath.Join(pkgDir, "Compat.lean"), filepath.Join(pkgDir, "Compat.olean"), filepath.Join(pkgDir, "Compat.c")},
			{filepath.Join(pkgDir, "EnvHash.lean"), filepath.Join(pkgDir, "EnvHash.olean"), filepath.Join(pkgDir, "EnvHash.c")},
			{filepath.Join(pkgDir, "ElabDeps.lean"), filepath.Join(pkgDir, "ElabDeps.olean"), filepath.Join(pkgDir, "ElabDeps.c")},
			{filepath.Join(pkgDir, "Elab.lean"), filepath.Join(pkgDir, "Elab.olean"), filepath.Join(pkgDir, "Elab.c")},
			{filepath.Join(pkgDir, "ProofCache.lean"), filepath.Join(pkgDir, "ProofCache.olean"), filepath.Join(pkgDir, "ProofCache.c")},
			{driverLean, filepath.Join(buildDir, "Main.olean"), filepath.Join(buildDir, "Main.c")},
		} {
			cmd := exec.CommandContext(ctx, tc.Sysroot.BinLean(), "-R", buildDir, "-Dweak.compiler.postponeCompile=false", "-o", spec.olean, "-c", spec.c, spec.src)
			cmd.Dir = buildDir
			cmd.Env = cleanEnv
			if out, err := cmd.CombinedOutput(); err != nil {
				t.Fatalf("compile %s: %v\n%s", filepath.Base(spec.src), err, string(out))
			}
			cFiles = append(cFiles, spec.c)
		}
		driverBin := filepath.Join(buildDir, "cycle-driver")
		if runtime.GOOS == "windows" {
			driverBin += ".exe"
		}
		libDir := string(tc.Sysroot.LibLeanDir())
		leancArgs := append([]string{"-O3"}, cFiles...)
		leancArgs = append(leancArgs, "-L"+libDir, "-lleanshared", "-Wl,-rpath,"+libDir)
		switch runtime.GOOS {
		case "darwin":
			leancArgs = append(leancArgs, "-Wl,-export_dynamic")
		case "windows":
		default:
			leancArgs = append(leancArgs, "-Wl,--export-dynamic")
		}
		leancArgs = append(leancArgs, "-o", driverBin)
		linkCmd := exec.CommandContext(ctx, tc.Sysroot.BinLeanc(), leancArgs...)
		linkCmd.Dir = buildDir
		linkCmd.Env = cleanEnv
		if out, err := linkCmd.CombinedOutput(); err != nil {
			t.Fatalf("link cycle-driver: %v\n%s", err, string(out))
		}
		runCtx, runCancel := context.WithTimeout(ctx, 10*time.Second)
		defer runCancel()
		runCmd := exec.CommandContext(runCtx, driverBin, tc.Sysroot.String(), buildDir)
		runCmd.Env = cleanEnv
		if out, err := runCmd.CombinedOutput(); err != nil {
			t.Fatalf("cycle-driver failed: %v\n%s", err, string(out))
		}
	})

	t.Run("cancel_unblocks_inflight_proof_get_rpc", func(t *testing.T) {
		outR, outW, err := os.Pipe()
		if err != nil {
			t.Fatal(err)
		}
		defer outR.Close()

		cmd := exec.CommandContext(ctx, binPath, "--sysroot", tc.Sysroot.String(), "--out-fd", "3", "--proof-cache-rpc")
		cmd.Env = toolchain.StripUnsafeToolchainEnv(os.Environ(), nil)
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

		initMsg := `{"op":"init","toolchain_digest":"t","external_env_digest":"e","is_module":false,"prelude":false,"imports":[],"local_arts":[],"semantic_opts":[]}` + "\n"
		if _, err := io.WriteString(stdin, initMsg); err != nil {
			t.Fatal(err)
		}
		scanner := bufio.NewScanner(outR)
		if !scanner.Scan() {
			t.Fatal("missing init_ack")
		}
		checkPayload, err := json.Marshal(map[string]any{
			"op":            "check",
			"req_id":        7,
			"module":        "CancelRPCMod",
			"file_name":     "CancelRPCMod.lean",
			"content":       "def anchor : Nat := 0\ntheorem t : True := trivial\n",
			"local_modules": []string{},
		})
		if err != nil {
			t.Fatal(err)
		}
		if _, err := stdin.Write(append(checkPayload, '\n')); err != nil {
			t.Fatal(err)
		}
		if !scanner.Scan() {
			t.Fatal("missing proof_get frame")
		}
		var pg struct {
			Op string `json:"op"`
		}
		if err := json.Unmarshal(scanner.Bytes(), &pg); err != nil || pg.Op != "proof_get" {
			t.Fatalf("expected proof_get frame, got %q (err=%v)", scanner.Text(), err)
		}
		// Send cancel WITHOUT answering proof_get; stdin remains open.
		startCancel := time.Now()
		if _, err := io.WriteString(stdin, `{"op":"cancel","req_id":7}`+"\n"); err != nil {
			t.Fatal(err)
		}
		type cancelRes struct {
			resp workerCheckResp
			err  error
		}
		got := make(chan cancelRes, 1)
		go func() {
			for scanner.Scan() {
				var frame workerCheckResp
				if jErr := json.Unmarshal(scanner.Bytes(), &frame); jErr == nil && frame.Op == "check_resp" {
					got <- cancelRes{resp: frame}
					return
				}
			}
			got <- cancelRes{err: io.EOF}
		}()
		select {
		case res := <-got:
			if res.err != nil {
				t.Fatalf("expected cancelled check_resp before EOF, got err=%v", res.err)
			}
			if !res.resp.Cancelled || res.resp.OK {
				t.Fatalf("expected cancelled check_resp, got %+v", res.resp)
			}
			if elapsed := time.Since(startCancel); elapsed > 5*time.Second {
				t.Fatalf("cancel took too long (%v) to unblock proof_get", elapsed)
			}
		case <-time.After(8 * time.Second):
			_ = cmd.Process.Kill()
			t.Fatal("cancel did not unblock in-flight proof_get RPC")
		}
		_, _ = io.WriteString(stdin, `{"op":"shutdown"}`+"\n")
		_ = stdin.Close()
		if err := cmd.Wait(); err != nil {
			t.Fatalf("worker wait: %v", err)
		}
	})

	t.Run("stdin_eof_triggers_active_cancels", func(t *testing.T) {
		outR, outW, err := os.Pipe()
		if err != nil {
			t.Fatal(err)
		}
		defer outR.Close()

		cmd := exec.CommandContext(ctx, binPath, "--sysroot", tc.Sysroot.String(), "--out-fd", "3")
		cmd.Env = toolchain.StripUnsafeToolchainEnv(os.Environ(), nil)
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

		initMsg := `{"op":"init","is_module":false,"prelude":false,"imports":[{"module":"Lean"}],"local_arts":[],"semantic_opts":[]}` + "\n"
		if _, err := io.WriteString(stdin, initMsg); err != nil {
			t.Fatal(err)
		}
		scanner := bufio.NewScanner(outR)
		if !scanner.Scan() {
			t.Fatal("missing init_ack")
		}

		slowSrc := strings.Join([]string{
			"import Lean",
			"open Lean Elab Tactic in",
			"theorem slow : True := by",
			"  run_tac do",
			"    for _ in [0:10000] do",
			"      Core.checkInterrupted",
			"      IO.sleep 10",
			"  trivial",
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

		type eofResult struct {
			resp    workerCheckResp
			gotResp bool
			err     error
		}
		done := make(chan eofResult, 1)
		go func() {
			var res eofResult
			for scanner.Scan() {
				var frame workerCheckResp
				if jErr := json.Unmarshal(scanner.Bytes(), &frame); jErr == nil && frame.Op == "check_resp" {
					res.resp = frame
					res.gotResp = true
				}
			}
			res.err = cmd.Wait()
			done <- res
		}()
		select {
		case res := <-done:
			if res.err != nil {
				t.Fatalf("worker exited with error on stdin EOF: %v", res.err)
			}
			if !res.gotResp || !res.resp.Cancelled || res.resp.OK {
				t.Fatalf("expected cancelled check_resp on stdin EOF, got gotResp=%v resp=%+v", res.gotResp, res.resp)
			}
			if elapsed := time.Since(startClose); elapsed > 10*time.Second {
				t.Fatalf("worker took too long (%v) to cancel on stdin EOF", elapsed)
			}
		case <-time.After(15 * time.Second):
			_ = cmd.Process.Kill()
			t.Fatal("worker did not cancel in-flight check on stdin EOF")
		}
	})

	t.Run("cancel_during_post_drain_emit_with_no_cache_cleans_up_artifacts", func(t *testing.T) {
		outR, outW, err := os.Pipe()
		if err != nil {
			t.Fatal(err)
		}
		defer outR.Close()

		emitDir := t.TempDir()
		emitBase := filepath.Join(emitDir, "CancelEmit.olean")
		cmdDoneMarker := filepath.Join(emitDir, "cmd-done")
		cancelSentMarker := filepath.Join(emitDir, "cancel-sent")

		cmd := exec.CommandContext(ctx, binPath, "--sysroot", tc.Sysroot.String(), "--out-fd", "3")
		cmd.Env = toolchain.StripUnsafeToolchainEnv(os.Environ(), nil)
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

		initMsg := `{"op":"init","is_module":false,"prelude":false,"imports":[{"module":"Lean"}],"local_arts":[],"semantic_opts":[]}` + "\n"
		if _, err := io.WriteString(stdin, initMsg); err != nil {
			t.Fatal(err)
		}
		scanner := bufio.NewScanner(outR)
		if !scanner.Scan() {
			t.Fatal("missing init_ack")
		}

		src := strings.Join([]string{
			"import Lean",
			"open Lean Elab Command in",
			"run_cmd do",
			"  let cancelSent : System.FilePath := " + strconv.Quote(cancelSentMarker),
			"  let t ← IO.asTask (prio := .dedicated) do",
			"    for _ in [0:1000] do",
			"      if (← cancelSent.pathExists) then",
			"        break",
			"      IO.sleep 10",
			"    return (#[] : Array Linter.CodeQualityLogEntry)",
			"  modify fun st => { st with codeQualityEntryTasks := st.codeQualityEntryTasks.push (t.map (·.toOption.getD #[])) }",
			"  IO.FS.writeFile " + strconv.Quote(cmdDoneMarker) + " \"done\"",
			"",
		}, "\n")
		checkPayload, err := json.Marshal(map[string]any{
			"op":              "check",
			"req_id":          9,
			"module":          "CancelEmit",
			"file_name":       "CancelEmit.lean",
			"content":         src,
			"local_modules":   []string{},
			"no_cache":        true,
			"emit_olean_base": emitBase,
		})
		if err != nil {
			t.Fatal(err)
		}
		if _, err := stdin.Write(append(checkPayload, '\n')); err != nil {
			t.Fatal(err)
		}

		waitDeadline := time.Now().Add(15 * time.Second)
		for time.Now().Before(waitDeadline) {
			if _, statErr := os.Stat(cmdDoneMarker); statErr == nil {
				break
			}
			time.Sleep(10 * time.Millisecond)
		}
		if _, statErr := os.Stat(cmdDoneMarker); statErr != nil {
			_ = cmd.Process.Kill()
			t.Fatalf("cmd-done marker never appeared: %v", statErr)
		}
		time.Sleep(300 * time.Millisecond)
		if _, err := io.WriteString(stdin, `{"op":"cancel","req_id":9}`+"\n"); err != nil {
			t.Fatal(err)
		}
		time.Sleep(100 * time.Millisecond)
		if err := os.WriteFile(cancelSentMarker, []byte("sent"), 0o600); err != nil {
			t.Fatal(err)
		}

		type emitCancelRes struct {
			resp workerCheckResp
			err  error
		}
		got := make(chan emitCancelRes, 1)
		go func() {
			for scanner.Scan() {
				var frame workerCheckResp
				if jErr := json.Unmarshal(scanner.Bytes(), &frame); jErr == nil && frame.Op == "check_resp" {
					got <- emitCancelRes{resp: frame}
					return
				}
			}
			got <- emitCancelRes{err: io.EOF}
		}()

		select {
		case res := <-got:
			if res.err != nil {
				t.Fatalf("expected check_resp, got err=%v", res.err)
			}
			if !res.resp.Cancelled || res.resp.OK {
				t.Fatalf("expected cancelled non-ok check_resp, got %+v", res.resp)
			}
			if len(res.resp.OleanParts) != 0 {
				t.Fatalf("expected no emitted olean parts on cancel, got %v", res.resp.OleanParts)
			}
			if _, statErr := os.Stat(emitBase); !os.IsNotExist(statErr) {
				t.Fatalf("expected %s to not remain on disk after cancel, statErr=%v", emitBase, statErr)
			}
		case <-time.After(15 * time.Second):
			_ = cmd.Process.Kill()
			t.Fatal("timed out waiting for check_resp after post-drain cancel")
		}
		_, _ = io.WriteString(stdin, `{"op":"shutdown"}`+"\n")
		_ = stdin.Close()
		if err := cmd.Wait(); err != nil {
			t.Fatalf("worker wait: %v", err)
		}
	})
}
