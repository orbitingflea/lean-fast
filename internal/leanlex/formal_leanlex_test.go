//go:build formal

package leanlex

import (
	"slices"
	"strings"
	"testing"
)

const nsIO, nsSys, nsFS, nsFSHandle, nsPrim, nsPrimHandle, nsProc, nsPath uint16 = 1, 2, 4, 8, 16, 32, 64, 128

type formalCase struct {
	s  string
	ok bool
}

func TestFormalLeanlexAmbientTaint(t *testing.T) {
	type openSpec struct {
		code string
		mask uint16
	}
	opens := []openSpec{
		{"", 0}, {"open Foo in ", 0}, {"open Foo in def _d := IO\n", 0},
		{"open FS in ", 0}, {"open Handle in ", 0}, {"open Prim in ", 0}, {"open Process in ", 0}, {"open FilePath in ", 0},
	}
	for _, b := range []openSpec{
		{"IO", nsIO}, {"System", nsSys}, {"IO.FS", nsFS}, {"IO.FS.Handle", nsFSHandle},
		{"IO.Prim", nsPrim}, {"IO.Prim.Handle", nsPrimHandle}, {"IO.Process", nsProc}, {"System.FilePath", nsPath},
		{"IO,FS", nsIO | nsFS}, {"IO,FS.Handle", nsIO | nsFSHandle}, {"IO.FS,Handle", nsFS | nsFSHandle}, {"IO,FS,Handle", nsIO | nsFS | nsFSHandle},
		{"IO,Prim", nsIO | nsPrim}, {"IO,Prim.Handle", nsIO | nsPrimHandle}, {"IO.Prim,Handle", nsPrim | nsPrimHandle}, {"IO,Prim,Handle", nsIO | nsPrim | nsPrimHandle},
		{"IO,Process", nsIO | nsProc}, {"System,FilePath", nsSys | nsPath},
	} {
		segs := strings.Split(b.code, ",")
		for _, root := range []string{"", "_root_."} {
			code := "open " + root + segs[0] + " in "
			for _, s := range segs[1:] {
				code += "open " + s + " in "
			}
			opens = append(opens, openSpec{code, b.mask})
		}
		if len(segs) == 1 {
			opens = append(opens, openSpec{"open " + segs[0] + "\n", b.mask}, openSpec{"open\n  _root_." + segs[0] + " in\n", b.mask})
		}
	}
	calls := []struct {
		code            string
		req, dynEnvReq  uint16
		always, dyn, nl bool
		litEnv, litInc  string
	}{
		{code: `def f := 1`}, {code: `def f := IO.FS.readFile "a"`, always: true}, {code: `def f := _root_.IO.FS.readFile "a"`, always: true},
		{code: `def f := IO.Prim.getEnv "K"`, always: true, litEnv: "K"}, {code: `def f := IO.Prim.Handle.mk "a" .read`, always: true},
		{code: `def f := IO.Process.forceExit 1`, always: true}, {code: `def f := System.FilePath.symlinkMetadata "."`, always: true},
		{code: `def f (p : System.FilePath) := p.symlinkMetadata`, always: true}, {code: `def f := unsafeEIO x`, always: true},
		{code: `def f := readFile "a"`, req: nsFS}, {code: `def f := Handle.mk "a" .read`, req: nsFS | nsPrim},
		{code: `def f := mk "a" .read`, req: nsFSHandle | nsPrimHandle}, {code: `def f := isTty h`, req: nsFSHandle | nsPrimHandle},
		{code: `def f := appDir`, req: nsIO}, {code: `def f := currentDir`, req: nsIO | nsPrim}, {code: `def f := monoMsNow`, req: nsIO | nsPrim},
		{code: `def f := getCurrentDir`, req: nsProc}, {code: `def f := forceExit 1`, req: nsProc}, {code: `def f := symlinkMetadata "."`, req: nsPrim | nsPath},
		{code: `def f := readDir "."`, req: nsFS | nsPrim | nsPath}, {code: `def f := walkDir "."`, req: nsFS | nsPath},
		{code: `def f k := getEnv k`, req: nsIO | nsPrim, dynEnvReq: nsIO}, {code: `def f := getEnv "K"`, req: nsPrim, litEnv: "K"},
		{code: `def f := _root_.IO.getEnv ("K")`, litEnv: "K"}, {code: `def f s := IO.getEnv ("K" ++ s)`, always: true, dyn: true},
		{code: `def f := include_str "a"`, litInc: "a"}, {code: `def f p := include_str p`, always: true, nl: true},
	}
	for _, op := range opens {
		for _, c := range calls {
			src := op.code + c.code + "\n"
			got := AnalyzeSource([]byte(src))
			wantDyn := c.dyn || (c.dynEnvReq != 0 && op.mask&c.dynEnvReq != 0)
			wantTaint := c.always || wantDyn || c.nl || (c.req != 0 && op.mask&c.req != 0)
			if got.HasUnkeyedAmbientIO() != wantTaint || got.DynamicIOGetEnv != wantDyn || got.NonLiteralInclude != c.nl ||
				got.ExecutesAmbientIO() != c.nl || !slices.Equal(got.LiteralGetEnvKeys, strings.Fields(c.litEnv)) || !slices.Equal(got.LiteralIncludePaths, strings.Fields(c.litInc)) {
				t.Fatalf("I12 src=%q: got %+v, want taint=%v dyn=%v nl=%v", src, got, wantTaint, wantDyn, c.nl)
			}
		}
	}
	for _, tc := range []formalCase{
		{"-- IO.FS.readFile \"a\"\ndef x := 1\n", false}, {"/- /- IO.FS.readFile \"a\" -/ IO.currentDir -/\ndef x := 1\n", false},
		{"def s := \"IO.FS.readFile IO.getEnv include_str\"\n", false}, {"def s := r\"IO.FS.readFile \\\"\"\n", false},
		{"def s := r#\" \" IO.FS.readFile \" \"#\n", false}, {"def s := s!\"{← IO.FS.readFile p}\"\n", true},
		{"def a := r\"C:\\\"\ndef r := IO.FS.readFile \"a\"\n", true}, {"def «x/-» := 1\ndef r := IO.FS.readFile \"a\"\n", true},
		{"def c := '\"'\ndef r := IO.FS.readFile \"a\"\n", true},
	} {
		if got := AnalyzeSource([]byte(tc.s)); got.HasUnkeyedAmbientIO() != tc.ok {
			t.Fatalf("I12 mask src=%q: got %v want %v", tc.s, got.HasUnkeyedAmbientIO(), tc.ok)
		}
	}
	// Source-trait x execution-site Cartesian decision lattice.
	sources := []string{"def s := 1\n", "def s := IO.getEnv \"K\"\n", "def s := include_str \"a\"\n", "def s p := include_str p\n", "def s := IO.FS.readFile \"a\"\n", "@[extern \"c\"] opaque s : IO Unit\n"}
	sites := []string{"", "#eval 1\n", "run_cmd pure ()\n", "theorem t : True := by native_decide\n", "private initialize r : IO.Ref Nat ← IO.mkRef 0\n", "initialize Lean.Elab.Command.addLinter L\n", "initialize addModuleLinter L\n", "macro \"m\" : tactic => `(tactic| rfl)\n", "elab \"e\" : command => pure ()\n"}
	for si, s := range sources {
		unkeyed, nonLit, unsafe, trkd := si == 3 || si == 4, si == 3, si == 5, si == 1 || si == 2
		for ei, e := range sites {
			eval, nd, impInit, opqInit, pureMacro, ioMeta := ei == 1 || ei == 2, ei == 3, ei == 5 || ei == 6, ei == 6, ei == 7, ei == 5 || ei == 6 || ei == 8
			got, wantAmb := AnalyzeSource([]byte(s+e)), unkeyed || unsafe
			wantIOMeta := ioMeta || (pureMacro && (wantAmb || trkd))
			wantExec := nonLit || opqInit || ((eval || nd || impInit || wantIOMeta) && wantAmb)
			wantNoCache := eval || wantExec || ((impInit || wantIOMeta) && trkd)
			if got.HasUnkeyedAmbientIO() != unkeyed || got.HasAmbientSource() != wantAmb || got.ExecutesAmbientIO() != wantExec ||
				got.NeedsDirectNoCache() != wantNoCache || got.DefinesMetaprogram != (pureMacro || wantIOMeta) || got.DefinesIOMetaprogram != wantIOMeta {
				t.Fatalf("I12 product src=%q: got %+v", s+e, got)
			}
		}
	}
	for _, tc := range []struct {
		src                     string
		eval, amb, ax, prtProof bool
	}{
		{"#eval 1\n", true, false, false, false},
		{"#eval! 1\n", true, false, false, false},
		{"#eval!IO.monoMsNow\n", true, true, false, false},
		{"#evalIO.monoMsNow\n", true, true, false, false},
		{"#eval_x\n", true, false, false, false},
		{"#guard true\n", true, false, false, false},
		{"#guard_msgs in #check 1\n", false, false, false, false},
		{"#print Foo\n", false, false, true, true},
		{"#print axioms Foo\n", false, false, true, false},
		{"#print sig Foo\n", false, false, false, false},
		{"#print sig «Foo»\n", false, false, false, false},
		{"#print sig\ndef x := 1\n", false, false, true, true},
		{"#print axioms\nderiving instance Repr for Nat\n", false, false, true, true},
	} {
		got := AnalyzeSource([]byte(tc.src))
		if got.HasEvalOrRunCmd != tc.eval || got.HasUnkeyedAmbientIO() != tc.amb || got.InspectsAxioms != tc.ax || got.PrintsProofs != tc.prtProof {
			t.Fatalf("I12 hash-cmd src=%q: got eval=%v amb=%v ax=%v prt=%v, want %v/%v/%v/%v",
				tc.src, got.HasEvalOrRunCmd, got.HasUnkeyedAmbientIO(), got.InspectsAxioms, got.PrintsProofs,
				tc.eval, tc.amb, tc.ax, tc.prtProof)
		}
	}
}

func TestFormalLeanlexInitLattice(t *testing.T) {
	tails := []formalCase{{"\n", true}, {"\ndef z := 1\n", true}, {" >>= pure\n", false}, {"; pure ()\n", false}, {"\n  >>= pure\n", false}, {"\ncontFn x\n", false}}
	shadows := []formalCase{
		{"", false}, {"namespace IO\nend IO\n", true}, {"namespace «IO»\nend «IO»\n", true}, {"structure Std\n", true},
		{"class Mutex\n", true}, {"def mkRef := 0\n", true}, {"def IO.mkRef.{u} := 0\n", true}, {"def «mkRef» := 0\n", true},
		{"open Foo renaming a → b\n", true}, {"export Shadow (IO)\n", true}, {"export Shadow (mkRef)\n", true},
	}
	allocs := []formalCase{
		{"IO.mkRef", true}, {"_root_.IO.mkRef", true}, {"Std.Mutex.new", true}, {"_root_.Std.Mutex.new", true},
		{"IO.Mutex.new", true}, {"_root_.IO.Mutex.new", true}, {"mkRef", false}, {"Mutex.new", false}, {"helperFn", false},
	}
	typs := []formalCase{{"", true}, {" : IO.Ref Nat", true}, {" : (by exact Nat)", false}, {" : (do pure Nat)", false}}
	args := []formalCase{{"none", true}, {"#[]", true}, {"0", true}, {"(0 : Nat)", true}, {"(some \"x\")", true}, {"x", false}, {"(helper ())", false}, {"s!\"{x}\"", false}}
	unnamed := []formalCase{
		{"pure ()", true}, {"addLinter myL", true}, {"Command.addLinter myL", true}, {"Elab.Command.addLinter myL", true}, {"Lean.Elab.Command.addLinter myL", true},
		{"addModuleLinter myL", false}, {"Command.addModuleLinter myL", false}, {"Elab.Command.addModuleLinter myL", false},
		{"Lean.Elab.Command.addModuleLinter myL", false}, {"_root_.Lean.Elab.Command.addModuleLinter myL", false},
		{"_root_.Lean.Elab.Command.addLinter myL", false}, {"addLinter", false}, {"addLinter (mkL ())", false}, {"extFn", false}, {"counter.modify (· + 1)", false},
	}
	for _, kw := range []string{"initialize", "builtin_initialize"} {
		for _, p := range []formalCase{{"", true}, {"private ", true}, {"open Foo in ", true}, {"set_option pp.all true in ", true}, {"badPrefix ", false}, {"(", false}} {
			suf := map[bool]string{true: ")"}[p.s == "("]
			for _, sh := range shadows {
				for hi, h := range []string{"r ← IO.mkRef none", "Lean.Elab.Command.addLinter L", "addModuleLinter L"} {
					src := sh.s + p.s + kw + " " + h + suf + "\n"
					got, ok := AnalyzeSource([]byte(src)), p.ok && !sh.ok
					wantPure, wantOpq := ok && hi == 0, !(ok && hi < 2)
					if got.HasPureInit != wantPure || got.HasImpureInit == wantPure || got.HasOpaqueInit != wantOpq ||
						got.DefinesIOMetaprogram == wantPure || got.ExecutesAmbientIO() != wantOpq || got.NeedsDirectNoCache() != wantOpq {
						t.Fatalf("I13 ctx src=%q: got %+v, want pure=%v opq=%v", src, got, wantPure, wantOpq)
					}
				}
			}
		}
		for _, al := range allocs {
			for _, arr := range []string{"←", "<-"} {
				for _, ty := range typs {
					for _, ar := range args {
						for _, tl := range tails {
							src := kw + " r" + ty.s + " " + arr + " " + al.s + " " + ar.s + tl.s
							got, wantPure := AnalyzeSource([]byte(src)), al.ok && ty.ok && ar.ok && tl.ok
							if got.HasPureInit != wantPure || got.HasImpureInit == wantPure || got.HasOpaqueInit == wantPure || got.ExecutesAmbientIO() == wantPure {
								t.Fatalf("I13 alloc src=%q: got %+v, want pure=%v", src, got, wantPure)
							}
						}
					}
				}
			}
		}
		for _, u := range unnamed {
			for _, tl := range tails {
				for ei, ex := range []string{"", "def p := IO.FS.readFile \"a\"\n", "def e := IO.getEnv \"K\"\n"} {
					src := ex + kw + " " + u.s + tl.s
					got, wantOpq := AnalyzeSource([]byte(src)), !(u.ok && tl.ok)
					wantExec, wantNoCache := wantOpq || ei == 1, wantOpq || ei > 0
					if got.HasPureInit || !got.HasImpureInit || got.HasOpaqueInit != wantOpq || !got.DefinesIOMetaprogram || got.ExecutesAmbientIO() != wantExec || got.NeedsDirectNoCache() != wantNoCache {
						t.Fatalf("I13 unnamed src=%q: got %+v, want opq=%v exec=%v nocache=%v", src, got, wantOpq, wantExec, wantNoCache)
					}
				}
			}
		}
	}
	for _, tc := range []formalCase{
		{"@[init f] opaque x : Unit\n", true}, {"@[builtin_init f] opaque x : Unit\n", true}, {"@[inline, init f] opaque x : Unit\n", true},
		{"attribute [init f] x\n", true}, {"attribute\n  [init f] x\n", true}, {"@[inline] def x := 1\n", false}, {"@[extern \"c\"] opaque x : Unit\n", false},
	} {
		if got := AnalyzeSource([]byte(tc.s)); got.HasImpureInit != tc.ok || got.HasOpaqueInit != tc.ok || got.ExecutesAmbientIO() != tc.ok || got.NeedsDirectNoCache() != tc.ok {
			t.Fatalf("I13 attr src=%q: got %+v, want init=%v", tc.s, got, tc.ok)
		}
	}
}
