import Lean
import Worker.Crypto
import Worker.SyntaxHash

namespace LeanFastWorker

open Lean Elab Command

private def isStubSafeModuleLinter (n : Name) : Bool :=
  let u := (Lean.privateToUserName? n).getD n
  u == `Mathlib.Linter.Style.missingEnd.missingEndLinter ||
  u == `Mathlib.Linter.privateModule ||
  u == `ImportGraph.Shake.minImportsModuleLinter

def canonicalLinterName (n : Name) : Name :=
  (Lean.privateToUserName? n).getD n

private def auditedPureCommandLinters : NameSet :=
  [
    `Batteries.Linter.UnreachableTactic.unreachableTacticLinter,
    `Batteries.Linter.UnnecessarySeqFocus.unnecessarySeqFocusLinter,
    `Mathlib.Linter.AuxLemma.auxLemmaLinter,
    `Mathlib.Linter.CommandRanges.commandRangesLinter,
    `Mathlib.Linter.declTypeLinter,
    `Mathlib.Linter.Style.deprecatedSyntaxLinter,
    `Mathlib.Linter.DocPrime.docPrimeLinter,
    `Mathlib.Linter.Style.docStringLinter,
    `Mathlib.Linter.Style.moduleDocVersoLinter,
    `Mathlib.Linter.EmptyLine.emptyLineLinter,
    `Mathlib.Linter.Flexible.flexibleLinter,
    `Mathlib.Linter.HashCommandLinter.hashCommandLinter,
    `Mathlib.Linter.haveLet.haveLetLinter,
    `Mathlib.Linter.Style.Header.headerLinter,
    `Mathlib.Tactic.Linter.internalConstructor,
    `Mathlib.Linter.DupNamespaceLinter.dupNamespace,
    `Mathlib.Linter.Style.multiGoal.multiGoalLinter,
    `Mathlib.Linter.Style.oldObtainLinter,
    `Mathlib.Linter.PPRoundtrip.ppRoundtrip,
    `Mathlib.Linter.Style.setOption.setOptionLinter,
    `Mathlib.Linter.Style.cdotLinter,
    `Mathlib.Linter.Style.dollarSyntax.dollarSyntaxLinter,
    `Mathlib.Linter.Style.lambdaSyntax.lambdaSyntaxLinter,
    `Mathlib.Linter.Style.longFile.longFileLinter,
    `Mathlib.Linter.Style.longLine.longLineLinter,
    `Mathlib.Linter.Style.nameCheck.doubleUnderscore,
    `Mathlib.Linter.Style.openClassical.openClassicalLinter,
    `Mathlib.Linter.Style.extendedBinder.extendedBinderLinter,
    `Mathlib.Linter.UnusedTactic.unusedTacticLinter,
    `Mathlib.Linter.DoubleImports.upstreamableDeclLinter,
    `Mathlib.Linter.Style.Whitespace.whitespaceLinter,
    `Mathlib.TacticAnalysis.tacticAnalysis,
    `Mathlib.Linter.CountHeartbeats.countHeartbeatsLinter
  ].foldl (fun s n => s.insert n) {}

def isMinImportsActive (env : Environment) (opts : Options) : Bool :=
  let lo : Linter.LinterOptions := {
    toOptions := opts
    linterSets := (Linter.linterSetsExt.getState env).merged
  }
  Linter.getLinterValue { name := `linter.minImports, defValue := false } lo

private def isTaintingKeywordAtom (v : String) : Bool :=
  v == "initialize" ||
  v == "builtin_initialize" ||
  v == "register_option" ||
  v == "register_builtin_option" ||
  v == "register_linter_set" ||
  v == "register_simp_attr" ||
  v == "register_label_attr" ||
  v == "#reset_min_imports" ||
  v == "#import_bumps"

-- These mutate or accumulate process-global `IO.Ref` state that outlives snapshots
-- (including `linter.minImports` via `register_linter_set` aliases).
partial def cmdTouchesProcessGlobalRefs
    (env : Environment) (opts : Options) (stx : Syntax) : Bool := Id.run do
  if stx.isOfKind ``Parser.Command.in && stx.getNumArgs == 3 then
    let c1 := stx[0]
    let c2 := stx[2]
    if c1.isOfKind ``Parser.Command.set_option then
      let opts' := applySetOptionStx opts c1
      return isMinImportsActive env opts' || cmdTouchesProcessGlobalRefs env opts' c2
    return cmdTouchesProcessGlobalRefs env opts c1 || cmdTouchesProcessGlobalRefs env opts c2
  if stx.isOfKind ``Parser.Command.withExporting && stx.getNumArgs >= 2 then
    return cmdTouchesProcessGlobalRefs env opts stx[1]
  if stx.isOfKind ``Parser.Command.set_option then
    return isMinImportsActive env (applySetOptionStx opts stx)
  if (stx.find? fun s =>
      (s.isOfKind ``Parser.Term.set_option || s.isOfKind ``Parser.Tactic.set_option) &&
      isMinImportsActive env (applySetOptionStx opts s)).isSome then
    return true
  let ks := stx.getKind.toString
  if ks.endsWith ".initialize" ||
     ks.endsWith ".register_option" ||
     ks.endsWith ".register_builtin_option" ||
     ks.endsWith ".register_linter_set" ||
     ks.endsWith ".register_simp_attr" ||
     ks.endsWith ".register_label_attr" then
    return true
  for a in stx.getArgs do
    match a with
    | .atom _ v =>
      if isTaintingKeywordAtom v then return true
    | .node _ nk nargs =>
      if nk != ``Parser.Command.declModifiers then
        for na in nargs do
          if let .atom _ v := na then
            if isTaintingKeywordAtom v then return true
    | _ => pure ()
  return false

def shouldBypassProofCache
    (coreCmdLinters : NameSet) (env : Environment) (opts : Options) : IO Bool := do
  for l in (← Command.lintersRef.get) do
    let canon := canonicalLinterName l.name
    if coreCmdLinters.contains canon || auditedPureCommandLinters.contains canon then
      pure ()
    else if canon == `Mathlib.Linter.MinImports.minImportsLinter then
      if isMinImportsActive env opts then
        return true
    else
      return true
  if !(← Command.statefulLintersRef.get).isEmpty then
    return true
  for m in (← Command.moduleLintersRef.get) do
    if !isStubSafeModuleLinter m.name then
      return true
  return false

end LeanFastWorker
