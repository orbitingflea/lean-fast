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

private def headerStatefulModuleName : Name := `Mathlib.Tactic.Linter.Header
private def headerLinterCanonName : Name := `Mathlib.Linter.Style.Header.headerLinter

private partial def exprCallsHeaderRegisterStatefulLinter (e : Expr) : Bool :=
  match e with
  | .mdata _ body => exprCallsHeaderRegisterStatefulLinter body
  | .letE _ _ _ body _ => exprCallsHeaderRegisterStatefulLinter body
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConstOf ``Lean.Elab.Command.registerStatefulLinter then
      args.size == 5 &&
      args[0]!.isConstOf ``Bool &&
      args[1]!.isConstOf ``Unit &&
      args[2]!.isConstOf ``Bool.true &&
      args[4]!.getUsedConstants.any (fun c => canonicalLinterName c == headerLinterCanonName)
    else if fn.isConstOf ``Bind.bind && args.size >= 5 then
      exprCallsHeaderRegisterStatefulLinter args[4]!
    else if (fn.isConstOf ``SeqLeft.seqLeft || fn.isConstOf ``SeqRight.seqRight) && args.size >= 5 then
      exprCallsHeaderRegisterStatefulLinter args[4]!
    else if fn.isConstOf ``Functor.map && args.size >= 6 then
      exprCallsHeaderRegisterStatefulLinter args[5]!
    else
      false
  | _ => false

-- A normal import in a module hides private declarations, including anonymous
-- initializers. Inspect the same artifact chain without importing private names
-- into the environment that elaborates the user's code or executing initializers.
private def checkPrivateHeaderInit (arts : NameMap ImportArtifacts) (decl : Name) : IO Bool := do
  try
    let paths ← match arts.find? headerStatefulModuleName with
      | some art =>
        let ps := art.oleanParts (inServer := true)
        if ps.size == 3 then
          pure ps
        else if let some base := ps[0]? then
          pure #[base, OLeanLevel.server.adjustFileName base, OLeanLevel.private.adjustFileName base]
        else
          return false
      | none => do
        let base ← Lean.findOLean headerStatefulModuleName
        pure #[base, OLeanLevel.server.adjustFileName base, OLeanLevel.private.adjustFileName base]
    let parts ← Lean.readModuleDataParts paths
    let some (data, _) := parts.back? | return false
    let some (.defnInfo di) := data.constants.find? (·.name == decl) | return false
    return exprCallsHeaderRegisterStatefulLinter di.value
  catch _ =>
    return false

-- Pigeonhole verification for Mathlib's `Header.lean` stateful linter:
-- Lean core's `StatefulLinterEntry` carries no name field, so stateful linters remain
-- fail-closed except when:
-- 1. Zero stateful linters were registered before `processHeaderCore`,
-- 2. Exactly one stateful linter exists after `processHeaderCore`, and
-- 3. `Mathlib.Tactic.Linter.Header` is imported with an active comptime anonymous
--    `regularInitAttr` initializer that unconditionally calls `registerStatefulLinter`
--    with `(σ := Bool, τ := Unit, init := true)` and delegates to `headerLinter`.
-- Because that initializer unconditionally pushed >= 1 entry and the total count is 1,
-- no other stateful linter can be registered. `Check.lean` keeps `wasFirstPostHeader`
-- uncached so `headerLinter` always runs on the first non-`set_option` command, after
-- which `Header.lean`'s `atStart` state is permanently `false` (no-op).
def verifyAuditedHeaderStatefulOnly
    (baseEnv : Environment) (arts : NameMap ImportArtifacts)
    (preHeaderCount postHeaderCount : Nat) : IO Bool := do
  if preHeaderCount != 0 || postHeaderCount != 1 then return false
  let some idx := baseEnv.getModuleIdx? headerStatefulModuleName | return false
  let envPriv := baseEnv.setExporting false
  let entries := Lean.regularInitAttr.ext.getModuleEntries baseEnv idx
  let ir := Lean.regularInitAttr.ext.getModuleIREntries baseEnv idx
  for (decl, initDecl) in entries ++ ir.filter (!entries.contains ·) do
    unless initDecl.isAnonymous && Lean.getIRPhases baseEnv decl != .runtime do continue
    match envPriv.find? decl with
    | some (.defnInfo di) =>
      if exprCallsHeaderRegisterStatefulLinter di.value then return true
    | none =>
      if ← checkPrivateHeaderInit arts decl then return true
    | _ => continue
  return false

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
    `Mathlib.Linter.syntaxBasedLinter,
    `Mathlib.Linter.LongDeclaration.checkLongDeclarations,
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
    (coreCmdLinters : NameSet) (auditedHeaderStatefulOnly : Bool)
    (env : Environment) (opts : Options) : IO Bool := do
  for l in (← Command.lintersRef.get) do
    let canon := canonicalLinterName l.name
    if coreCmdLinters.contains canon || auditedPureCommandLinters.contains canon then
      pure ()
    else if canon == `Mathlib.Linter.MinImports.minImportsLinter then
      if isMinImportsActive env opts then
        return true
    else
      return true
  let statefulLinters ← Command.statefulLintersRef.get
  if !statefulLinters.isEmpty && !(auditedHeaderStatefulOnly && statefulLinters.size == 1) then
    return true
  for m in (← Command.moduleLintersRef.get) do
    if !isStubSafeModuleLinter m.name then
      return true
  return false

end LeanFastWorker
