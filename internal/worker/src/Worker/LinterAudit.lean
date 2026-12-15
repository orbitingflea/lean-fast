import Lean
import Worker.Crypto
import Worker.Hashing

namespace LeanFastWorker

open Lean Elab Command

structure LinterBaseline where
  coreCmdLinters            : NameSet
  initCmdLinters            : NameSet
  initStatefulCount         : Nat
  auditedHeaderStatefulOnly : Bool := false
  initModLinters            : NameSet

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
      | some art => pure (art.oleanParts (inServer := true))
      | none => do
        let path ← Lean.findOLean headerStatefulModuleName
        pure #[path, OLeanLevel.server.adjustFileName path, OLeanLevel.private.adjustFileName path]
    unless paths.size == 3 do return false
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
-- no other stateful linter can be registered. `Main.lean` keeps `wasFirstPostHeader`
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

private def isStubSafeModuleLinter (n : Name) : Bool :=
  let u := (Lean.privateToUserName? n).getD n
  u == `Mathlib.Linter.Style.missingEnd.missingEndLinter ||
  u == `Mathlib.Linter.privateModule ||
  u == `ImportGraph.Shake.minImportsModuleLinter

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

structure LinterAuditResult where
  bypassProofCache  : Bool := false
  detectedExclusive : Bool := false
  addedAfterInit    : Bool := false
  notices           : Array String := #[]

def auditRuntimeLinters
    (warm : LinterBaseline) (env : Environment) (opts : Options) : IO LinterAuditResult := do
  let cmdLinters ← Command.lintersRef.get
  let statefulLinters ← Command.statefulLintersRef.get
  let modLinters ← Command.moduleLintersRef.get
  let mut bypass := false
  let mut exclusive := false
  let mut addedAfter := false
  let mut unknownCmdNames : Array String := #[]
  let mut unknownSeen : NameSet := {}
  let mut unsafeModNames : Array String := #[]
  for l in cmdLinters do
    let canon := canonicalLinterName l.name
    if warm.coreCmdLinters.contains canon || auditedPureCommandLinters.contains canon then
      pure ()
    else if canon == `Mathlib.Linter.MinImports.minImportsLinter then
      if isMinImportsActive env opts then
        bypass := true
    else
      bypass := true
      exclusive := true
      if !warm.initCmdLinters.contains canon then
        addedAfter := true
      if !unknownSeen.contains canon then
        unknownSeen := unknownSeen.insert canon
        unknownCmdNames := unknownCmdNames.push canon.toString
  let hasUnknownStateful :=
    !statefulLinters.isEmpty &&
    !(warm.auditedHeaderStatefulOnly && statefulLinters.size == 1 && warm.initStatefulCount == 1)
  if hasUnknownStateful then
    bypass := true
    exclusive := true
    if statefulLinters.size > warm.initStatefulCount then
      addedAfter := true
  let mut modSeen : NameSet := {}
  for m in modLinters do
    if !isStubSafeModuleLinter m.name then
      bypass := true
      exclusive := true
      if !warm.initModLinters.contains m.name then
        addedAfter := true
      let cn := canonicalLinterName m.name
      if !modSeen.contains cn then
        modSeen := modSeen.insert cn
        unsafeModNames := unsafeModNames.push cn.toString
  let mut notices : Array String := #[]
  if !unknownCmdNames.isEmpty then
    let joined := ", ".intercalate (unknownCmdNames.qsort (· < ·)).toList
    notices := notices.push s!"unrecognized Lean command linter(s) disabled theorem proof-cache skipping: {joined}"
  if hasUnknownStateful then
    notices := notices.push "stateful Lean command linter(s) disabled theorem proof-cache skipping"
  if !unsafeModNames.isEmpty then
    let joined := ", ".intercalate (unsafeModNames.qsort (· < ·)).toList
    notices := notices.push s!"unrecognized Lean module linter(s) disabled theorem proof-cache skipping: {joined}"
  return { bypassProofCache := bypass, detectedExclusive := exclusive, addedAfterInit := addedAfter, notices }


end LeanFastWorker
