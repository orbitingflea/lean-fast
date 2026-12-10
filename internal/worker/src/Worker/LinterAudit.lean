import Lean
import Worker.Crypto
import Worker.Hashing

namespace LeanFastWorker

open Lean Elab Command

structure LinterBaseline where
  coreCmdLinters    : NameSet
  initCmdLinters    : NameSet
  initStatefulCount : Nat
  initModLinters    : NameSet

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
    `Mathlib.Linter.syntaxBasedLinter,
    `Mathlib.Linter.numericProjections,
    `Mathlib.Linter.LongDeclaration.checkLongDeclarations,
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
  let hasStateful := !statefulLinters.isEmpty
  if hasStateful then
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
  if hasStateful then
    notices := notices.push "stateful Lean command linter(s) disabled theorem proof-cache skipping"
  if !unsafeModNames.isEmpty then
    let joined := ", ".intercalate (unsafeModNames.qsort (· < ·)).toList
    notices := notices.push s!"unrecognized Lean module linter(s) disabled theorem proof-cache skipping: {joined}"
  return { bypassProofCache := bypass, detectedExclusive := exclusive, addedAfterInit := addedAfter, notices }


end LeanFastWorker
