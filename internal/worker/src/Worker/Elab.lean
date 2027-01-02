import Lean
import Worker.Crypto
import Worker.EnvHash
import Worker.ElabDeps

namespace LeanFastWorker

open Lean Elab Command Parser Language

private structure ActiveCancelTasks where
  nextId : Nat := 1
  active : Std.HashMap Nat (Array (SnapshotTask SnapshotTree)) := {}

-- Lean 4.36 runs each `Elab.async` body under a fresh child `IO.CancelToken` stored on
-- `SnapshotTask.cancelTk?`; tracking in-flight `SnapshotTask` arrays by id lets `cancel`
-- interrupt nested tactic/kernel tasks via `SnapshotTask.cancelRec` without retaining finished
-- snapshot trees past Phase 2 draining.
structure RequestCancelState where
  token : IO.CancelToken
  state : Std.Mutex ActiveCancelTasks

def RequestCancelState.new : BaseIO RequestCancelState := do
  return { token := ← IO.CancelToken.new, state := ← Std.Mutex.new {} }

def RequestCancelState.isSet (cs : RequestCancelState) : BaseIO Bool :=
  cs.token.isSet

def RequestCancelState.register (cs : RequestCancelState)
    (tasks : Array (SnapshotTask SnapshotTree)) : BaseIO Nat := do
  if tasks.isEmpty then
    return 0
  let (id, shouldCancel) ← cs.state.atomically do
    if (← cs.token.isSet) then
      return (0, true)
    let st ← get
    let id := st.nextId
    set ({ nextId := id + 1, active := st.active.insert id tasks } : ActiveCancelTasks)
    return (id, false)
  if shouldCancel then
    for t in tasks do
      t.cancelRec
  return id

def RequestCancelState.release (cs : RequestCancelState) (id : Nat) : BaseIO Unit := do
  if id == 0 then
    return
  cs.state.atomically do
    modify fun (st : ActiveCancelTasks) => { st with active := st.active.erase id }

def RequestCancelState.trigger (cs : RequestCancelState) : BaseIO Unit := do
  cs.token.set
  let batches ← cs.state.atomically do
    let st ← get
    set ({ st with active := {} } : ActiveCancelTasks)
    return st.active.toArray.map Prod.snd
  for batch in batches do
    for t in batch do
      t.cancelRec

structure RawCmdRun where
  elabDeps       : Task (Except IO.Error ElabDeps)
  syncInfoConsts : Array Name := #[]
  syncMsgs       : Array Message
  syncErr        : Bool
  cancelId       : Nat
  snapTasks      : Array (SnapshotTask SnapshotTree)
  cqTasks        : Array (Task (Array Linter.CodeQualityLogEntry))

-- Match stock `lean` (`internal.cmdlineSnapshots := true` in `Lean.Language.Lean`): pass
-- `snap? := none` so Lean does not retain LSP incremental `TacticParsedSnapshot` trees across
-- every tactic step; `Elab.async` diagnostics, traces, linters, and kernel checks are still
-- logged into `st.snapshotTasks`, and `InfoTree` remains enabled on `Command.State.infoState`.
private def runCmdInIsolatedStreams
    (ictx : Parser.InputContext) (cmdState : Command.State)
    (beginPos : String.Pos.Raw) (cancelSt : RequestCancelState)
    (act : CommandElabM Unit) : IO (Command.State × String) := do
  let scope := cmdState.scopes.head!
  let cmdStateRef ← IO.mkRef {
    cmdState with
    messages := .empty
    traceState := {}
    snapshotTasks := #[]
    codeQualityEntryTasks := #[]
  }
  let cmdCtx : Command.Context := {
    fileName := ictx.fileName
    fileMap := ictx.fileMap
    cmdPos := beginPos
    snap? := none
    cancelTk? := some cancelSt.token
  }
  let (isoOut, _) ←
    IO.FS.withIsolatedStreams (isolateStderr := Core.stderrAsMessages.get scope.opts) do
      EIO.toBaseIO <| Command.withLoggingExceptions (do let _ ← getResetInfoTrees; act) cmdCtx cmdStateRef
  return (← cmdStateRef.get, isoOut)

private def resetCmdTransientState (st : Command.State) : Command.State :=
  { st with
    messages := .empty
    traceState := {}
    snapshotTasks := #[]
    codeQualityEntryTasks := #[]
    infoState := { enabled := st.infoState.enabled } }

def elabOneCmdAsync
    (ictx : Parser.InputContext) (cmdState : Command.State)
    (beginPos : String.Pos.Raw) (stx : Syntax) (cancelSt : RequestCancelState)
    (moduleLinterPriorCmds? : Option (Array Syntax) := none)
    (collectDeps := false)
    (collectSyncConsts := false) :
    IO (Command.State × RawCmdRun) := do
  let (st, isoOut) ← runCmdInIsolatedStreams ictx cmdState beginPos cancelSt do
    Command.elabCommandTopLevel stx
    if let some priorCmds := moduleLinterPriorCmds? then
      Command.runModuleLintersAsync priorCmds
  let cancelId ← cancelSt.register st.snapshotTasks
  let mut syncLog := st.messages
  if !isoOut.isEmpty then
    syncLog := syncLog.add {
      fileName := ictx.fileName
      severity := .information
      pos := ictx.fileMap.toPosition beginPos
      data := isoOut
    }
  let syncInfoConsts :=
    if collectSyncConsts then
      collectSyncInfoConsts st.infoState.trees
    else
      #[]
  let elabDeps ← if collectDeps && !syncLog.hasErrors then
      IO.mapTask collectElabDeps st.infoState.substituteLazy
    else pure (Task.pure (.ok {}))
  return (resetCmdTransientState st, {
    elabDeps
    syncInfoConsts
    syncMsgs := syncLog.toArray
    syncErr := syncLog.hasErrors
    cancelId
    snapTasks := st.snapshotTasks
    cqTasks := st.codeQualityEntryTasks
  })

def drainRawCmdRun (r : RawCmdRun) : BaseIO (Array Message × Bool) := do
  let mut hasErr := r.syncErr
  let mut outMsgs := r.syncMsgs
  for t in r.snapTasks do
    for s in t.get.getAll do
      if s.diagnostics.msgLog.hasErrors then
        hasErr := true
      outMsgs := outMsgs ++ s.diagnostics.msgLog.toArray
  if !hasErr && outMsgs.any (·.severity == .error) then
    hasErr := true
  return (outMsgs, hasErr)

-- Calls `Command.elabCommand` rather than `elabCommandTopLevel` so `runLintersAsync` never runs on
-- the `proofAsSorry`-stubbed body (which would synthesize false unused-variable warnings on
-- proof-only binders and section variables); any true body diagnostics replay from `rec.diags`.
def elabStubCmdSync
    (ictx : Parser.InputContext) (cmdState : Command.State)
    (beginPos : String.Pos.Raw) (stx : Syntax) (cancelSt : RequestCancelState) :
    IO (Command.State × Bool) := do
  let (st, _) ← runCmdInIsolatedStreams ictx cmdState beginPos cancelSt (Command.elabCommand stx)
  let mut hasErr := st.messages.hasErrors
  if !st.snapshotTasks.isEmpty then
    if hasErr then
      for t in st.snapshotTasks do
        t.cancelRec
    else
      let cancelId ← cancelSt.register st.snapshotTasks
      try
        for t in st.snapshotTasks do
          for s in t.get.getAll do
            if s.diagnostics.msgLog.hasErrors then
              hasErr := true
      finally
        cancelSt.release cancelId
  return ({ resetCmdTransientState st with prevLinterStates := cmdState.prevLinterStates }, hasErr)

def isSorryMessage (m : Message) : Bool :=
  m.data.hasTag (· == `hasSorry)

private def msgSeverityStr : MessageSeverity → String
  | .error => "error"
  | .warning => "warning"
  | .information => "information"

def msgToJson (m : Message) : BaseIO Json := do
  let body ← m.data.toString
  let full := if m.caption.isEmpty then body else m.caption ++ ":\n" ++ body
  return Json.mkObj [
    ("file", Json.str m.fileName),
    ("line", toJson m.pos.line),
    ("col", toJson m.pos.column),
    ("severity", Json.str (msgSeverityStr m.severity)),
    ("is_sorry", Json.bool (isSorryMessage m)),
    ("message", Json.str full)
  ]

def mkFileErrorDiagJson (fileName msg : String) : Json :=
  Json.mkObj [
    ("file", Json.str fileName),
    ("line", toJson (1 : Nat)),
    ("col", toJson (0 : Nat)),
    ("severity", Json.str "error"),
    ("is_sorry", Json.bool false),
    ("message", Json.str msg)
  ]

def withTopScopeOpts (st : Command.State) (f : Options → Options) : Command.State :=
  match st.scopes with
  | [] => st
  | sc :: rest => { st with scopes := { sc with opts := f sc.opts } :: rest }

def applyStubReplayOpts (stubSuppress : Array (Name × DataValue)) (o : Options) : Options := Id.run do
  let mut out := o
  for (k, v) in stubSuppress do
    out := out.insert k v
  return out

private def constInfoHasSorry (cinfo : ConstantInfo) : Bool :=
  cinfo.type.hasSorry || (constInfoExtraExprs cinfo).any (·.hasSorry) ||
    match cinfo with
    | .thmInfo v => v.value.hasSorry
    | _ => false

def findTopOwner? (topSet : NameSet) (n : Name) : Option Name :=
  let findIn (cand : Name) : Option Name := Id.run do
    let mut cur := cand
    while !cur.isAnonymous do
      if topSet.contains cur then
        return some cur
      cur := cur.getPrefix
    return none
  match findIn n with
  | some o => some o
  | none => (Lean.privateToUserName? n).bind findIn

-- Structural and WF `mutual` theorems lower body proofs into helper constants (`mr1._f`,
-- `wf1._mutual`, private `_proof_N`) while leaving the wrapper theorem's own value `sorryAx`-free;
-- resolving each `sorryAx`-bearing constant upward into `addedTop` isolates the exact sorry subset.
def collectCmdSorryOwners
    (addedTop : Array AsyncConstantInfo)
    (addedFull : Array ConstantInfo)
    (cmdHadSorryMsg : Bool) : Array Name := Id.run do
  let topSet : NameSet := addedTop.foldl (fun s a => s.insert a.name) {}
  let mut hitTop : NameSet := {}
  let mut extra : Array Name := #[]
  let mut extraSeen : NameSet := {}
  let mut unattributedSorry := false
  for ci in addedFull do
    if constInfoHasSorry ci then
      match findTopOwner? topSet ci.name with
      | some owner => hitTop := hitTop.insert owner
      | none =>
        if addedTop.isEmpty then
          if !extraSeen.contains ci.name then
            extraSeen := extraSeen.insert ci.name
            extra := extra.push ci.name
        else
          unattributedSorry := true
  let mut out : Array Name := #[]
  for a in addedTop do
    if hitTop.contains a.name then
      out := out.push a.name
  if out.isEmpty && (unattributedSorry || cmdHadSorryMsg) then
    if let some a0 := addedTop[0]? then
      out := out.push a0.name
  return out ++ extra

inductive RawSemOptVal where
  | bool (v : Bool)
  | int (v : Int)
  | str (v : String)
  deriving BEq, Repr, Inhabited

def parseRawSemOptJson (j : Json) : Except String (String × RawSemOptVal) := do
  let nameStr ← (← j.getObjVal? "name").getStr?
  let valJ ← j.getObjVal? "value"
  match valJ with
  | .bool b => return (nameStr, .bool b)
  | .str s => return (nameStr, .str s)
  | .num n =>
    if n.exponent == 0 then
      return (nameStr, .int n.mantissa)
    else
      throw s!"unsupported float option {nameStr}"
  | _ => throw s!"unsupported option value for {nameStr}"

private def isWeakOptKey (name : Name) : Bool :=
  name.getRoot == `weak && name != `weak

private def resolveOneSemOpt
    (optDecls : OptionDecls) (treatAllAsWeak : Bool)
    (opts : Options) (name : Name) (rawVal : RawSemOptVal) : Except String Options := do
  let isWeak := treatAllAsWeak || isWeakOptKey name
  let canon := if isWeakOptKey name then name.replacePrefix `weak Name.anonymous else name
  match optDecls.find? canon with
  | none =>
    if isWeak then
      return opts
    throw s!"invalid -D parameter, unknown configuration option '{canon}'"
  | some decl =>
    match decl.defValue, rawVal with
    | .ofName _, _ | .ofSyntax _, _ =>
      throw s!"invalid -D parameter, configuration option '{canon}' cannot be set in the command line, use set_option command"
    | .ofBool _, .bool b => return opts.insert canon (.ofBool b)
    | .ofNat _, .int i =>
      if i >= 0 then
        return opts.insert canon (.ofNat i.toNat)
      throw s!"invalid -D parameter, invalid configuration option '{canon}' value, nonnegative integer expected"
    | .ofInt _, .int i => return opts.insert canon (.ofInt i)
    | .ofString _, .str s => return opts.insert canon (.ofString s)
    | _, _ =>
      if treatAllAsWeak then
        return opts
      throw s!"invalid -D parameter, invalid configuration option '{canon}' value, type mismatch"

-- Lean's `reparseOptions` overrides `weak.X` with explicit `X` regardless of `-D` order; applying
-- `weak.*` entries in Pass 1 and explicit entries in Pass 2 matches that invariant deterministically.
def resolveSemanticOpts
    (optDecls : OptionDecls) (treatAllAsWeak : Bool)
    (base : Options) (rawOpts : Array (String × RawSemOptVal)) : Options × Array String := Id.run do
  let parsed := rawOpts.map fun (nm, rv) => (parseLeanName nm (parseNumeric := true), rv)
  let mut o := base
  let mut errs : Array String := #[]
  for (name, rv) in parsed do
    if isWeakOptKey name then
      match resolveOneSemOpt optDecls treatAllAsWeak o name rv with
      | .ok o' => o := o'
      | .error e => errs := errs.push e
  for (name, rv) in parsed do
    if !isWeakOptKey name then
      match resolveOneSemOpt optDecls treatAllAsWeak o name rv with
      | .ok o' => o := o'
      | .error e => errs := errs.push e
  return (o, errs)

def buildStubSuppressEntries (optDecls : OptionDecls) : Array (Name × DataValue) := Id.run do
  let mut pairs : Array (Name × DataValue) := #[
    (`Elab.async, .ofBool false),
    (`debug.proofAsSorry, .ofBool true),
    (`warningAsError, .ofBool false),
    (`linter.all, .ofBool false),
    (`warn.sorry, .ofBool false)
  ]
  for (name, decl) in optDecls.toList do
    if (`linter).isPrefixOf name then
      match decl.defValue with
      | .ofBool _ => pairs := pairs.push (name, .ofBool false)
      | .ofNat _ => pairs := pairs.push (name, .ofNat 0)
      | _ => pure ()
    else if (`warn).isPrefixOf name then
      if decl.defValue matches .ofBool _ then
        pairs := pairs.push (name, .ofBool false)
  return pairs

def mkExploreOpts (resolvedSemOpts : Options) (writeIr verifyCodegen : Bool) : Options :=
  -- Never set `debug.skipKernelTC`: `decide +kernel` and unchecked tactic assignments rely on the
  -- kernel as their sole check.
  let needCompile := writeIr || verifyCodegen || !Compiler.compiler.postponeCompile.get resolvedSemOpts
  let o := Compiler.compiler.postponeCompile.set resolvedSemOpts (!needCompile)
  Elab.async.set o true

-- Writing into a sibling temp subdir then POSIX `rename`-replacing each artifact preserves filename
-- extensions needed by `writeModule` while keeping any live mmap of an older unlinked inode intact.
def emitModuleAtomically
    (finalEnv : Environment) (targetBase : System.FilePath)
    (writeIr : Bool) (reqId : Nat) : IO (Array String × Array String) := do
  let parentDir := targetBase.parent.getD "."
  let baseFileName := targetBase.fileName.getD "module.olean"
  IO.FS.createDirAll parentDir
  let pid ← IO.Process.getPID
  let tid ← IO.getTID
  let ns ← IO.monoNanosNow
  let tmpDir := parentDir / s!".tmp.mod.{pid}.{tid}.{reqId}.{ns}"
  IO.FS.createDirAll tmpDir
  try
    let tmpBase := tmpDir / baseFileName
    Lean.writeModule finalEnv tmpBase (writeIR := writeIr)
    let oleanPairs : Array (System.FilePath × System.FilePath) :=
      if finalEnv.header.isModule then #[
        (OLeanLevel.exported.adjustFileName tmpBase, OLeanLevel.exported.adjustFileName targetBase),
        (OLeanLevel.server.adjustFileName tmpBase, OLeanLevel.server.adjustFileName targetBase),
        (OLeanLevel.private.adjustFileName tmpBase, OLeanLevel.private.adjustFileName targetBase)
      ] else #[
        (tmpBase, targetBase)
      ]
    let irPairs : Array (System.FilePath × System.FilePath) :=
      if finalEnv.header.isModule && writeIr then #[
        (tmpBase.withExtension "ir.sig", targetBase.withExtension "ir.sig"),
        (tmpBase.withExtension "ir", targetBase.withExtension "ir")
      ] else #[]
    for (src, dst) in oleanPairs ++ irPairs do
      IO.FS.rename src dst
    return (oleanPairs.map (·.2.toString), irPairs.map (·.2.toString))
  finally
    try IO.FS.removeDirAll tmpDir catch _ => pure ()

structure WarmState where
  baseEnv           : Environment
  isModule          : Bool
  isPrelude         : Bool
  parsedImports     : Array Import
  toolchainDigest   : String
  externalEnvDigest : String
  resolvedSemOpts   : Options
  semOptErrors      : Array String
  stubSuppress              : Array (Name × DataValue)
  coreCmdLinters            : NameSet
  auditedHeaderStatefulOnly : Bool := false

end LeanFastWorker
