import Lean
import Worker.Crypto
import Worker.Hashing
import Worker.ProofCache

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
  syncMsgs  : Array Message
  syncErr   : Bool
  cancelId  : Nat
  snapTasks : Array (SnapshotTask SnapshotTree)
  cqTasks   : Array (Task (Array Linter.CodeQualityLogEntry))

-- Match stock `lean` (`internal.cmdlineSnapshots := true` in `Lean.Language.Lean`): pass
-- `snap? := none` so Lean does not retain LSP incremental `TacticParsedSnapshot` trees across
-- every tactic step; `Elab.async` diagnostics, traces, linters, and kernel checks are still
-- logged into `st.snapshotTasks`, and `InfoTree` remains enabled on `Command.State.infoState`.
def elabOneCmdAsync
    (ictx : Parser.InputContext) (cmdState : Command.State)
    (beginPos : String.Pos.Raw) (stx : Syntax) (cancelSt : RequestCancelState)
    (moduleLinterPriorCmds? : Option (Array Syntax) := none) :
    IO (Command.State × RawCmdRun) := do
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
  let act : CommandElabM Unit := do
    let _ ← getResetInfoTrees
    Command.elabCommandTopLevel stx
    if let some priorCmds := moduleLinterPriorCmds? then
      Command.runModuleLintersAsync priorCmds
  let (isoOut, _) ←
    IO.FS.withIsolatedStreams (isolateStderr := Core.stderrAsMessages.get scope.opts) do
      EIO.toBaseIO <| Command.withLoggingExceptions act cmdCtx cmdStateRef
  let st ← cmdStateRef.get
  let cancelId ← cancelSt.register st.snapshotTasks
  let mut syncLog := st.messages
  if !isoOut.isEmpty then
    syncLog := syncLog.add {
      fileName := ictx.fileName
      severity := .information
      pos := ictx.fileMap.toPosition beginPos
      data := isoOut
    }
  let stAfter : Command.State := {
    st with
    messages := .empty
    traceState := {}
    snapshotTasks := #[]
    codeQualityEntryTasks := #[]
    infoState := { enabled := st.infoState.enabled }
  }
  return (stAfter, {
    syncMsgs := syncLog.toArray
    syncErr := syncLog.hasErrors
    cancelId := cancelId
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
  let act : CommandElabM Unit := do
    let _ ← getResetInfoTrees
    Command.elabCommand stx
  let _ ←
    IO.FS.withIsolatedStreams (isolateStderr := Core.stderrAsMessages.get scope.opts) do
      EIO.toBaseIO <| Command.withLoggingExceptions act cmdCtx cmdStateRef
  let st ← cmdStateRef.get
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
  return (
    { st with
      messages := .empty
      traceState := {}
      snapshotTasks := #[]
      codeQualityEntryTasks := #[]
      infoState := { enabled := st.infoState.enabled }
      prevLinterStates := cmdState.prevLinterStates },
    hasErr
  )

def isSorryMessage (m : Message) : Bool :=
  m.data.hasTag (· == `hasSorry)

private def msgSeverityStr : MessageSeverity → String
  | .error => "error"
  | .warning => "warning"
  | .information => "information"

def msgToJson (m : Message) : BaseIO Json := do
  let body ← m.data.toString
  let full := if m.caption.isEmpty then body else m.caption ++ ":\n" ++ body
  let ep := m.endPos.getD m.pos
  return Json.mkObj [
    ("file", Json.str m.fileName),
    ("line", toJson m.pos.line),
    ("col", toJson m.pos.column),
    ("end_line", toJson ep.line),
    ("end_col", toJson ep.column),
    ("severity", Json.str (msgSeverityStr m.severity)),
    ("is_sorry", Json.bool (isSorryMessage m)),
    ("message", Json.str full)
  ]

private def isTheoremSubDeclCore (thmSet : NameSet) : Name → Bool
  | .anonymous => false
  | .str p s =>
    (thmSet.contains p && (s.startsWith "_" || s.startsWith "match_")) || isTheoremSubDeclCore thmSet p
  | .num p _ => isTheoremSubDeclCore thmSet p

private def isTheoremSubDecl (thmSet : NameSet) (n : Name) : Bool :=
  isTheoremSubDeclCore thmSet n ||
    match Lean.privateToUserName? n with
    | some un => isTheoremSubDeclCore thmSet un
    | none => false

private def filterPrincipalDecls (decls : Array AsyncConstantInfo) : Array AsyncConstantInfo := Id.run do
  let mut thms : NameSet := {}
  for d in decls do
    if d.kind == .thm then
      thms := thms.insert d.name
  return decls.filter (fun d => !isTheoremSubDecl thms d.name)

-- Avoids `Environment.getLocalConstantInfos`, whose recursive `AsyncConst.aconsts` walk revisits
-- inherited sibling constants across definitions in `O(D * N)` time per call.
def collectNewMainDecls (preEnv postEnv : Environment) : Array AsyncConstantInfo := Id.run do
  if postEnv.constGen <= preEnv.constGen then
    return #[]
  let preGen := preEnv.constGen
  let envPriv := postEnv.setExporting false
  let pairs := postEnv.constAddedGens.foldl (init := (#[] : Array (Nat × AsyncConstantInfo))) fun acc n g =>
    if g > preGen && !Lean.isReservedName envPriv n then
      match envPriv.findAsync? n (skipRealize := true) with
      | some a =>
        if (envPriv.getModuleIdxFor? n).isNone then acc.push (g, a) else acc
      | none => acc
    else
      acc
  let sorted := pairs.qsort fun a b =>
    if a.1 != b.1 then a.1 < b.1 else Name.lt a.2.name b.2.name
  return filterPrincipalDecls (sorted.map (·.2))

def diffCheckedLocalConsts (preEnv postEnv : Environment) : Array ConstantInfo := Id.run do
  let preMap := preEnv.constants.map₂
  let postMap := postEnv.constants.map₂
  return postMap.foldl (init := #[]) fun acc n ci =>
    if preMap.contains n then acc else acc.push ci

def constInfoHasSorry (cinfo : ConstantInfo) : Bool :=
  cinfo.type.hasSorry || (constInfoExtraExprs cinfo).any (·.hasSorry) ||
    match cinfo with
    | .thmInfo v => v.value.hasSorry
    | _ => false

private def withTopScopeOpts (st : Command.State) (f : Options → Options) : Command.State :=
  match st.scopes with
  | [] => st
  | sc :: rest => { st with scopes := { sc with opts := f sc.opts } :: rest }

private def applyStubReplayOpts (stubSuppress : Array (Name × DataValue)) (o : Options) : Options := Id.run do
  let mut out := o
  for (k, v) in stubSuppress do
    out := out.insert k v
  return out

private def dehydrateCachedDiags?
    (ictx : Parser.InputContext) (anchorByte clampedEnd : Nat)
    (msgs : Array Message) : BaseIO (Option (Array CachedTheoremDiag)) := do
  let fmap := ictx.fileMap
  let mut out : Array CachedTheoremDiag := #[]
  for m in msgs do
    if m.severity == .error then
      return none
    if m.isSilent then
      continue
    if m.fileName != ictx.fileName || m.pos.line < 1 then
      return none
    let rawPos := fmap.ofPosition m.pos
    if fmap.toPosition rawPos != m.pos ||
       rawPos.byteIdx < anchorByte || rawPos.byteIdx > clampedEnd then
      return none
    let relEnd ← match m.endPos with
      | none => pure none
      | some ep =>
        if ep.line < 1 then
          return none
        let rawEnd := fmap.ofPosition ep
        if fmap.toPosition rawEnd != ep ||
           rawEnd.byteIdx < anchorByte || rawEnd.byteIdx > clampedEnd then
          return none
        pure (some (rawEnd.byteIdx - anchorByte))
    let txt ← m.data.toString
    out := out.push {
      relPosByte := rawPos.byteIdx - anchorByte
      relEndByte := relEnd
      severity := m.severity
      caption := m.caption
      isSorry := isSorryMessage m
      isLinter := m.data.isLinterMessage
      msgKind := m.data.kind
      text := txt
    }
  return some out

private def rehydrateCachedDiag
    (ictx : Parser.InputContext) (anchorByte : Nat) (d : CachedTheoremDiag) : Message :=
  let fmap := ictx.fileMap
  let pos := fmap.toPosition ⟨anchorByte + d.relPosByte⟩
  let endPos := d.relEndByte.map fun r => fmap.toPosition ⟨anchorByte + r⟩
  let md0 : MessageData := m!"{d.text}"
  let md1 := if d.isSorry then MessageData.tagged `hasSorry md0 else md0
  let md2 := if d.isLinter then MessageData.tagged Linter.linterMessageTag md1 else md1
  let md := if d.msgKind.isAnonymous then md2 else MessageData.tagged d.msgKind md2
  {
    fileName := ictx.fileName
    pos := pos
    endPos := endPos
    severity := d.severity
    caption := d.caption
    data := md
  }

-- Replays `stx` synchronously under `debug.proofAsSorry = true`, validating zero errors and exact
-- `O(1)` post-elaboration `(constGen, name, levelParams, typeHash)` agreement on `rec.addedDecls`.
def tryReplayCachedTheorem
    (ictx : Parser.InputContext) (preState : Command.State)
    (beginPos : String.Pos.Raw) (anchorByte : Nat) (stx : Syntax) (mainMod : Name)
    (stubSuppress : Array (Name × DataValue))
    (localModIdxs : Std.HashSet ModuleIdx) (memoRef : IO.Ref MerkleState)
    (reservedAuxNames : NameSet)
    (recs : Array ProofCacheRecord) (cancelTk : RequestCancelState) :
    IO (Option (Command.State × ProofCacheRecord × Array Message)) := do
  let envPriv := preState.env.setExporting false
  let envPub := preState.env.setExporting true
  let preGen := preState.env.constGen
  for rec in recs do
    if rec.addedDecls.isEmpty then continue
    let some auxDecls := rec.auxDecls? | continue
    if rec.addedDecls.any (fun d => isForeignPrivateDecl mainMod d.name) then continue
    if rec.addedDecls.any (fun d => (envPriv.findAsync? d.name (skipRealize := true)).isSome) then continue
    if auxDecls.any (fun a => !Lean.isReservedName envPriv a.name && (isForeignPrivateDecl mainMod a.name || reservedAuxNames.contains a.name || (envPriv.findAsync? a.name (skipRealize := true)).isSome)) then continue
    let mut depsMatch := true
    for (depName, expectedHex) in rec.depSigs do
      match ← computeMerkleConstSig envPriv envPub localModIdxs memoRef depName with
      | some actual =>
        if bytesToHex actual != expectedHex then
          depsMatch := false
          break
      | none =>
        depsMatch := false
        break
    unless depsMatch do continue
    if (← cancelTk.isSet) then return none

    let stubState := withTopScopeOpts preState (applyStubReplayOpts stubSuppress)
    let origScopeOpts := preState.scopes.head!.opts
    let (stAfter, hasErr) ← elabStubCmdSync ictx stubState beginPos stx cancelTk
    if hasErr || (← cancelTk.isSet) then continue

    let envAfterPriv := stAfter.env.setExporting false
    let postGen := stAfter.env.constGen
    if postGen < preGen + rec.addedDecls.size then continue

    let mut sigsMatch := true
    let mut seenExp : NameSet := {}
    for exp in rec.addedDecls do
      if seenExp.contains exp.name || stAfter.env.constAddedGen exp.name <= preGen then
        sigsMatch := false
        break
      seenExp := seenExp.insert exp.name
      match envAfterPriv.findAsync? exp.name (skipRealize := true) with
      | some a =>
        let sv := a.toConstantVal
        if a.kind != .thm || sv.levelParams != exp.levelParams ||
           sv.type.hasSorry || exprStructHex sv.type != exp.typeHex then
          sigsMatch := false
          break
      | none =>
        sigsMatch := false
        break
    if sigsMatch && postGen != preGen + rec.addedDecls.size then
      let hasUnexpected := stAfter.env.constAddedGens.foldl (init := false) fun bad n g =>
        if bad || g <= preGen || seenExp.contains n then
          bad
        else if (envAfterPriv.getModuleIdxFor? n).isSome || Lean.isReservedName envAfterPriv n || isTheoremSubDecl seenExp n then
          false
        else
          (envAfterPriv.findAsync? n (skipRealize := true)).isSome
      if hasUnexpected then
        sigsMatch := false
    unless sigsMatch do continue

    let restoredState := withTopScopeOpts stAfter (fun _ => origScopeOpts)
    let finalMsgs := rec.diags.map (rehydrateCachedDiag ictx anchorByte)
    return some (restoredState, rec, finalMsgs)
  return none

private def findTopOwner? (topSet : NameSet) (n : Name) : Option Name :=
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

private def dedupSortNames (xs : Array Name) : Array Name := Id.run do
  let sorted := xs.qsort Name.lt
  let mut out : Array Name := Array.emptyWithCapacity sorted.size
  for x in sorted do
    if out.back? != some x then
      out := out.push x
  return out

structure AxiomCollectorState where
  memo     : NameMap (Array Name) := {}
  visiting : NameSet := {}

private partial def collectDeclAxiomsMemo
    (envPriv : Environment) (localAxiomOverlay : NameMap (Array Name))
    (stRef : IO.Ref AxiomCollectorState) (c : Name) : BaseIO (Array Name) := do
  if let some ov := localAxiomOverlay.find? c then
    return ov
  let st ← stRef.get
  if let some cached := st.memo.find? c then
    return cached
  if st.visiting.contains c then
    return #[]
  stRef.modify fun s => { s with visiting := s.visiting.insert c }
  let collectExprs (exprs : Array Expr) : BaseIO (Array Name) := do
    let mut seen : NameSet := {}
    let mut acc : Array Name := #[]
    for ex in exprs do
      for d in ex.getUsedConstants do
        if !seen.contains d then
          seen := seen.insert d
          let sub ← collectDeclAxiomsMemo envPriv localAxiomOverlay stRef d
          for ax in sub do
            acc := acc.push ax
    return dedupSortNames acc
  let res ←
    if (envPriv.getModuleIdxFor? c).isSome then
      pure <| dedupSortNames (@Lean.collectAxioms (ReaderT Environment Id) _ ⟨read, fun _ => pure ()⟩ c envPriv)
    else
      match envPriv.checked.get.find? c with
      | some (.axiomInfo v) =>
        if c == `Lean.ofReduceBool || c == `Lean.ofReduceNat then
          pure #[c]
        else
          let rest ← collectExprs #[v.type]
          pure (dedupSortNames (#[v.name] ++ rest))
      | some (.defnInfo v) => collectExprs #[v.type, v.value]
      | some (.thmInfo v) => collectExprs #[v.type, v.value]
      | some (.opaqueInfo v) => collectExprs #[v.type, v.value]
      | some (.inductInfo v) => collectExprs #[v.type]
      | some (.ctorInfo v) => collectExprs #[v.type]
      | some (.recInfo v) => collectExprs (#[v.type] ++ v.rules.toArray.map (·.rhs))
      | some (.quotInfo _) => pure #[]
      | none =>
        match envPriv.findAsync? c (skipRealize := true) with
        | some a => collectExprs #[a.toConstantVal.type]
        | none => pure #[]
  stRef.modify fun s => { memo := s.memo.insert c res, visiting := s.visiting.erase c }
  return res

def buildTheoremCacheRecord?
    (ictx : Parser.InputContext)
    (anchorByte clampedEnd : Nat)
    (preEnv postEnv : Environment)
    (addedTop : Array AsyncConstantInfo)
    (addedFull : Array ConstantInfo)
    (sorryOwners : Array Name)
    (localModIdxs : Std.HashSet ModuleIdx)
    (memoRef : IO.Ref MerkleState)
    (localAxiomOverlay : NameMap (Array Name))
    (axMemoRef : IO.Ref AxiomCollectorState)
    (msgs : Array Message) : BaseIO (Option ProofCacheRecord) := do
  if addedTop.isEmpty then return none
  let some cachedDiags ← dehydrateCachedDiags? ictx anchorByte clampedEnd msgs | return none
  let mut addedSigs : Array AddedDeclSig := #[]
  let mut topNames : NameSet := {}
  for a in addedTop do
    if a.kind != .thm || topNames.contains a.name then return none
    topNames := topNames.insert a.name
    let sv := a.toConstantVal
    if sv.type.hasSorry then return none
    addedSigs := addedSigs.push {
      name := a.name
      levelParams := sv.levelParams
      typeHex := exprStructHex sv.type
    }

  let newNames : NameSet := addedFull.foldl (fun s c => s.insert c.name) topNames
  let mut usedAll : Array Name := #[]
  for ci in addedFull do
    if ci.type.hasSorry && topNames.contains ci.name then
      return none
    usedAll := usedAll ++ ci.type.getUsedConstants
    match ci with
    | .thmInfo v => usedAll := usedAll ++ v.value.getUsedConstants
    | .defnInfo v => usedAll := usedAll ++ v.value.getUsedConstants
    | .opaqueInfo v => usedAll := usedAll ++ v.value.getUsedConstants
    | .recInfo v =>
      for r in v.rules do
        usedAll := usedAll ++ r.rhs.getUsedConstants
    | _ => pure ()

  let prePriv := preEnv.setExporting false
  let prePub := preEnv.setExporting true
  let sortedUsed := usedAll.qsort Name.lt
  let mut depMap : NameMap String := {}
  let mut prev : Option Name := none
  for u in sortedUsed do
    if prev == some u then continue
    prev := some u
    if newNames.contains u || u == ``sorryAx then continue
    if !isTrackedConst prePriv localModIdxs u then continue
    if let some d ← computeMerkleConstSig prePriv prePub localModIdxs memoRef u then
      depMap := depMap.insert u (bytesToHex d)
    else
      let mut resolvedParent := false
      let mut cur := u.getPrefix
      while !cur.isAnonymous && !resolvedParent do
        if !isTrackedConst prePriv localModIdxs cur then
          resolvedParent := true
        else if (prePriv.findAsync? cur (skipRealize := true)).isSome then
          if let some d ← computeMerkleConstSig prePriv prePub localModIdxs memoRef cur then
            depMap := depMap.insert cur (bytesToHex d)
            resolvedParent := true
          else
            return none
        cur := cur.getPrefix
      unless resolvedParent do
        return none

  let postPriv := postEnv.setExporting false
  let postPub := postEnv.setExporting true
  let mut auxDecls : Array AuxDeclSig := #[]
  let mut auxSeen : NameSet := {}
  for ci in addedFull do
    if !topNames.contains ci.name && !auxSeen.contains ci.name &&
       !Lean.isReservedName postPriv ci.name &&
       (findTopOwner? topNames ci.name).isSome then
      auxSeen := auxSeen.insert ci.name
      let isThm := match ci with | .thmInfo _ => true | _ => false
      let isExp := !postEnv.header.isModule || (postPub.findAsync? ci.name (skipRealize := true)).isSome
      auxDecls := auxDecls.push {
        name := ci.name
        levelParams := ci.levelParams
        typeHex := exprStructHex ci.type
        isTheorem := isThm
        isExported := isExp
      }
  auxDecls := auxDecls.qsort (fun a b => Name.lt a.name b.name)
  let mut declAxioms : Array (Name × Array Name) := #[]
  for a in addedTop do
    let axs ← collectDeclAxiomsMemo postPriv localAxiomOverlay axMemoRef a.name
    declAxioms := declAxioms.push (a.name, axs)

  let mut depArr : Array (Name × String) := #[]
  for (k, v) in depMap do
    depArr := depArr.push (k, v)
  depArr := depArr.qsort (fun a b => Name.lt a.1 b.1)
  return some {
    addedDecls := addedSigs
    auxDecls? := some auxDecls
    depSigs := depArr
    declAxioms := declAxioms
    sorryDecls := sorryOwners
    diags := cachedDiags
  }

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
  let parsed := rawOpts.map fun (nm, rv) => (parseLeanOptName nm, rv)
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

def collectRawLocalAsyncDecls (finalEnv : Environment) (baseGen : Nat) : Array AsyncConstantInfo :=
  let envPriv := finalEnv.setExporting false
  let raw := finalEnv.constAddedGens.foldl (init := (#[] : Array AsyncConstantInfo)) fun acc n g =>
    if g <= baseGen || Lean.isReservedName envPriv n then
      acc
    else
      match envPriv.findAsync? n (skipRealize := true) with
      | some a =>
        if (envPriv.getModuleIdxFor? n).isNone then acc.push a else acc
      | none => acc
  raw.qsort (fun a c => Name.lt a.name c.name)

private def computeExportHashCore
    (tag : String) (includePrivate : Bool)
    (finalEnv : Environment) (baseGen : Nat) (isModule isPrelude : Bool)
    (modName pkgName externalEnvDigest modAutoHash : String)
    (upstreamHashes : Array (String × String)) : BaseIO String := do
  let envPriv := finalEnv.setExporting false
  let envPub := finalEnv.setExporting true
  let rawLocal := collectRawLocalAsyncDecls finalEnv baseGen
  let localDecls := (filterPrincipalDecls rawLocal).qsort (fun a c => Name.lt a.name c.name)
  let sortedImps := finalEnv.header.imports.qsort fun a c =>
    if a.module != c.module then Name.lt a.module c.module
    else if a.importAll != c.importAll then !a.importAll && c.importAll
    else if a.isExported != c.isExported then !a.isExported && c.isExported
    else !a.isMeta && c.isMeta
  let includeAll := includePrivate || !isModule
  let exportImps :=
    if includeAll then sortedImps
    else sortedImps.filter (·.isExported)
  let localPairs : Array (AsyncConstantInfo × AsyncConstantInfo) := Id.run do
    let mut acc := #[]
    for ainfo in localDecls do
      if includeAll then
        let targetInfo := (envPriv.findAsync? ainfo.name (skipRealize := true)).getD ainfo
        acc := acc.push (ainfo, targetInfo)
      else if let some pubInfo := envPub.findAsync? ainfo.name (skipRealize := true) then
        acc := acc.push (ainfo, pubInfo)
    return acc
  let mut b := HashBuf.putStr HashBuf.empty tag
  b := HashBuf.putBool b isModule
  b := HashBuf.putBool b isPrelude
  b := HashBuf.putNat b exportImps.size
  for imp in exportImps do
    b := HashBuf.putName b imp.module
    b := HashBuf.putBool b imp.importAll
    b := HashBuf.putBool b imp.isExported
    b := HashBuf.putBool b imp.isMeta
  b := HashBuf.putStr b modName
  b := HashBuf.putStr b pkgName
  b := HashBuf.putStr b externalEnvDigest
  b := HashBuf.putStr b modAutoHash
  let sortedUp := upstreamHashes.qsort (fun a c => a.1 < c.1)
  b := HashBuf.putNat b sortedUp.size
  for (um, uh) in sortedUp do
    b := HashBuf.putStr b um
    b := HashBuf.putStr b uh
  b := HashBuf.putNat b localPairs.size
  for (privInfo, ainfo) in localPairs do
    let aName := privInfo.name
    let aKind := ainfo.kind
    let sig := ainfo.toConstantVal
    b := b.push (constKindByte aKind)
    b := HashBuf.putName b aName
    b := putConstModifierTags b envPriv envPub aName
    b := HashBuf.putListName b sig.levelParams
    b := HashBuf.putRaw32 b (exprStructDigest sig.type)
    if aKind != .thm then
      match ainfo.toConstantInfo with
      | .defnInfo v =>
        b := putReducibilityHints (b.push 10) v.hints
        b := b.push (safetyByte v.safety)
        b := HashBuf.putRaw32 b (exprStructDigest v.value)
        b := HashBuf.putListName b v.all
      | .opaqueInfo v =>
        b := HashBuf.putBool (b.push 11) v.isUnsafe
        b := HashBuf.putRaw32 b (exprStructDigest v.value)
        b := HashBuf.putListName b v.all
      | .axiomInfo v =>
        b := HashBuf.putBool (b.push 12) v.isUnsafe
      | .quotInfo v =>
        b := b.push 13 |>.push (quotKindByte v.kind)
      | .inductInfo v =>
        b := HashBuf.putNat (b.push 14) v.numParams
        b := HashBuf.putNat b v.numIndices
        b := HashBuf.putBool b v.isRec
        b := HashBuf.putBool b v.isUnsafe
        b := HashBuf.putBool b v.isReflexive
        b := HashBuf.putBool b v.isNested
        b := HashBuf.putListName b v.all
        b := HashBuf.putListName b v.ctors
      | .ctorInfo v =>
        b := HashBuf.putName (b.push 15) v.induct
        b := HashBuf.putNat b v.cidx
        b := HashBuf.putNat b v.numParams
        b := HashBuf.putNat b v.numFields
        b := HashBuf.putBool b v.isUnsafe
      | .recInfo v =>
        b := HashBuf.putListName (b.push 16) v.all
        b := HashBuf.putNat b v.numParams
        b := HashBuf.putNat b v.numIndices
        b := HashBuf.putNat b v.numMotives
        b := HashBuf.putNat b v.numMinors
        b := HashBuf.putBool b v.k
        b := HashBuf.putBool b v.isUnsafe
        b := HashBuf.putNat b v.rules.length
        for r in v.rules do
          b := HashBuf.putName b r.ctor
          b := HashBuf.putNat b r.nfields
          b := HashBuf.putRaw32 b (exprStructDigest r.rhs)
      | .thmInfo _ =>
        b := b.push 17
  return sha256Hex b

def computeOleanExportHash
    (finalEnv : Environment) (baseGen : Nat) (isModule isPrelude : Bool)
    (modName pkgName externalEnvDigest modAutoHash : String)
    (upstreamHashes : Array (String × String)) : BaseIO String :=
  computeExportHashCore "LFEXP2" false finalEnv baseGen isModule isPrelude
    modName pkgName externalEnvDigest modAutoHash upstreamHashes

def computePrivateExportHash
    (finalEnv : Environment) (baseGen : Nat) (isModule isPrelude : Bool)
    (modName pkgName externalEnvDigest modAutoHash : String)
    (upstreamHashes : Array (String × String)) : BaseIO String :=
  computeExportHashCore "LFPRIVEXP2" true finalEnv baseGen isModule isPrelude
    modName pkgName externalEnvDigest modAutoHash upstreamHashes

def computeModuleAxiomDigest
    (finalEnv : Environment) (baseGen : Nat)
    (localAxiomOverlay : NameMap (Array Name))
    (axMemoRef : IO.Ref AxiomCollectorState) : BaseIO String := do
  let envPriv := finalEnv.setExporting false
  let envPub := finalEnv.setExporting true
  let localDecls := collectRawLocalAsyncDecls finalEnv baseGen
  let mut b := HashBuf.putStr HashBuf.empty "LFAX1"
  b := HashBuf.putNat b localDecls.size
  for ainfo in localDecls do
    let axs ← collectDeclAxiomsMemo envPriv localAxiomOverlay axMemoRef ainfo.name
    b := HashBuf.putName b ainfo.name
    b := HashBuf.putBool b (envPub.findAsync? ainfo.name (skipRealize := true)).isSome
    b := HashBuf.putNat b axs.size
    for ax in axs do
      b := HashBuf.putName b ax
  return sha256Hex b

-- Writing into a sibling temp subdir then POSIX `rename`-replacing each artifact preserves filename
-- extensions needed by `writeModule` while keeping any warm worker's live mmap of an older unlinked
-- inode completely undisturbed.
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
  optDecls          : OptionDecls
  rawSemOpts        : Array (String × RawSemOptVal)
  resolvedSemOpts   : Options
  semOptErrors      : Array String
  stubSuppress      : Array (Name × DataValue)
  coreCmdLinters    : NameSet
  initCmdLinters    : NameSet
  initStatefulCount : Nat
  initModLinters    : NameSet
  stubbedImportAux  : NameMap (Name × AuxDeclSig) := {}


structure DeferredMiss where
  keyHex     : String
  anchorByte : Nat
  clampedEnd : Nat
  preEnv     : Environment
  postEnv    : Environment

inductive CmdPayload where
  | terminal (raw : RawCmdRun)
  | cachedHit (hitMsgs : Array Message) (hitSorryDecls : Array Name)
  | asyncCmd
      (raw : RawCmdRun)
      (parseHadErr : Bool)
      (preEnv : Environment)
      (postEnv : Environment)
      (checkDecls : Bool)
      (resetMemoAfter : Bool)
      (miss? : Option DeferredMiss)

structure PendingCmdOutcome where
  cmdIdx    : Nat
  cmdStx    : Syntax
  parseMsgs : Array Message
  parseErr  : Bool
  payload   : CmdPayload


end LeanFastWorker
