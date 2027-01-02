import Lean
import Worker.Crypto
import Worker.SyntaxHash
import Worker.EnvHash
import Worker.LinterAudit
import Worker.Elab
import Worker.ProofCache

namespace LeanFastWorker

open Lean Elab Command Parser

structure CheckRequest where
  reqId                   : Nat
  moduleStr               : String
  packageName             : String
  fileName                : String
  content                 : String
  localModules            : Array String
  localModAutoDigest      : String
  exportedModAutoDigest   : String
  trackedInputsDigest     : String
  upstreamExportHashes    : Array (String × String)
  allUpstreamExportHashes : Array (String × String)
  noCache                 : Bool
  writeIr                 : Bool
  verifyCodegen           : Bool
  emitOleanBase           : String
  limitAnonBytes          : Nat := 0

structure CheckResult where
  reqId          : Nat
  ok             : Bool := false
  cancelled      : Bool := false
  theoremsTotal  : Nat := 0
  theoremHits    : Nat := 0
  sorryCount     : Nat := 0
  sorryDecls     : Array String := #[]
  oleanParts     : Array String := #[]
  irParts        : Array String := #[]
  exportHash     : String := ""
  privExportHash : String := ""
  modAutoHash    : String := ""
  axiomDigest    : String := ""
  diags          : Array Json := #[]
  peakAnonBytes  : Nat := 0
  storedProofs   : Array (String × String) := #[]

private def parseProcStatusKBLine? (line prefixStr : String) : Option Nat :=
  if !line.startsWith prefixStr then none
  else
    let after := (line.drop prefixStr.length).toString.toList
    let digits := (after.dropWhile fun c => c == ' ' || c == '\t').takeWhile Char.isDigit
    if digits.isEmpty then none
    else (String.ofList digits).toNat?.map (· * 1024)

private def readSelfRssAnonBytes : IO (Option Nat) := do
  let p : System.FilePath := "/proc/self/status"
  try
    if !(← p.pathExists) then
      return none
    let raw ← IO.FS.readFile p
    for line in raw.splitOn "\n" do
      if let some bytes := parseProcStatusKBLine? line "RssAnon:" then
        return some bytes
    return none
  catch _ =>
    return none

private def removeFileQuiet (p : System.FilePath) : IO Unit := do
  let _ ← (IO.FS.removeFile p).toBaseIO

private structure DeferredMiss where
  keyHex        : String
  anchorByte    : Nat
  clampedEnd    : Nat
  surfaceConsts : Array Name

private inductive CmdPayload where
  | terminal (raw : RawCmdRun)
  | cachedHit (hitMsgs : Array Message) (hitSorryDecls : Array Name)
  | asyncCmd
      (raw : RawCmdRun)
      (parseHadErr : Bool)
      (preEnv : Environment)
      (postEnv : Environment)
      (checkDecls : Bool)
      (resetMemoAfter : Bool)
      (explicitNames : NameSet)
      (addedTop? : Option (Array AsyncConstantInfo))
      (miss? : Option DeferredMiss)

private structure PendingCmdOutcome where
  cmdStx    : Syntax
  parseMsgs : Array Message
  parseErr  : Bool
  payload   : CmdPayload

private def stubSkipTokens : Array String := #[
  "#print", "#reduce", "collectAxioms", "CollectAxioms", "CollectedAxioms",
  "ExportedAxiomsState", "exportedAxiomsExt", "elabPrintAxioms", "printAxiomsOf",
  "backward.dsimp.useDefEqAttr", "#min_imports", "logAllMinImports", "minImportsRequests"
]

private def filterVisibleMsgs (msgs : Array Message) : Array Message :=
  msgs.filter fun m => !(m.isSilent && m.severity != .error)

private structure SorryTracker where
  count : Nat := 0
  decls : Array String := #[]
  seen  : NameSet := {}

private def SorryTracker.record (t : SorryTracker) (n : Name) : SorryTracker :=
  if t.seen.contains n then t
  else { count := t.count + 1, decls := t.decls.push n.toString, seen := t.seen.insert n }

private def SorryTracker.recordAll (t : SorryTracker) (ns : Array Name) : SorryTracker :=
  ns.foldl SorryTracker.record t

def runCheck
    (warm : WarmState) (proofCache : ProofCache)
    (req : CheckRequest) (cancelTk : RequestCancelState) : IO CheckResult := do
  if !warm.semOptErrors.isEmpty then
    return { reqId := req.reqId, diags := warm.semOptErrors.map (mkFileErrorDiagJson req.fileName) }

  let semOpts := warm.resolvedSemOpts
  let modName := parseLeanName req.moduleStr
  let pkgOpt : Option PkgId := if req.packageName.isEmpty then none else some req.packageName
  let env0 := warm.baseEnv.setMainModule modName |>.setModulePackage pkgOpt
  let exploreOpts := mkExploreOpts semOpts req.writeIr req.verifyCodegen

  let mut localModIdxs : Std.HashSet ModuleIdx := {}
  for lm in req.localModules do
    if let some idx := env0.getModuleIdx? (parseLeanName lm) then
      localModIdxs := localModIdxs.insert idx

  -- `mkInputContext` normalizes CRLF -> LF on `inputString` and `fileMap`, so slicing `req.content`
  -- directly would drift backward by 1 byte per `\r\n` line relative to parser positions.
  let ictx := Parser.mkInputContext req.content req.fileName
  let srcBytes := ictx.inputString.toUTF8
  let (hdrStx, pstate0, hdrParseMsgs) ← Parser.parseHeader ictx
  let portMsgs := Elab.checkModuleNamePortability modName ictx 0 .empty
  let depImps :=
    if !hdrParseMsgs.hasErrors && !hdrStx.raw.hasMissing then
      Elab.HeaderSyntax.imports hdrStx
    else
      warm.parsedImports
  let depMsgs := Elab.checkDeprecatedImports env0 depImps exploreOpts ictx
    (Elab.HeaderSyntax.startPos hdrStx) .empty
    (headerStx? := some hdrStx) (origHeaderStx? := some hdrStx)
  let hdrVisible := filterVisibleMsgs (hdrParseMsgs ++ portMsgs ++ depMsgs).toArray
  let mut allMsgs : Array Message := hdrVisible
  let mut hasErrors := hdrParseMsgs.hasErrors || portMsgs.hasErrors || depMsgs.hasErrors

  let mut pstate := pstate0
  let mut cstate := Command.mkState env0 {} exploreOpts
  let mut curOptsDigest := computeScopeOptsDigest cstate.scopes.head!.opts
  let mut optsDirty := false
  let loopMemoRef ← IO.mkRef ({} : MerkleState)
  let axMemoRef ← IO.mkRef ({} : AxiomCollectorState)
  let mut localAxiomOverlay : NameMap (Array Name) := {}

  let skipStubReplay := stubSkipTokens.any (hasSubstr ictx.inputString)
  let mut bypassProofCache :=
    isMinImportsActive env0 semOpts ||
    (← shouldBypassProofCache warm.coreCmdLinters warm.auditedHeaderStatefulOnly cstate.env exploreOpts)

  let mut fileAutoDigest := sha256 (HashBuf.putBool (HashBuf.putStr HashBuf.empty "LFAUTOv1") warm.isModule)
  let mut theoremsTotal : Nat := 0
  let mut theoremHits : Nat := 0
  let mut sorrySt : SorryTracker := {}
  let mut cancelled := false
  let mut seenPostHeaderCmd := false
  let mut priorCmds : Array Syntax := #[]
  let mut outcomes : Array (Option PendingCmdOutcome) := #[]
  let mut pendingProofStores : Array (String × ProofCacheRecord) := #[]
  let sampleSelfPeak (curPeak : Nat) : IO Nat := do
    match (← readSelfRssAnonBytes) with
    | some b => return max curPeak b
    | none => return curPeak
  let isOverLimit (peak : Nat) : Bool :=
    req.limitAnonBytes > 0 && peak > req.limitAnonBytes
  let mut peakSelfAnon : Nat := ← sampleSelfPeak 0

  while !cancelled do
    if (← cancelTk.isSet) then
      cancelled := true
      break
    let beginPos := pstate.pos
    let sc := cstate.scopes.head!
    if optsDirty then
      curOptsDigest := computeScopeOptsDigest sc.opts
      if !bypassProofCache then
        if isMinImportsActive cstate.env sc.opts ||
           (← shouldBypassProofCache warm.coreCmdLinters warm.auditedHeaderStatefulOnly cstate.env sc.opts) then
          bypassProofCache := true
      optsDirty := false
    let pmctx : ParserModuleContext := {
      env := cstate.env
      options := sc.opts
      currNamespace := sc.currNamespace
      openDecls := sc.openDecls
    }
    let (cmdStx, psNext, pmsgs) := Parser.parseCommand ictx pmctx pstate .empty
    let parseHadErr := pmsgs.hasErrors || psNext.recovering
    let parseMsgArr := pmsgs.toArray
    let parseErr := pmsgs.hasErrors
    pstate := psNext

    if Parser.isTerminalCommand cmdStx then
      let (_, raw) ← elabOneCmdAsync ictx cstate beginPos cmdStx cancelTk (some priorCmds)
      priorCmds := #[]
      if (← cancelTk.isSet) then
        cancelled := true
        break
      outcomes := outcomes.push (some {
        cmdStx, parseMsgs := parseMsgArr, parseErr
        payload := .terminal raw
      })
      break

    let isLeadingSetOpt := cmdStx.isOfKind ``Parser.Command.set_option
    let wasFirstPostHeader := !seenPostHeaderCmd && !isLeadingSetOpt
    if !isLeadingSetOpt then
      seenPostHeaderCmd := true
    if !bypassProofCache && cmdTouchesProcessGlobalRefs cstate.env sc.opts cmdStx then
      bypassProofCache := true
    priorCmds := priorCmds.push cmdStx

    let scopeFp := computeScopeFingerprint cstate.env req.packageName sc curOptsDigest
    let cls := classifyCommand cmdStx sc parseHadErr

    match cls with
    | .stubbableTheorem hdrDigest doclessDigest hasAuto explicitNames =>
      let preEnv := cstate.env
      let explicitSet := NameSet.ofArray explicitNames
      theoremsTotal := theoremsTotal + 1
      let (anchorByte, clampedEnd) :=
        computeClampedSpanBounds ictx.fileMap srcBytes.size beginPos psNext.pos cmdStx
      let spanDigest := computeCommandSpanDigest srcBytes anchorByte clampedEnd doclessDigest
      let (identHash, surfaceConsts) := computeIdentResolutionHashAndSurfaceConsts cstate.env sc cmdStx
      let keyHex := computeProofCacheKeyHex
        warm.toolchainDigest warm.externalEnvDigest req.localModAutoDigest req.trackedInputsDigest
        warm.isModule modName req.packageName scopeFp fileAutoDigest identHash spanDigest
      let allowCacheUse := !bypassProofCache && !wasFirstPostHeader
      let mut hitDone := false
      let mut addedNames : Array Name := #[]
      if !req.noCache && !skipStubReplay && allowCacheUse then
        let cands ← proofCache.lookup keyHex
        if !cands.isEmpty then
          if let some (stAfter, hitRec, hitMsgs) ← tryReplayCachedTheorem
              ictx cstate beginPos anchorByte cmdStx modName warm.stubSuppress
              localModIdxs loopMemoRef cands cancelTk then
            theoremHits := theoremHits + 1
            hitDone := true
            if hasAuto then
              addedNames := hitRec.addedDecls.map (·.name)
            cstate := stAfter
            for (dn, axs) in hitRec.declAxioms do
              localAxiomOverlay := localAxiomOverlay.insert dn axs
            outcomes := outcomes.push (some {
              cmdStx, parseMsgs := parseMsgArr, parseErr
              payload := .cachedHit hitMsgs hitRec.sorryDecls
            })
      if (← cancelTk.isSet) then
        cancelled := true
        break
      if !hitDone then
        let (stAfter, raw) ← elabOneCmdAsync ictx cstate beginPos cmdStx cancelTk
          (collectDeps := allowCacheUse && !req.noCache && !parseHadErr)
        if (← cancelTk.isSet) then
          cancelled := true
          break
        cstate := stAfter
        optsDirty := true
        let addedTop? : Option (Array AsyncConstantInfo) :=
          if hasAuto then
            let addedTop := collectNewMainDecls preEnv cstate.env explicitSet
            some addedTop
          else
            none
        if let some addedTop := addedTop? then
          addedNames := addedTop.map (·.name)
        let miss? : Option DeferredMiss :=
          if !allowCacheUse || parseHadErr || raw.syncErr then none
          else some { keyHex, anchorByte, clampedEnd, surfaceConsts }
        outcomes := outcomes.push (some {
          cmdStx, parseMsgs := parseMsgArr, parseErr
          payload := .asyncCmd raw parseHadErr preEnv cstate.env true false explicitSet addedTop? miss?
        })
      let mut hb := HashBuf.putStr HashBuf.empty "LFTHMAUTOv3"
      hb := HashBuf.putRaw32 hb fileAutoDigest
      hb := HashBuf.putRaw32 hb scopeFp
      hb := HashBuf.putRaw32 hb hdrDigest
      if hasAuto then
        hb ← foldTrackedConstSigs hb (cstate.env.setExporting false) (cstate.env.setExporting true)
          localModIdxs loopMemoRef addedNames
      fileAutoDigest := sha256 hb

    | .pureNoop | .plainValueDecl | .automationMutator _ _ =>
      let preEnv := cstate.env
      let isAutoMut := cls matches .automationMutator _ _
      let (stAfter, raw) ← elabOneCmdAsync ictx cstate beginPos cmdStx cancelTk
        (collectSyncConsts := isAutoMut)
      if (← cancelTk.isSet) then
        cancelled := true
        break
      cstate := stAfter
      optsDirty := true
      let (checkDecls, resetMemoAfter) := match cls with
        | .pureNoop => (false, false)
        | .plainValueDecl => (true, false)
        | .automationMutator _ mayMutateExisting => (true, mayMutateExisting)
        | _ => (true, true)
      let mut addedTop? : Option (Array AsyncConstantInfo) := none
      if let .automationMutator fullDigest mayMutateExisting := cls then
        if mayMutateExisting then
          loopMemoRef.set {}
        let addedAll := collectAllAddedLocalDecls preEnv cstate.env
        addedTop? := some (filterPrincipalDecls addedAll)
        let mut targetNames := addedAll.map (·.name) ++ raw.syncInfoConsts
        if !isStandardDeclCmd cmdStx sc && !isScopeStructureCmd cmdStx then
          targetNames := targetNames ++ (computeIdentResolutionHashAndSurfaceConsts cstate.env sc cmdStx).2
        let mut hb := HashBuf.putStr HashBuf.empty "LFMUTAUTOv3"
        hb := HashBuf.putRaw32 hb fileAutoDigest
        hb := HashBuf.putRaw32 hb scopeFp
        hb := HashBuf.putRaw32 hb fullDigest
        hb ← foldTrackedConstSigs hb (cstate.env.setExporting false) (cstate.env.setExporting true)
          localModIdxs loopMemoRef targetNames
        fileAutoDigest := sha256 hb
      outcomes := outcomes.push (some {
        cmdStx, parseMsgs := parseMsgArr, parseErr
        payload := .asyncCmd raw parseHadErr preEnv cstate.env checkDecls resetMemoAfter {} addedTop? none
      })

  priorCmds := #[]
  let emitOlean := !req.emitOleanBase.isEmpty
  let hasLinterMsg (msgs : Array Message) : Bool :=
    msgs.any fun m => m.data.isLinterMessage && !m.data.kind.isAnonymous
  let mut cqTasks : Array (Task (Array Linter.CodeQualityLogEntry)) := #[]
  let mut cmdLintBatches : Array (Option Syntax × MessageLog) :=
    if emitOlean && hasLinterMsg hdrVisible then #[(none, msgsToLog hdrVisible)] else #[]

  if !cancelled then
    let phase2Memo ← IO.mkRef ({} : MerkleState)
    let totalOutcomes := outcomes.size
    for i in *...totalOutcomes do
      if (← cancelTk.isSet) then
        cancelled := true
        break
      -- Pop slot in place so each command's snapshot tree, AST, and delta env drop once drained.
      let some out := outcomes[i]! | continue
      outcomes := outcomes.set! i none
      if out.parseErr then
        hasErrors := true
      allMsgs := allMsgs ++ out.parseMsgs
      match out.payload with
      | .terminal raw =>
        if emitOlean then
          cqTasks := cqTasks ++ raw.cqTasks
        let (endMsgs, endErr) ← drainRawCmdRun raw
        cancelTk.release raw.cancelId
        peakSelfAnon ← sampleSelfPeak peakSelfAnon
        if (← cancelTk.isSet) then
          cancelled := true
          break
        if endErr then hasErrors := true
        let visEnd := filterVisibleMsgs endMsgs
        allMsgs := allMsgs ++ visEnd
        if emitOlean && (hasLinterMsg out.parseMsgs || hasLinterMsg visEnd) then
          cmdLintBatches := cmdLintBatches.push (none, msgsToLog (out.parseMsgs ++ visEnd))
      | .cachedHit hitMsgs hitSorryDecls =>
        allMsgs := allMsgs ++ hitMsgs
        if emitOlean && (hasLinterMsg out.parseMsgs || hasLinterMsg hitMsgs) then
          cmdLintBatches := cmdLintBatches.push (some out.cmdStx, msgsToLog (out.parseMsgs ++ hitMsgs))
        sorrySt := sorrySt.recordAll hitSorryDecls
        if hitSorryDecls.isEmpty && hitMsgs.any isSorryMessage then
          sorrySt := { sorrySt with count := sorrySt.count + 1 }
      | .asyncCmd raw parseHadErr preEnv postEnv checkDecls resetMemoAfter explicitNames addedTop? miss? =>
        if emitOlean then
          cqTasks := cqTasks ++ raw.cqTasks
        let (cmdMsgs, cmdErr) ← drainRawCmdRun raw
        cancelTk.release raw.cancelId
        peakSelfAnon ← sampleSelfPeak peakSelfAnon
        if (← cancelTk.isSet) then
          cancelled := true
          break
        if cmdErr then hasErrors := true
        let visibleMsgs := filterVisibleMsgs cmdMsgs
        allMsgs := allMsgs ++ visibleMsgs
        if emitOlean && (hasLinterMsg out.parseMsgs || hasLinterMsg visibleMsgs) then
          cmdLintBatches := cmdLintBatches.push (some out.cmdStx, msgsToLog (out.parseMsgs ++ visibleMsgs))
        let cmdHadSorryMsg := cmdMsgs.any isSorryMessage
        if checkDecls || miss?.isSome then
          let addedTop := match addedTop? with
            | some ts => ts
            | none => collectNewMainDecls preEnv postEnv explicitNames
          if !cmdErr then
            let addedFull := diffCheckedLocalConsts preEnv postEnv
            let sorryOwners := collectCmdSorryOwners addedTop addedFull cmdHadSorryMsg
            sorrySt := sorrySt.recordAll sorryOwners
            if sorryOwners.isEmpty && cmdHadSorryMsg && addedTop.isEmpty then
              sorrySt := { sorrySt with count := sorrySt.count + 1 }
            if let some m := miss? then
              if !req.noCache && !parseHadErr && !bypassProofCache && !hasErrors && sorryOwners.isEmpty && !cmdHadSorryMsg then
                if let some rec ← buildTheoremCacheRecord?
                    ictx m.anchorByte m.clampedEnd preEnv postEnv addedTop addedFull
                    m.surfaceConsts raw.elabDeps.get localModIdxs phase2Memo localAxiomOverlay axMemoRef cmdMsgs then
                  pendingProofStores := pendingProofStores.push (m.keyHex, rec)
          else if cmdHadSorryMsg then
            match addedTop[0]? with
            | some a0 => sorrySt := sorrySt.record a0.name
            | none => sorrySt := { sorrySt with count := sorrySt.count + 1 }
        else if cmdHadSorryMsg then
          sorrySt := { sorrySt with count := sorrySt.count + 1 }
        if resetMemoAfter then
          phase2Memo.set {}

  outcomes := #[]
  if !cancelled && (← cancelTk.isSet) then
    cancelled := true
  if cancelled then
    cancelTk.trigger

  if allMsgs.any (·.severity == .error) then
    hasErrors := true

  peakSelfAnon ← sampleSelfPeak peakSelfAnon
  let mut exceededLimit := isOverLimit peakSelfAnon
  let mut oleanParts : Array String := #[]
  let mut irParts : Array String := #[]
  let mut exportHash := ""
  let mut privExportHash := ""
  let mut axiomDigest := ""
  let modAutoHash := sha256Hex <|
    HashBuf.putStr (HashBuf.putRaw32 (HashBuf.putStr HashBuf.empty "LFMODAUTOv1") fileAutoDigest) req.exportedModAutoDigest
  let privModAutoHash := sha256Hex <|
    HashBuf.putStr (HashBuf.putRaw32 (HashBuf.putStr HashBuf.empty "LFMODAUTOv1") fileAutoDigest) req.localModAutoDigest

  let mut emitErrMsg : Option String := none
  if !cancelled && !hasErrors && !exceededLimit then
    exportHash ← computeOleanExportHash
      cstate.env env0.constGen warm.isModule warm.isPrelude req.moduleStr req.packageName
      warm.externalEnvDigest modAutoHash req.upstreamExportHashes
    privExportHash ←
      if warm.isModule then
        computePrivateExportHash
          cstate.env env0.constGen warm.isModule warm.isPrelude req.moduleStr req.packageName
          warm.externalEnvDigest privModAutoHash req.allUpstreamExportHashes
      else
        pure exportHash
    cancelled ← cancelTk.isSet
    if !cancelled then
      axiomDigest ← computeModuleAxiomDigest cstate.env env0.constGen localAxiomOverlay axMemoRef
      cancelled ← cancelTk.isSet
    if !cancelled && !req.emitOleanBase.isEmpty then
      try
        let mut emitEnv := cstate.env
        for task in cqTasks do
          let entries := task.get
          if !entries.isEmpty then
            emitEnv := Linter.codeQualityLogExt.modifyState emitEnv (· ++ entries)
        cqTasks := #[]
        cancelled ← cancelTk.isSet
        if !cancelled then
          emitEnv ← Linter.recordLints ictx.fileMap emitEnv cmdLintBatches
          cmdLintBatches := #[]
          cancelled ← cancelTk.isSet
        if !cancelled then
          let (op, ip) ← emitModuleAtomically emitEnv req.emitOleanBase req.writeIr req.reqId
          oleanParts := op
          irParts := ip
          peakSelfAnon ← sampleSelfPeak peakSelfAnon
          if isOverLimit peakSelfAnon then
            exceededLimit := true
      catch e =>
        emitErrMsg := some (toString e)

  let mut stagedOrder : Array String := #[]
  let mut stagedMap : Std.HashMap String String := {}
  if !cancelled && !exceededLimit && emitErrMsg.isNone then
    for (keyHex, rec) in pendingProofStores do
      if (← cancelTk.isSet) then
        cancelled := true
        break
      let payload ← proofCache.stageRecord keyHex rec
      if (← cancelTk.isSet) then
        cancelled := true
        break
      if !stagedMap.contains keyHex then
        stagedOrder := stagedOrder.push keyHex
      stagedMap := stagedMap.insert keyHex payload
      peakSelfAnon ← sampleSelfPeak peakSelfAnon

  let mut diagJsons : Array Json := #[]
  if !cancelled then
    diagJsons ← allMsgs.mapM (fun m => (msgToJson m : IO Json))
  if let some em := emitErrMsg then
    diagJsons := diagJsons.push (mkFileErrorDiagJson req.fileName s!"failed to write exploration .olean: {em}")

  peakSelfAnon ← sampleSelfPeak peakSelfAnon
  if !cancelled && (← cancelTk.isSet) then
    cancelled := true
  if isOverLimit peakSelfAnon then
    exceededLimit := true
  if cancelled || exceededLimit then
    for p in oleanParts ++ irParts do
      removeFileQuiet p
    oleanParts := #[]
    irParts := #[]
    stagedOrder := #[]
    stagedMap := {}
    exportHash := ""
    privExportHash := ""
    axiomDigest := ""
  let storedProofs : Array (String × String) :=
    stagedOrder.filterMap fun k => stagedMap[k]?.map fun p => (k, p)
  return {
    reqId := req.reqId
    ok := !cancelled && !hasErrors && !exceededLimit && emitErrMsg.isNone
    cancelled
    theoremsTotal
    theoremHits
    sorryCount := sorrySt.count
    sorryDecls := sorrySt.decls
    oleanParts
    irParts
    exportHash
    privExportHash
    modAutoHash
    axiomDigest
    diags := diagJsons
    peakAnonBytes := peakSelfAnon
    storedProofs
  }

end LeanFastWorker
