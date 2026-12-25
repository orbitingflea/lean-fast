import Lean
import Worker.Crypto
import Worker.Hashing
import Worker.ProofCache
import Worker.LinterAudit
import Worker.Elab

namespace LeanFastWorker

open Lean Elab Command Parser Language

structure CheckRequest where
  reqId                : Nat
  moduleStr            : String
  packageName          : String
  fileName             : String
  content              : String
  localModules          : Array String
  localModAutoDigest    : String
  exportedModAutoDigest : String
  trackedInputsDigest     : String
  upstreamExportHashes    : Array (String × String)
  allUpstreamExportHashes : Array (String × String)
  noCache                 : Bool
  writeIr              : Bool
  verifyCodegen        : Bool
  emitOleanBase        : String
  limitAnonBytes       : Nat := 0

private def getOptStr (j : Json) (k : String) (defVal : String := "") : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | _ => defVal

private def getOptBool (j : Json) (k : String) (defVal : Bool := false) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => b
  | _ => defVal

private def getOptNat (j : Json) (k : String) (defVal : Nat := 0) : Nat :=
  match j.getObjVal? k with
  | .ok jv => (jv.getNat?).toOption.getD defVal
  | _ => defVal

private def parseCheckRequest (j : Json) : Except String CheckRequest := do
  let reqId ← (← j.getObjVal? "req_id").getNat?
  let modStr ← (← j.getObjVal? "module").getStr?
  let fileName ← (← j.getObjVal? "file_name").getStr?
  let content ← (← j.getObjVal? "content").getStr?
  let localMods ← match j.getObjVal? "local_modules" with
    | .ok (.arr a) => a.mapM (·.getStr?)
    | .ok .null | .error _ => pure #[]
    | _ => throw "local_modules must be array"
  let upHashes ← match j.getObjVal? "upstream_export_hashes" with
    | .ok (.obj kvs) => do
      let mut arr : Array (String × String) := #[]
      for (k, v) in kvs.toArray do
        arr := arr.push (k, ← v.getStr?)
      pure arr
    | .ok .null | .error _ => pure #[]
    | _ => throw "upstream_export_hashes must be object"
  let allUpHashes ← match j.getObjVal? "all_upstream_export_hashes" with
    | .ok (.obj kvs) => do
      let mut arr : Array (String × String) := #[]
      for (k, v) in kvs.toArray do
        arr := arr.push (k, ← v.getStr?)
      pure arr
    | .ok .null | .error _ => pure upHashes
    | _ => throw "all_upstream_export_hashes must be object"
  let localAuto := getOptStr j "local_module_auto_digest" ""
  return {
    reqId := reqId
    moduleStr := modStr
    packageName := getOptStr j "package_name" ""
    fileName := fileName
    content := content
    localModules := localMods
    localModAutoDigest := localAuto
    exportedModAutoDigest := getOptStr j "exported_module_auto_digest" localAuto
    trackedInputsDigest := getOptStr j "tracked_inputs_digest" ""
    upstreamExportHashes := upHashes
    allUpstreamExportHashes := allUpHashes
    noCache := getOptBool j "no_cache" false
    writeIr := getOptBool j "write_ir" false
    verifyCodegen := getOptBool j "verify_codegen" false
    emitOleanBase := getOptStr j "emit_olean_base" ""
    limitAnonBytes := getOptNat j "limit_anon_bytes" 0
  }

private def writeJsonLine (outStream : IO.FS.Stream) (outMu : Std.Mutex Unit) (j : Json) : IO Unit := do
  let line := j.compress ++ "\n"
  outMu.atomically do
    outStream.putStr line
    outStream.flush


private def mkFileErrorDiagJson (fileName msg : String) : Json :=
  Json.mkObj [
    ("file", Json.str fileName),
    ("line", toJson (1 : Nat)),
    ("col", toJson (0 : Nat)),
    ("end_line", toJson (1 : Nat)),
    ("end_col", toJson (0 : Nat)),
    ("severity", Json.str "error"),
    ("is_sorry", Json.bool false),
    ("message", Json.str msg)
  ]

private def mkCheckRespJson
    (reqId : Nat) (ok cancelled tainted : Bool)
    (theoremsTotal theoremHits theoremMisses sorryCount : Nat)
    (sorryDecls oleanParts irParts : Array String)
    (exportHash modAutoHash axiomDigest : String)
    (detectedExclusive : Bool) (notices : Array String)
    (elapsed : Nat) (diags : Array Json)
    (privExportHash : String := "")
    (peakAnonBytes : Nat := 0)
    (storedProofs : Array (String × String) := #[])
    (stubbedAuxDecls : Array AuxDeclSig := #[]) : Json :=
  Json.mkObj [
    ("op", Json.str "check_resp"),
    ("req_id", toJson reqId),
    ("ok", Json.bool ok),
    ("cancelled", Json.bool cancelled),
    ("tainted_worker", Json.bool tainted),
    ("theorems_total", toJson theoremsTotal),
    ("theorem_hits", toJson theoremHits),
    ("theorem_misses", toJson theoremMisses),
    ("sorry_count", toJson sorryCount),
    ("sorry_decls", Json.arr (sorryDecls.map Json.str)),
    ("olean_parts", Json.arr (oleanParts.map Json.str)),
    ("ir_parts", Json.arr (irParts.map Json.str)),
    ("olean_export_hash", Json.str exportHash),
    ("private_export_hash", Json.str privExportHash),
    ("module_automation_hash", Json.str modAutoHash),
    ("axiom_digest", Json.str axiomDigest),
    ("detected_exclusive", Json.bool detectedExclusive),
    ("notices", Json.arr (notices.map Json.str)),
    ("elapsed_ms", toJson elapsed),
    ("diags", Json.arr diags),
    ("peak_anon_bytes", toJson peakAnonBytes),
    ("stored_proofs", Json.arr (storedProofs.map fun (k, p) => Json.mkObj [
      ("key", Json.str k),
      ("payload", Json.str p)
    ])),
    ("stubbed_aux_decls", Json.arr (stubbedAuxDecls.map auxDeclToJson))
  ]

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

private def linterBaseline (warm : WarmState) : LinterBaseline :=
  {
    coreCmdLinters := warm.coreCmdLinters
    initCmdLinters := warm.initCmdLinters
    initStatefulCount := warm.initStatefulCount
    initModLinters := warm.initModLinters
  }

private def runCheckBody
    (warm : WarmState) (proofCache : ProofCache)
    (req : CheckRequest) (semOpts : Options) (t0 : Nat)
    (cancelTk : RequestCancelState) : IO Json := do
  let modName := parseModuleName req.moduleStr
  let pkgOpt : Option PkgId := if req.packageName.isEmpty then none else some req.packageName
  let env0 := warm.baseEnv.setMainModule modName |>.setModulePackage pkgOpt
  let exploreOpts := mkExploreOpts semOpts req.writeIr req.verifyCodegen

  let mut localModIdxs : Std.HashSet ModuleIdx := {}
  for lm in req.localModules do
    if let some idx := env0.getModuleIdx? (parseModuleName lm) then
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
  let hdrVisible := (hdrParseMsgs ++ portMsgs ++ depMsgs).toArray.filter
    fun m => !(m.isSilent && m.severity != .error)
  let mut allMsgs : Array Message := hdrVisible
  let mut hasErrors := hdrParseMsgs.hasErrors || portMsgs.hasErrors || depMsgs.hasErrors

  let mut pstate := pstate0
  let mut cstate := Command.mkState env0 {} exploreOpts
  let mut curOptsDigest := computeScopeOptsDigest cstate.scopes.head!.opts
  let mut optsDirty := false
  let loopMemoRef ← IO.mkRef ({} : MerkleState)
  let axMemoRef ← IO.mkRef ({} : AxiomCollectorState)
  let mut localAxiomOverlay : NameMap (Array Name) := {}

  let initAudit ← auditRuntimeLinters (linterBaseline warm) cstate.env exploreOpts
  let skipStubReplay :=
    (hasSubstr ictx.inputString "#print" && hasSubstr ictx.inputString "axioms") ||
    hasSubstr ictx.inputString "collectAxioms" ||
    hasSubstr ictx.inputString "#min_imports" ||
    hasSubstr ictx.inputString "logAllMinImports" ||
    hasSubstr ictx.inputString "minImportsRequests"
  let envInitMinImports := isMinImportsActive env0 semOpts

  let mut fileAutoDigest := sha256 (HashBuf.putBool (HashBuf.putStr HashBuf.empty "LFAUTOv1") warm.isModule)
  let mut theoremsTotal : Nat := 0
  let mut theoremHits : Nat := 0
  let mut theoremMisses : Nat := 0
  let mut sorryCount : Nat := 0
  let mut sorryDecls : Array String := #[]
  let mut sorrySeen : NameSet := {}
  let mut cancelled := false
  let mut taintedWorker := envInitMinImports || initAudit.addedAfterInit
  let mut detectedExclusive := initAudit.detectedExclusive
  let mut bypassProofCache := envInitMinImports || initAudit.bypassProofCache
  let mut noticeArr : Array String := initAudit.notices
  let mut seenPostHeaderCmd := false
  let mut priorCmds : Array Syntax := #[]
  let mut cmdIdx : Nat := 0
  let mut outcomes : Array (Option PendingCmdOutcome) := #[]
  let mut pendingProofStores : Array (String × ProofCacheRecord) := #[]
  let mut stubbedAuxDecls : Array AuxDeclSig := #[]
  let mut reservedAuxNames : NameSet :=
    warm.stubbedImportAux.foldl (fun s n _ => s.insert n) {}
  let sampleSelfPeak (curPeak : Nat) : IO Nat := do
    match (← readSelfRssAnonBytes) with
    | some b => return max curPeak b
    | none => return curPeak
  let isOverLimit (peak : Nat) : Bool :=
    req.limitAnonBytes > 0 && peak > req.limitAnonBytes
  let mut peakSelfAnon : Nat := ← sampleSelfPeak 0

  let recordSorryDecl := fun (n : Name) (cnt : Nat) (arr : Array String) (seen : NameSet) =>
    if seen.contains n then (cnt, arr, seen)
    else (cnt + 1, arr.push n.toString, seen.insert n)

  while !cancelled do
    if (← cancelTk.isSet) then
      cancelled := true
      break
    let curIdx := cmdIdx
    cmdIdx := cmdIdx + 1
    let beginPos := pstate.pos
    let sc := cstate.scopes.head!
    if optsDirty then
      curOptsDigest := computeScopeOptsDigest sc.opts
      if isMinImportsActive cstate.env sc.opts then
        taintedWorker := true
        bypassProofCache := true
      let stepAudit ← auditRuntimeLinters (linterBaseline warm) cstate.env sc.opts
      if stepAudit.bypassProofCache then
        bypassProofCache := true
      if stepAudit.detectedExclusive then
        detectedExclusive := true
      if stepAudit.addedAfterInit then
        taintedWorker := true
      if !stepAudit.notices.isEmpty then
        noticeArr := pushUniqueStrings noticeArr stepAudit.notices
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
        cmdIdx := curIdx
        cmdStx := cmdStx
        parseMsgs := parseMsgArr
        parseErr := parseErr
        payload := .terminal raw
      })
      break

    let isLeadingSetOpt := cmdStx.isOfKind ``Parser.Command.set_option
    let wasFirstPostHeader := !seenPostHeaderCmd && !isLeadingSetOpt
    if !isLeadingSetOpt then
      seenPostHeaderCmd := true
    if cmdTouchesProcessGlobalRefs cstate.env sc.opts cmdStx then
      taintedWorker := true
      bypassProofCache := true
    priorCmds := priorCmds.push cmdStx

    let scopeFp := computeScopeFingerprint cstate.env req.packageName sc curOptsDigest
    let cls := classifyCommand cmdStx sc parseHadErr

    match cls with
    | .stubbableTheorem hasAttrs hdrDigest doclessDigest =>
      theoremsTotal := theoremsTotal + 1
      let (anchorByte, clampedEnd) :=
        computeClampedSpanBounds ictx.fileMap srcBytes.size beginPos psNext.pos cmdStx
      let spanDigest := computeCommandSpanDigest srcBytes anchorByte clampedEnd doclessDigest
      let identHash := computeIdentResolutionHash cstate.env sc cmdStx
      let keyHex := computeProofCacheKeyHex
        warm.toolchainDigest warm.externalEnvDigest req.localModAutoDigest req.trackedInputsDigest
        warm.isModule modName req.packageName scopeFp fileAutoDigest identHash spanDigest
      let allowCacheUse := !bypassProofCache && !wasFirstPostHeader
      let mut hitDone := false
      if !req.noCache && !skipStubReplay && allowCacheUse then
        let cands ← proofCache.lookup keyHex
        if !cands.isEmpty then
          if let some (stAfter, hitRec, hitMsgs) ← tryReplayCachedTheorem
              ictx cstate beginPos anchorByte cmdStx modName warm.stubSuppress
              localModIdxs loopMemoRef reservedAuxNames cands cancelTk then
            theoremHits := theoremHits + 1
            hitDone := true
            cstate := stAfter
            for (dn, axs) in hitRec.declAxioms do
              localAxiomOverlay := localAxiomOverlay.insert dn axs
            for aux in hitRec.auxDecls?.getD #[] do
              stubbedAuxDecls := stubbedAuxDecls.push aux
              reservedAuxNames := reservedAuxNames.insert aux.name
            outcomes := outcomes.push (some {
              cmdIdx := curIdx
              cmdStx := cmdStx
              parseMsgs := parseMsgArr
              parseErr := parseErr
              payload := .cachedHit hitMsgs hitRec.sorryDecls
            })
      if (← cancelTk.isSet) then
        cancelled := true
        break
      if !hitDone then
        theoremMisses := theoremMisses + 1
        let preEnv := cstate.env
        let (stAfter, raw) ← elabOneCmdAsync ictx cstate beginPos cmdStx cancelTk
        if (← cancelTk.isSet) then
          cancelled := true
          break
        cstate := stAfter
        optsDirty := true
        let miss? : Option DeferredMiss :=
          if !allowCacheUse || parseHadErr || raw.syncErr then none
          else some { keyHex, anchorByte, clampedEnd, preEnv, postEnv := cstate.env }
        outcomes := outcomes.push (some {
          cmdIdx := curIdx
          cmdStx := cmdStx
          parseMsgs := parseMsgArr
          parseErr := parseErr
          payload := .asyncCmd raw parseHadErr preEnv cstate.env true false miss?
        })
      if hasAttrs then
        let mut hb := HashBuf.putStr HashBuf.empty "LFTHMAUTO"
        hb := HashBuf.putRaw32 hb fileAutoDigest
        hb := HashBuf.putRaw32 hb scopeFp
        hb := HashBuf.putRaw32 hb hdrDigest
        fileAutoDigest := sha256 hb

    | .pureNoop =>
      let preEnv := cstate.env
      let (stAfter, raw) ← elabOneCmdAsync ictx cstate beginPos cmdStx cancelTk
      if (← cancelTk.isSet) then
        cancelled := true
        break
      cstate := stAfter
      optsDirty := true
      outcomes := outcomes.push (some {
        cmdIdx := curIdx
        cmdStx := cmdStx
        parseMsgs := parseMsgArr
        parseErr := parseErr
        payload := .asyncCmd raw parseHadErr preEnv cstate.env false false none
      })

    | .plainValueDecl =>
      let preEnv := cstate.env
      let (stAfter, raw) ← elabOneCmdAsync ictx cstate beginPos cmdStx cancelTk
      if (← cancelTk.isSet) then
        cancelled := true
        break
      cstate := stAfter
      optsDirty := true
      outcomes := outcomes.push (some {
        cmdIdx := curIdx
        cmdStx := cmdStx
        parseMsgs := parseMsgArr
        parseErr := parseErr
        payload := .asyncCmd raw parseHadErr preEnv cstate.env true false none
      })

    | .automationMutator fullDigest =>
      let preEnv := cstate.env
      let (stAfter, raw) ← elabOneCmdAsync ictx cstate beginPos cmdStx cancelTk
      if (← cancelTk.isSet) then
        cancelled := true
        break
      cstate := stAfter
      optsDirty := true
      outcomes := outcomes.push (some {
        cmdIdx := curIdx
        cmdStx := cmdStx
        parseMsgs := parseMsgArr
        parseErr := parseErr
        payload := .asyncCmd raw parseHadErr preEnv cstate.env true true none
      })
      let mut hb := HashBuf.putStr HashBuf.empty "LFMUTAUTO"
      hb := HashBuf.putRaw32 hb fileAutoDigest
      hb := HashBuf.putRaw32 hb scopeFp
      hb := HashBuf.putRaw32 hb fullDigest
      fileAutoDigest := sha256 hb
      loopMemoRef.set {}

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
        let visEnd := endMsgs.filter (fun m => !(m.isSilent && m.severity != .error))
        allMsgs := allMsgs ++ visEnd
        if emitOlean && (hasLinterMsg out.parseMsgs || hasLinterMsg visEnd) then
          cmdLintBatches := cmdLintBatches.push (none, msgsToLog (out.parseMsgs ++ visEnd))
      | .cachedHit hitMsgs hitSorryDecls =>
        allMsgs := allMsgs ++ hitMsgs
        if emitOlean && (hasLinterMsg out.parseMsgs || hasLinterMsg hitMsgs) then
          cmdLintBatches := cmdLintBatches.push (some out.cmdStx, msgsToLog (out.parseMsgs ++ hitMsgs))
        for n in hitSorryDecls do
          let (c', a', s') := recordSorryDecl n sorryCount sorryDecls sorrySeen
          sorryCount := c'; sorryDecls := a'; sorrySeen := s'
        if hitSorryDecls.isEmpty && hitMsgs.any isSorryMessage then
          sorryCount := sorryCount + 1
      | .asyncCmd raw parseHadErr preEnv postEnv checkDecls resetMemoAfter miss? =>
        if emitOlean then
          cqTasks := cqTasks ++ raw.cqTasks
        let (cmdMsgs, cmdErr) ← drainRawCmdRun raw
        cancelTk.release raw.cancelId
        peakSelfAnon ← sampleSelfPeak peakSelfAnon
        if (← cancelTk.isSet) then
          cancelled := true
          break
        if cmdErr then hasErrors := true
        let visibleMsgs := cmdMsgs.filter (fun m => !(m.isSilent && m.severity != .error))
        allMsgs := allMsgs ++ visibleMsgs
        if emitOlean && (hasLinterMsg out.parseMsgs || hasLinterMsg visibleMsgs) then
          cmdLintBatches := cmdLintBatches.push (some out.cmdStx, msgsToLog (out.parseMsgs ++ visibleMsgs))
        let cmdHadSorryMsg := cmdMsgs.any isSorryMessage
        match miss? with
        | some m =>
          let addedTop := collectNewMainDecls m.preEnv m.postEnv
          if !cmdErr then
            let addedFull := diffCheckedLocalConsts m.preEnv m.postEnv
            let postPriv := m.postEnv.setExporting false
            let mut auxConflict := false
            for ci in addedFull do
              if !Lean.isReservedName postPriv ci.name && reservedAuxNames.contains ci.name then
                auxConflict := true
                hasErrors := true
                allMsgs := allMsgs.push {
                  fileName := ictx.fileName
                  severity := .error
                  pos := ictx.fileMap.toPosition (out.cmdStx.getPos?.getD ⟨0⟩)
                  data := m!"'{ci.name}' has already been declared"
                }
            let sorryOwners := collectCmdSorryOwners addedTop addedFull cmdHadSorryMsg
            for n in sorryOwners do
              let (c', a', s') := recordSorryDecl n sorryCount sorryDecls sorrySeen
              sorryCount := c'; sorryDecls := a'; sorrySeen := s'
            if sorryOwners.isEmpty && cmdHadSorryMsg && addedTop.isEmpty then
              sorryCount := sorryCount + 1
            if !req.noCache && !parseHadErr && !bypassProofCache && !auxConflict then
              if let some rec ← buildTheoremCacheRecord?
                  ictx m.anchorByte m.clampedEnd m.preEnv m.postEnv addedTop addedFull sorryOwners
                  localModIdxs phase2Memo localAxiomOverlay axMemoRef cmdMsgs then
                pendingProofStores := pendingProofStores.push (m.keyHex, rec)
          else if cmdHadSorryMsg then
            if let some a0 := addedTop[0]? then
              let (c', a', s') := recordSorryDecl a0.name sorryCount sorryDecls sorrySeen
              sorryCount := c'; sorryDecls := a'; sorrySeen := s'
            else
              sorryCount := sorryCount + 1
        | none =>
          if checkDecls then
            let addedTop := collectNewMainDecls preEnv postEnv
            if !cmdErr then
              let addedFull := diffCheckedLocalConsts preEnv postEnv
              let postPriv := postEnv.setExporting false
              for ci in addedFull do
                if !Lean.isReservedName postPriv ci.name && reservedAuxNames.contains ci.name then
                  hasErrors := true
                  allMsgs := allMsgs.push {
                    fileName := ictx.fileName
                    severity := .error
                    pos := ictx.fileMap.toPosition (out.cmdStx.getPos?.getD ⟨0⟩)
                    data := m!"'{ci.name}' has already been declared"
                  }
              let sorryOwners := collectCmdSorryOwners addedTop addedFull cmdHadSorryMsg
              for n in sorryOwners do
                let (c', a', s') := recordSorryDecl n sorryCount sorryDecls sorrySeen
                sorryCount := c'; sorryDecls := a'; sorrySeen := s'
              if sorryOwners.isEmpty && cmdHadSorryMsg && addedTop.isEmpty then
                sorryCount := sorryCount + 1
            else if cmdHadSorryMsg then
              if let some a0 := addedTop[0]? then
                let (c', a', s') := recordSorryDecl a0.name sorryCount sorryDecls sorrySeen
                sorryCount := c'; sorryDecls := a'; sorrySeen := s'
              else
                sorryCount := sorryCount + 1
          else if cmdHadSorryMsg then
            sorryCount := sorryCount + 1
        if resetMemoAfter then
          phase2Memo.set {}

  outcomes := #[]
  if cancelled then
    cancelTk.trigger

  if allMsgs.any (·.severity == .error) then
    hasErrors := true

  if !cancelled && !cstate.scopes.isEmpty then
    let endAudit ← auditRuntimeLinters (linterBaseline warm) cstate.env cstate.scopes.head!.opts
    if endAudit.detectedExclusive then
      detectedExclusive := true
    if endAudit.addedAfterInit then
      taintedWorker := true
    if !endAudit.notices.isEmpty then
      noticeArr := pushUniqueStrings noticeArr endAudit.notices

  peakSelfAnon ← sampleSelfPeak peakSelfAnon
  let mut exceededLimit := isOverLimit peakSelfAnon
  let ok := !cancelled && !hasErrors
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
  if ok && !exceededLimit then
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
    axiomDigest ← computeModuleAxiomDigest cstate.env env0.constGen localAxiomOverlay axMemoRef
    if !req.emitOleanBase.isEmpty then
      try
        let mut emitEnv := cstate.env
        for task in cqTasks do
          let entries := task.get
          if !entries.isEmpty then
            emitEnv := Linter.codeQualityLogExt.modifyState emitEnv (· ++ entries)
        cqTasks := #[]
        emitEnv ← Linter.recordLints ictx.fileMap emitEnv cmdLintBatches
        cmdLintBatches := #[]
        let (op, ip) ← emitModuleAtomically emitEnv req.emitOleanBase req.writeIr req.reqId
        peakSelfAnon ← sampleSelfPeak peakSelfAnon
        if isOverLimit peakSelfAnon then
          exceededLimit := true
          for p in op ++ ip do
            removeFileQuiet p
        else
          oleanParts := op
          irParts := ip
      catch e =>
        emitErrMsg := some (toString e)

  let mut stagedOrder : Array String := #[]
  let mut stagedMap : Std.HashMap String String := {}
  if !cancelled && !exceededLimit && emitErrMsg.isNone then
    for (keyHex, rec) in pendingProofStores do
      let payload ← proofCache.stageRecord keyHex rec
      if !stagedMap.contains keyHex then
        stagedOrder := stagedOrder.push keyHex
      stagedMap := stagedMap.insert keyHex payload
      peakSelfAnon ← sampleSelfPeak peakSelfAnon
    if isOverLimit peakSelfAnon then
      exceededLimit := true
      for p in oleanParts ++ irParts do
        removeFileQuiet p
      oleanParts := #[]
      irParts := #[]
      stagedOrder := #[]
      stagedMap := {}
  let storedProofs : Array (String × String) :=
    stagedOrder.filterMap fun k => stagedMap[k]?.map fun p => (k, p)

  peakSelfAnon ← sampleSelfPeak peakSelfAnon
  let mut diagJsons ← allMsgs.mapM (fun m => (msgToJson m : IO Json))
  let finalOk := ok && !exceededLimit && emitErrMsg.isNone
  if let some em := emitErrMsg then
    diagJsons := diagJsons.push (mkFileErrorDiagJson req.fileName s!"failed to write exploration .olean: {em}")
  let elapsed := (← IO.monoMsNow) - t0
  return mkCheckRespJson
    req.reqId finalOk cancelled taintedWorker
    theoremsTotal theoremHits theoremMisses sorryCount
    sorryDecls oleanParts irParts
    exportHash modAutoHash axiomDigest
    detectedExclusive noticeArr elapsed diagJsons privExportHash
    peakSelfAnon storedProofs stubbedAuxDecls

private def runCheck
    (warm : WarmState) (proofCache : ProofCache)
    (req : CheckRequest) (cancelTk : RequestCancelState) : IO Json := do
  let t0 ← IO.monoMsNow
  let (semOpts, optErrs) := (warm.resolvedSemOpts, warm.semOptErrors)
  if !optErrs.isEmpty then
    let elapsed := (← IO.monoMsNow) - t0
    return mkCheckRespJson
      req.reqId false false false 0 0 0 0 #[] #[] #[] "" "" "" false #[] elapsed
      (optErrs.map (mkFileErrorDiagJson req.fileName))
  runCheckBody warm proofCache req semOpts t0 cancelTk

private def runInit (j : Json) : IO (Option WarmState × Json) := do
  let t0 ← IO.monoMsNow
  try
    let tcDigest := getOptStr j "toolchain_digest" ""
    let extDigest := getOptStr j "external_env_digest" ""
    let isModule := getOptBool j "is_module" false
    let isPrelude := getOptBool j "prelude" false
    let impsJson ← IO.ofExcept <| match j.getObjVal? "imports" with
      | .ok (.arr a) => .ok a
      | .ok .null | .error _ => .ok #[]
      | _ => .error "imports must be array"
    let mut parsedImps : Array Import := #[]
    for ij in impsJson do
      let mStr ← IO.ofExcept ((ij.getObjVal? "module") >>= (·.getStr?))
      let impAll := getOptBool ij "import_all" false
      let isExp := getOptBool ij "is_exported" (!isModule)
      let isMeta := getOptBool ij "is_meta" false
      parsedImps := parsedImps.push {
        module := parseModuleName mStr
        importAll := impAll
        isExported := isExp || !isModule
        isMeta := isMeta
      }
    if !isPrelude && !parsedImps.any (fun i => i.module == `Init && !i.isMeta) then
      parsedImps := #[{ module := `Init }, { module := `Init, isMeta := true }] ++ parsedImps

    let artsJson ← IO.ofExcept <| match j.getObjVal? "local_arts" with
      | .ok (.arr a) => .ok a
      | .ok .null | .error _ => .ok #[]
      | _ => .error "local_arts must be array"
    let mut artsMap : NameMap ImportArtifacts := {}
    let mut stubbedLocalArts : Array (Name × Bool × Array AuxDeclSig) := #[]
    for aj in artsJson do
      let mStr ← IO.ofExcept ((aj.getObjVal? "module") >>= (·.getStr?))
      let modNm := parseModuleName mStr
      let oParts ← IO.ofExcept <| match aj.getObjVal? "olean_parts" with
        | .ok (.arr a) => a.mapM (fun x => System.FilePath.mk <$> x.getStr?)
        | _ => .ok #[]
      let iParts ← IO.ofExcept <| match aj.getObjVal? "ir_parts" with
        | .ok (.arr a) => a.mapM (fun x => System.FilePath.mk <$> x.getStr?)
        | _ => .ok #[]
      artsMap := artsMap.insert modNm (.ofArrays #[oParts, iParts])
      let impAll := getOptBool aj "import_all" false
      let auxArr ← IO.ofExcept <| match aj.getObjVal? "stubbed_aux_decls" with
        | .ok (.arr a) => a.mapM auxDeclFromJson?
        | .ok .null | .error _ => .ok #[]
        | _ => .error "stubbed_aux_decls must be array"
      if !auxArr.isEmpty then
        stubbedLocalArts := stubbedLocalArts.push (modNm, impAll, auxArr)

    let rawSemOpts ← IO.ofExcept <| match j.getObjVal? "semantic_opts" with
      | .ok (.arr a) => a.mapM parseRawSemOptJson
      | .ok .null | .error _ => .ok #[]
      | _ => .error "semantic_opts must be array"

    let dynlibs ← IO.ofExcept <| match j.getObjVal? "dynlibs" with
      | .ok (.arr a) => a.mapM (fun x => System.FilePath.mk <$> x.getStr?)
      | .ok .null | .error _ => .ok #[]
      | _ => .error "dynlibs must be array"
    let pluginsJson ← IO.ofExcept <| match j.getObjVal? "plugins" with
      | .ok (.arr a) => .ok a
      | .ok .null | .error _ => .ok #[]
      | _ => .error "plugins must be array"
    let plugins ← IO.ofExcept <| pluginsJson.mapM (fun pj =>
      match pj with
      | .str s => .ok (Plugin.ofFilePath s)
      | _ => Plugin.fromJson? pj)
    for dl in dynlibs do
      Lean.loadDynlib dl

    -- Synthetic header initialization runs before imported libraries register their option tables
    -- and without source-level `-- deprecated_module: ignore` trivia; each `runCheck` runs
    -- `checkDeprecatedImports` against the real `HeaderSyntax` and resolved `exploreOpts`.
    let coreCmdLinters : NameSet :=
      (← Command.lintersRef.get).foldl (fun s l => s.insert (canonicalLinterName l.name)) {}
    let preOptDecls ← getOptionDecls
    let (preOpts, _) := resolveSemanticOpts preOptDecls true Options.empty rawSemOpts
    let initOpts := preOpts.setBool `linter.deprecated.module false
    let ictx := Parser.mkInputContext "" "<lean-fast-header>"
    let (baseEnv, hdrMsgs) ← Elab.processHeaderCore
      0 parsedImps isModule initOpts .empty ictx
      (trustLevel := 0) (plugins := plugins) (leakEnv := true)
      (mainModule := .anonymous) (package? := none) (arts := artsMap)
    let elapsed := (← IO.monoMsNow) - t0
    let visible := hdrMsgs.toArray.filter (fun m => !(m.isSilent && m.severity != .error))
    let diagJsons ← visible.mapM (fun m => (msgToJson m : IO Json))
    if hdrMsgs.hasErrors then
      let errStrs ← visible.filter (·.severity == .error) |>.toList.mapM (·.data.toString)
      return (none, Json.mkObj [
        ("op", Json.str "init_ack"),
        ("ok", Json.bool false),
        ("import_ms", toJson elapsed),
        ("diags", Json.arr diagJsons),
        ("fatal_err", Json.str ("; ".intercalate errStrs))
      ])
    let baseEnvPriv := baseEnv.setExporting false
    let mut stubbedImportAux : NameMap (Name × AuxDeclSig) := {}
    let mut conflictErr? : Option String := none
    for (modNm, impAll, auxArr) in stubbedLocalArts do
      if conflictErr?.isSome then break
      if (baseEnvPriv.getModuleIdx? modNm).isNone then continue
      for aux in auxArr do
        if Lean.isReservedName baseEnvPriv aux.name then
          continue
        if isModule && !impAll && !aux.isExported then
          continue
        if let some existing := baseEnvPriv.findAsync? aux.name (skipRealize := true) then
          let ownerMod := match baseEnvPriv.getModuleIdxFor? aux.name with
            | some idx => baseEnvPriv.header.moduleNames[idx.toNat]?.getD .anonymous
            | none => .anonymous
          if ownerMod != modNm then
            let ev := existing.toConstantVal
            let sameThm := aux.isTheorem &&
              (existing.kind == .thm || (isModule && existing.kind == .axiom)) &&
              ev.levelParams == aux.levelParams &&
              exprStructHex ev.type == aux.typeHex
            if !sameThm then
              conflictErr? := some s!"import {modNm} failed, environment already contains '{aux.name}' from {ownerMod}"
              break
        if let some (firstMod, firstAux) := stubbedImportAux.find? aux.name then
          if firstMod != modNm then
            let sameThm := aux.isTheorem && firstAux.isTheorem &&
              firstAux.levelParams == aux.levelParams &&
              firstAux.typeHex == aux.typeHex
            if !sameThm then
              conflictErr? := some s!"import {modNm} failed, environment already contains '{aux.name}' from {firstMod}"
              break
        else
          stubbedImportAux := stubbedImportAux.insert aux.name (modNm, aux)
    if let some errMsg := conflictErr? then
      return (none, Json.mkObj [
        ("op", Json.str "init_ack"),
        ("ok", Json.bool false),
        ("import_ms", toJson elapsed),
        ("diags", Json.arr diagJsons),
        ("fatal_err", Json.str errMsg)
      ])
    let initCmdLinters : NameSet :=
      (← Command.lintersRef.get).foldl (fun s l => s.insert (canonicalLinterName l.name)) {}
    let initStatefulCount := (← Command.statefulLintersRef.get).size
    let initModLinters : NameSet :=
      (← Command.moduleLintersRef.get).foldl (fun s m => s.insert m.name) {}
    let optDecls ← getOptionDecls
    let (resolvedSemOpts, semOptErrors) := resolveSemanticOpts optDecls false Options.empty rawSemOpts
    let stubSuppress := buildStubSuppressEntries optDecls
    let warm : WarmState := {
      baseEnv := baseEnv
      isModule := isModule
      isPrelude := isPrelude
      parsedImports := parsedImps
      toolchainDigest := tcDigest
      externalEnvDigest := extDigest
      optDecls := optDecls
      rawSemOpts := rawSemOpts
      resolvedSemOpts := resolvedSemOpts
      semOptErrors := semOptErrors
      stubSuppress := stubSuppress
      coreCmdLinters := coreCmdLinters
      initCmdLinters := initCmdLinters
      initStatefulCount := initStatefulCount
      initModLinters := initModLinters
      stubbedImportAux := stubbedImportAux
    }
    return (some warm, Json.mkObj [
      ("op", Json.str "init_ack"),
      ("ok", Json.bool true),
      ("import_ms", toJson elapsed),
      ("diags", Json.arr diagJsons),
      ("fatal_err", Json.str "")
    ])
  catch e =>
    let elapsed := (← IO.monoMsNow) - t0
    return (none, Json.mkObj [
      ("op", Json.str "init_ack"),
      ("ok", Json.bool false),
      ("import_ms", toJson elapsed),
      ("diags", Json.arr #[]),
      ("fatal_err", Json.str (toString e))
    ])

@[extern "lean_fast_stdin_read_line"]
private opaque readStdinLine : IO String

private structure CliConfig where
  sysroot       : Option System.FilePath := none
  outFd         : Option String := none
  outFile       : Option System.FilePath := none
  proofCacheRPC : Bool := false
  searchPaths   : List System.FilePath := []

private partial def parseCliArgs : List String → CliConfig → Except String CliConfig
  | [], cfg => .ok { cfg with searchPaths := cfg.searchPaths.reverse }
  | "--sysroot" :: v :: rest, cfg => parseCliArgs rest { cfg with sysroot := some v }
  | "--out-fd" :: v :: rest, cfg => parseCliArgs rest { cfg with outFd := some v }
  | "--out-file" :: v :: rest, cfg => parseCliArgs rest { cfg with outFile := some v }
  | "--proof-cache-rpc" :: rest, cfg => parseCliArgs rest { cfg with proofCacheRPC := true }
  | "--search-path" :: v :: rest, cfg => parseCliArgs rest { cfg with searchPaths := System.FilePath.mk v :: cfg.searchPaths }
  | flag :: _, _ => .error s!"unknown or incomplete argument: {flag}"

private def openOutStream (cfg : CliConfig) : IO IO.FS.Stream := do
  if let some fd := cfg.outFd then
    let p : System.FilePath ←
      if fd.all Char.isDigit then
        let procFd : System.FilePath := s!"/proc/self/fd/{fd}"
        if (← procFd.pathExists) then pure procFd else pure s!"/dev/fd/{fd}"
      else
        pure fd
    let h ← IO.FS.Handle.mk p .write
    return IO.FS.Stream.ofHandle h
  if let some fp := cfg.outFile then
    let h ← IO.FS.Handle.mk fp .write
    return IO.FS.Stream.ofHandle h
  throw <| IO.userError "missing --out-fd or --out-file"

unsafe def main (args : List String) : IO UInt32 := do
  let cfg ← match parseCliArgs args {} with
    | .ok c => pure c
    | .error e =>
      IO.eprintln s!"lean-fast-worker: {e}"
      return 2
  let some sysroot := cfg.sysroot | do
    IO.eprintln "lean-fast-worker: --sysroot is required"
    return 2
  let outStream ← openOutStream cfg
  let outMu ← Std.Mutex.new ()

  Lean.initSearchPath sysroot cfg.searchPaths
  Lean.enableInitializersExecution

  let pendingProofGets ← Std.Mutex.new ((false, (0 : Nat), ({} : Std.HashMap Nat (IO.Promise (Option String)))))
  let drainPendingProofGets : IO Unit := do
    let waiters ← pendingProofGets.atomically do
      let (_, nextId, m) ← get
      set (true, nextId, ({} : Std.HashMap Nat (IO.Promise (Option String))))
      return m.toArray.map Prod.snd
    for p in waiters do
      p.resolve none
  let fetchProof? : Option (String → IO (Option String)) :=
    if !cfg.proofCacheRPC then none
    else some fun keyHex => do
      let p? ← pendingProofGets.atomically do
        let (closed, nextId, m) ← get
        if closed then return none
        let id := nextId + 1
        let p ← IO.Promise.new
        set (false, id, m.insert id p)
        return some (id, p)
      let some (id, p) := p? | return none
      try
        writeJsonLine outStream outMu <| Json.mkObj [
          ("op", Json.str "proof_get"),
          ("id", toJson id),
          ("key", Json.str keyHex)
        ]
      catch _ =>
        let _ ← pendingProofGets.atomically do
          let (closed, nextId, m) ← get
          set (closed, nextId, m.erase id)
        p.resolve none
        return none
      return ← IO.wait (p.resultD none)

  let proofCache ← ProofCache.new fetchProof?
  let activeCancels ← Std.Mutex.new ({} : Std.HashMap Nat RequestCancelState)
  let inFlightTasks ← Std.Mutex.new (#[] : Array (Task (Except IO.Error Unit)))

  let mut warm? : Option WarmState := none
  let mut initAttempted := false
  let mut checkAttempted := false

  repeat
    let line ← readStdinLine
    if line.isEmpty then
      break
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then
      continue
    let parsed ← pure (Json.parse trimmed)
    match parsed with
    | .error err =>
      writeJsonLine outStream outMu <| Json.mkObj [
        ("op", Json.str "init_ack"),
        ("ok", Json.bool false),
        ("import_ms", toJson (0 : Nat)),
        ("diags", Json.arr #[]),
        ("fatal_err", Json.str s!"invalid JSON frame: {err}")
      ]
    | .ok j =>
      let op := getOptStr j "op" ""
      match op with
      | "init" =>
        -- A worker maps `.olean` CompactedRegions at fixed module-derived virtual addresses;
        -- allowing a second import phase in-process risks base_addr collisions or stale state.
        if initAttempted then
          writeJsonLine outStream outMu <| Json.mkObj [
            ("op", Json.str "init_ack"),
            ("ok", Json.bool false),
            ("import_ms", toJson (0 : Nat)),
            ("diags", Json.arr #[]),
            ("fatal_err", Json.str "init already executed in this worker process")
          ]
        else
          initAttempted := true
          let (w?, resp) ← runInit j
          warm? := w?
          writeJsonLine outStream outMu resp
          if w?.isNone then break
      | "check" =>
        match warm? with
        | none =>
          let reqId := (j.getObjVal? "req_id" >>= (·.getNat?)).toOption.getD 0
          writeJsonLine outStream outMu <| mkCheckRespJson
            reqId false false false 0 0 0 0 #[] #[] #[] "" "" "" false #[] 0
            #[mkFileErrorDiagJson "<worker>" "worker received check before successful init"]
        | some warm =>
          if checkAttempted then
            let reqId := (j.getObjVal? "req_id" >>= (·.getNat?)).toOption.getD 0
            writeJsonLine outStream outMu <| mkCheckRespJson
              reqId false false false 0 0 0 0 #[] #[] #[] "" "" "" false #[] 0
              #[mkFileErrorDiagJson "<worker>" "check already executed in this worker process"]
          else
            match parseCheckRequest j with
            | .error perr =>
              let reqId := (j.getObjVal? "req_id" >>= (·.getNat?)).toOption.getD 0
              writeJsonLine outStream outMu <| mkCheckRespJson
                reqId false false false 0 0 0 0 #[] #[] #[] "" "" "" false #[] 0
                #[mkFileErrorDiagJson "<worker>" s!"malformed check request: {perr}"]
            | .ok req =>
              checkAttempted := true
              let cancelTk ← RequestCancelState.new
              activeCancels.atomically do modify (·.insert req.reqId cancelTk)
              let t ← IO.asTask (prio := .dedicated) do
                try
                  let resp ← try
                    runCheck warm proofCache req cancelTk
                  catch e =>
                    pure <| mkCheckRespJson
                      req.reqId false (← cancelTk.isSet) false 0 0 0 0 #[] #[] #[] "" "" "" false #[] 0
                      #[mkFileErrorDiagJson req.fileName s!"internal worker error: {e}"]
                  writeJsonLine outStream outMu resp
                finally
                  activeCancels.atomically do modify (·.erase req.reqId)
              inFlightTasks.atomically do
                let cur ← get
                let stillRunning ← cur.filterM (fun tk => return !(← IO.hasFinished tk))
                set (stillRunning.push t)
      | "proof_get_resp" =>
        if let .ok id := j.getObjVal? "id" >>= (·.getNat?) then
          let found := getOptBool j "found" false
          let payload? : Option String :=
            if found then some (getOptStr j "payload" "") else none
          let p? ← pendingProofGets.atomically do
            let (closed, nextId, m) ← get
            let hit := m[id]?
            set (closed, nextId, m.erase id)
            return hit
          if let some p := p? then
            p.resolve payload?
      | "cancel" =>
        if let .ok reqId := j.getObjVal? "req_id" >>= (·.getNat?) then
          let tk? ← activeCancels.atomically do return (← get)[reqId]?
          if let some tk := tk? then
            tk.trigger
      | "shutdown" =>
        let allC ← activeCancels.atomically do return (← get).toArray.map Prod.snd
        for c in allC do
          c.trigger
        break
      | _ =>
        pure ()

  drainPendingProofGets
  let remaining ← inFlightTasks.atomically get
  for t in remaining do
    let _ := t.get
  return 0

end LeanFastWorker

unsafe def main (args : List String) : IO UInt32 :=
  LeanFastWorker.main args
