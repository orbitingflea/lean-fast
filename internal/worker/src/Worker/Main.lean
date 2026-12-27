import Lean
import Worker.Crypto
import Worker.Compat
import Worker.LinterAudit
import Worker.Elab
import Worker.ProofCache
import Worker.Check

namespace LeanFastWorker

open Lean Elab Command

private def writeJsonLine (outStream : IO.FS.Stream) (outMu : Std.Mutex Unit) (j : Json) : IO Unit := do
  let line := j.compress ++ "\n"
  outMu.atomically do
    outStream.putStr line
    outStream.flush

private def mkInitAckJson (ok : Bool) (diags : Array Json := #[]) (fatalErr : String := "") : Json :=
  Json.mkObj [
    ("op", Json.str "init_ack"),
    ("ok", Json.bool ok),
    ("diags", Json.arr diags),
    ("fatal_err", Json.str fatalErr)
  ]

private def parseCheckRequest (j : Json) : Except String CheckRequest := do
  let reqId ← (← j.getObjVal? "req_id").getNat?
  let modStr ← (← j.getObjVal? "module").getStr?
  let fileName ← (← j.getObjVal? "file_name").getStr?
  let content ← (← j.getObjVal? "content").getStr?
  let localMods ← match j.getObjVal? "local_modules" with
    | .ok (.arr a) => a.mapM (·.getStr?)
    | .ok .null | .error _ => pure #[]
    | _ => throw "local_modules must be array"
  let parseHashMap (field : String) (fallback : Array (String × String)) : Except String (Array (String × String)) :=
    match j.getObjVal? field with
    | .ok (.obj kvs) => kvs.toArray.mapM fun (k, v) => return (k, ← v.getStr?)
    | .ok .null | .error _ => pure fallback
    | _ => throw s!"{field} must be object"
  let upHashes ← parseHashMap "upstream_export_hashes" #[]
  let allUpHashes ← parseHashMap "all_upstream_export_hashes" upHashes
  let localAuto := getOptStr j "local_module_auto_digest" ""
  return {
    reqId
    moduleStr := modStr
    packageName := getOptStr j "package_name" ""
    fileName
    content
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

private def checkResultToJson (r : CheckResult) : Json :=
  Json.mkObj [
    ("op", Json.str "check_resp"),
    ("req_id", toJson r.reqId),
    ("ok", Json.bool r.ok),
    ("cancelled", Json.bool r.cancelled),
    ("theorems_total", toJson r.theoremsTotal),
    ("theorem_hits", toJson r.theoremHits),
    ("sorry_count", toJson r.sorryCount),
    ("sorry_decls", Json.arr (r.sorryDecls.map Json.str)),
    ("olean_parts", Json.arr (r.oleanParts.map Json.str)),
    ("ir_parts", Json.arr (r.irParts.map Json.str)),
    ("olean_export_hash", Json.str r.exportHash),
    ("private_export_hash", Json.str r.privExportHash),
    ("module_automation_hash", Json.str r.modAutoHash),
    ("axiom_digest", Json.str r.axiomDigest),
    ("diags", Json.arr r.diags),
    ("peak_anon_bytes", toJson r.peakAnonBytes),
    ("stored_proofs", Json.arr (r.storedProofs.map fun (k, p) => Json.mkObj [
      ("key", Json.str k),
      ("payload", Json.str p)
    ]))
  ]

private def mkCheckErrorResp (reqId : Nat) (cancelled : Bool) (fileName msg : String) : Json :=
  checkResultToJson { reqId, cancelled, diags := #[mkFileErrorDiagJson fileName msg] }

private def parseLocalArts (artsJson : Array Json) : IO (NameMap ImportArtifacts) := do
  let mut artsMap : NameMap ImportArtifacts := {}
  for aj in artsJson do
    let mStr ← IO.ofExcept ((aj.getObjVal? "module") >>= (·.getStr?))
    let oParts ← IO.ofExcept <| match aj.getObjVal? "olean_parts" with
      | .ok (.arr a) => a.mapM (fun x => System.FilePath.mk <$> x.getStr?)
      | _ => .ok #[]
    let iParts ← IO.ofExcept <| match aj.getObjVal? "ir_parts" with
      | .ok (.arr a) => a.mapM (fun x => System.FilePath.mk <$> x.getStr?)
      | _ => .ok #[]
    artsMap := artsMap.insert (parseLeanName mStr) (.ofArrays #[oParts, iParts])
  return artsMap

private def runCollectAxioms : IO UInt32 := do
  try
    let artsMap ← match ← IO.getEnv "LEAN_FAST_AXIOM_ARTS" with
      | none | some "" => pure {}
      | some path =>
        let raw ← IO.FS.readFile path
        let artsJson ← IO.ofExcept <| match Json.parse raw with
          | .ok (.arr a) => .ok a
          | .ok _ => .error "LEAN_FAST_AXIOM_ARTS must be a JSON array"
          | .error e => .error e
        parseLocalArts artsJson
    let reqLine ← (← IO.getStdin).readToEnd
    let out ← handleCollectAxiomsJson reqLine artsMap
    IO.println out
    return 0
  catch e =>
    IO.eprintln s!"lean-fast-worker collect-axioms: {e}"
    return 1

private def runInit (j : Json) : IO (Option WarmState × Json) := do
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
        module := parseLeanName mStr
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
    let artsMap ← parseLocalArts artsJson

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
    let preOptDecls ← getOptionDecls
    let (preOpts, _) := resolveSemanticOpts preOptDecls true Options.empty rawSemOpts
    applyRestrictMeta preOpts
    for dl in dynlibs do
      Lean.loadDynlib dl

    -- Synthetic header initialization runs before imported libraries register their option tables
    -- and without source-level `-- deprecated_module: ignore` trivia; `runCheck` runs
    -- `checkDeprecatedImports` against the real `HeaderSyntax` and resolved `exploreOpts`.
    let coreCmdLinters : NameSet :=
      (← Command.lintersRef.get).foldl (fun s l => s.insert (canonicalLinterName l.name)) {}
    let initOpts :=
      Compiler.compiler.postponeCompile.set (preOpts.setBool `linter.deprecated.module false) false
    let ictx := Parser.mkInputContext "" "<lean-fast-header>"
    let (baseEnv, hdrMsgs) ← Elab.processHeaderCore
      0 parsedImps isModule initOpts .empty ictx
      (trustLevel := 0) (plugins := plugins) (leakEnv := true)
      (mainModule := .anonymous) (package? := none) (arts := artsMap)
    let visible := hdrMsgs.toArray.filter (fun m => !(m.isSilent && m.severity != .error))
    let diagJsons ← visible.mapM (fun m => (msgToJson m : IO Json))
    if hdrMsgs.hasErrors then
      let errStrs ← visible.filter (·.severity == .error) |>.toList.mapM (·.data.toString)
      return (none, mkInitAckJson false diagJsons ("; ".intercalate errStrs))
    let optDecls ← getOptionDecls
    let (resolvedSemOpts, semOptErrors) := resolveSemanticOpts optDecls false Options.empty rawSemOpts
    let stubSuppress := buildStubSuppressEntries optDecls
    let warm : WarmState := {
      baseEnv
      isModule
      isPrelude
      parsedImports := parsedImps
      toolchainDigest := tcDigest
      externalEnvDigest := extDigest
      resolvedSemOpts
      semOptErrors
      stubSuppress
      coreCmdLinters
    }
    return (some warm, mkInitAckJson true diagJsons)
  catch e =>
    return (none, mkInitAckJson false #[] (toString e))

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
  if args.head? == some "collect-axioms" then
    return ← runCollectAxioms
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
  let activeCancel ← Std.Mutex.new (none : Option (Nat × RequestCancelState))
  let mut inFlightTask? : Option (Task (Except IO.Error Unit)) := none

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
    match Json.parse trimmed with
    | .error err =>
      writeJsonLine outStream outMu <| mkInitAckJson false #[] s!"invalid JSON frame: {err}"
    | .ok j =>
      match getOptStr j "op" "" with
      | "init" =>
        -- A worker maps `.olean` CompactedRegions at fixed module-derived virtual addresses;
        -- allowing a second import phase in-process risks base_addr collisions or stale state.
        if initAttempted then
          writeJsonLine outStream outMu <| mkInitAckJson false #[] "init already executed in this worker process"
        else
          initAttempted := true
          let (w?, resp) ← runInit j
          warm? := w?
          writeJsonLine outStream outMu resp
          if w?.isNone then break
      | "check" =>
        match warm? with
        | none =>
          writeJsonLine outStream outMu <|
            mkCheckErrorResp (getOptNat j "req_id") false "<worker>" "worker received check before successful init"
        | some warm =>
          if checkAttempted then
            writeJsonLine outStream outMu <|
              mkCheckErrorResp (getOptNat j "req_id") false "<worker>" "check already executed in this worker process"
          else
            match parseCheckRequest j with
            | .error perr =>
              writeJsonLine outStream outMu <|
                mkCheckErrorResp (getOptNat j "req_id") false "<worker>" s!"malformed check request: {perr}"
            | .ok req =>
              checkAttempted := true
              let cancelTk ← RequestCancelState.new
              activeCancel.atomically do set (some (req.reqId, cancelTk))
              let t ← IO.asTask (prio := .dedicated) do
                try
                  let resp ← try
                    checkResultToJson <$> runCheck warm proofCache req cancelTk
                  catch e =>
                    pure <| mkCheckErrorResp req.reqId (← cancelTk.isSet) req.fileName s!"internal worker error: {e}"
                  writeJsonLine outStream outMu resp
                finally
                  activeCancel.atomically do set (none : Option (Nat × RequestCancelState))
              inFlightTask? := some t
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
          let tk? ← activeCancel.atomically do
            match ← get with
            | some (activeId, tk) => return if activeId == reqId then some tk else none
            | none => return none
          if let some tk := tk? then
            tk.trigger
            drainPendingProofGets
      | "shutdown" =>
        break
      | _ =>
        pure ()

  if let some (_, tk) ← activeCancel.atomically get then
    tk.trigger
  drainPendingProofGets
  if let some t := inFlightTask? then
    let _ := t.get
  return 0

end LeanFastWorker

unsafe def main (args : List String) : IO UInt32 :=
  LeanFastWorker.main args
