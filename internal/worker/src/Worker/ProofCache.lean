import Lean
import Worker.Crypto
import Worker.EnvHash
import Worker.Elab

namespace LeanFastWorker

open Lean Elab Command

structure AddedDeclSig where
  name        : Name
  levelParams : List Name
  typeHex     : String
  deriving BEq, Repr, Inhabited

private def nameToJsonLossless : Name → Json
  | .anonymous => Json.null
  | .str p s => Json.arr #[Json.str "s", nameToJsonLossless p, Json.str s]
  | .num p n => Json.arr #[Json.str "n", nameToJsonLossless p, toJson n]

private partial def nameFromJsonLossless? (j : Json) : Except String Name := do
  match j with
  | .null => return .anonymous
  | .arr a =>
    if a.size != 3 then throw "bad Name array"
    let tag ← a[0]!.getStr?
    let p ← nameFromJsonLossless? a[1]!
    if tag == "s" then
      return .str p (← a[2]!.getStr?)
    else if tag == "n" then
      return .num p (← a[2]!.getNat?)
    else
      throw "bad Name tag"
  | .str s => return s.toName
  | _ => throw "expected Name"

structure CachedTheoremDiag where
  relPosByte : Nat
  relEndByte : Option Nat
  severity   : MessageSeverity
  caption    : String
  isSorry    : Bool
  isLinter   : Bool
  msgKind    : Name
  text       : String

private def diagSeverityToStr : MessageSeverity → String
  | .error => "error"
  | .warning => "warning"
  | .information => "information"

private def diagSeverityFromStr? : String → Except String MessageSeverity
  | "warning" => .ok .warning
  | "information" => .ok .information
  | "error" => .error "cached theorem diag cannot have error severity"
  | s => .error s!"unknown diag severity {s}"

private def cachedDiagToJson (d : CachedTheoremDiag) : Json :=
  Json.mkObj [
    ("p", toJson d.relPosByte),
    ("e", match d.relEndByte with | some eb => toJson eb | none => Json.null),
    ("s", Json.str (diagSeverityToStr d.severity)),
    ("c", Json.str d.caption),
    ("sr", Json.bool d.isSorry),
    ("ln", Json.bool d.isLinter),
    ("k", nameToJsonLossless d.msgKind),
    ("m", Json.str d.text)
  ]

private def cachedDiagFromJson? (j : Json) : Except String CachedTheoremDiag := do
  let relPos ← (← j.getObjVal? "p").getNat?
  let relEnd ← match j.getObjVal? "e" with
    | .ok .null => pure none
    | .ok ej => some <$> ej.getNat?
    | .error _ => pure none
  let sev ← diagSeverityFromStr? (← (← j.getObjVal? "s").getStr?)
  let cap ← (← j.getObjVal? "c").getStr?
  let isSorry ← (← j.getObjVal? "sr").getBool?
  let isLinter ← (← j.getObjVal? "ln").getBool?
  let kind ← nameFromJsonLossless? (← j.getObjVal? "k")
  let txt ← (← j.getObjVal? "m").getStr?
  return {
    relPosByte := relPos
    relEndByte := relEnd
    severity := sev
    caption := cap
    isSorry := isSorry
    isLinter := isLinter
    msgKind := kind
    text := txt
  }

def resolveFieldCandidates (env : Environment) (field : Name) : Array Name :=
  dedupSortNames <| (ResolveName.resolveGlobalName env {} .anonymous [] field).toArray.filterMap fun (n, projs) =>
    if projs.isEmpty then some n else none

private def nameGroupsToJson (groups : Array (Name × Array Name)) : Json :=
  Json.arr <| groups.map fun (n, names) =>
    Json.arr #[nameToJsonLossless n, Json.arr (names.map nameToJsonLossless)]

private def nameGroupsFromJson? (j : Json) : Except String (Array (Name × Array Name)) := do
  (← j.getArr?).mapM fun item => do
    let pair ← item.getArr?
    if pair.size != 2 then throw "bad name group"
    return (← nameFromJsonLossless? pair[0]!, ← (← pair[1]!.getArr?).mapM nameFromJsonLossless?)

structure ProofCacheRecord where
  addedDecls   : Array AddedDeclSig
  depSigs      : Array (Name × String)
  fieldLookups : Array (Name × Array Name)
  declAxioms   : Array (Name × Array Name)
  sorryDecls   : Array Name
  diags        : Array CachedTheoremDiag

private def recordToJson (r : ProofCacheRecord) : Json :=
  Json.mkObj [
    ("added", Json.arr <| r.addedDecls.map fun d => Json.mkObj [
      ("n", nameToJsonLossless d.name),
      ("l", Json.arr <| d.levelParams.toArray.map nameToJsonLossless),
      ("t", Json.str d.typeHex)
    ]),
    ("deps", Json.arr <| r.depSigs.map fun (n, h) => Json.arr #[nameToJsonLossless n, Json.str h]),
    ("field_lookups", nameGroupsToJson r.fieldLookups),
    ("decl_axioms", nameGroupsToJson r.declAxioms),
    ("sorry_decls", Json.arr <| r.sorryDecls.map nameToJsonLossless),
    ("diags", Json.arr <| r.diags.map cachedDiagToJson)
  ]

private def recordFromJson? (j : Json) : Except String ProofCacheRecord := do
  let addedJson ← (← j.getObjVal? "added").getArr?
  let added ← addedJson.mapM fun dj => do
    let n ← nameFromJsonLossless? (← dj.getObjVal? "n")
    let lsArr ← (← dj.getObjVal? "l").getArr?
    let ls ← lsArr.toList.mapM nameFromJsonLossless?
    let t ← (← dj.getObjVal? "t").getStr?
    return { name := n, levelParams := ls, typeHex := t : AddedDeclSig }
  let depsJson ← (← j.getObjVal? "deps").getArr?
  let deps ← depsJson.mapM fun pj => do
    let pa ← pj.getArr?
    if pa.size != 2 then throw "bad dep pair"
    return (← nameFromJsonLossless? pa[0]!, ← pa[1]!.getStr?)
  let fieldLookups ← nameGroupsFromJson? (← j.getObjVal? "field_lookups")
  let declAxioms ← nameGroupsFromJson? (← j.getObjVal? "decl_axioms")
  let sorryJson ← (← j.getObjVal? "sorry_decls").getArr?
  let sorryDecls ← sorryJson.mapM nameFromJsonLossless?
  let diagsJson ← (← j.getObjVal? "diags").getArr?
  let diags ← diagsJson.mapM cachedDiagFromJson?
  return { addedDecls := added, depSigs := deps, fieldLookups, declAxioms, sorryDecls, diags }

structure ProofCache where
  fetchFn : Option (String → IO (Option String))
  mem     : Std.Mutex (Std.HashMap String (Array ProofCacheRecord))

def ProofCache.new (fetchFn : Option (String → IO (Option String)) := none) : IO ProofCache := do
  return { fetchFn, mem := (← Std.Mutex.new {}) }

private def parseProofPayload? (raw : String) : Option (Array ProofCacheRecord) := do
  let j ← (Json.parse raw).toOption
  let schema ← ((j.getObjVal? "schema") >>= (·.getStr?)).toOption
  if schema != "LFPCv6" then none
  let rArr ← ((j.getObjVal? "records") >>= (·.getArr?)).toOption
  (rArr.mapM recordFromJson?).toOption

def ProofCache.lookup (pc : ProofCache) (keyHex : String) : IO (Array ProofCacheRecord) := do
  if let some recs ← pc.mem.atomically (do return (← get)[keyHex]?) then
    return recs
  let some fetch := pc.fetchFn | return #[]
  try
    let raw? ← fetch keyHex
    let recs := match raw? with
      | some raw => (parseProofPayload? raw).getD #[]
      | none => #[]
    pc.mem.atomically do
      let m ← get
      if m.size > 16384 then set ({} : Std.HashMap String (Array ProofCacheRecord))
      modify (·.insert keyHex recs)
    return recs
  catch _ =>
    return #[]

def ProofCache.stageRecord (pc : ProofCache) (keyHex : String) (rec : ProofCacheRecord) : IO String := do
  let existing ← pc.lookup keyHex
  let names := rec.addedDecls.map (·.name)
  let filtered := existing.filter (fun r => r.addedDecls.map (·.name) != names)
  let updated := (#[rec] ++ filtered).extract 0 4
  pc.mem.atomically do
    let m ← get
    if m.size > 16384 then set ({} : Std.HashMap String (Array ProofCacheRecord))
    modify (·.insert keyHex updated)
  return (Json.mkObj [
    ("schema", Json.str "LFPCv6"),
    ("records", Json.arr (updated.map recordToJson))
  ]).compress

def computeProofCacheKeyHex
    (toolchainDigest externalEnvDigest localModAutoDigest trackedInputsDigest : String)
    (isModule : Bool) (modName : Name) (pkgName : String)
    (scopeFp fileAutoDigest identHash spanDigest : ByteArray) : String := Id.run do
  let mut b := HashBuf.putStr HashBuf.empty "LFPCv6_KEY1"
  b := HashBuf.putStr b toolchainDigest
  b := HashBuf.putStr b externalEnvDigest
  b := HashBuf.putStr b localModAutoDigest
  b := HashBuf.putStr b trackedInputsDigest
  b := HashBuf.putBool b isModule
  b := HashBuf.putName b modName
  b := HashBuf.putStr b pkgName
  b := HashBuf.putRaw32 b scopeFp
  b := HashBuf.putRaw32 b fileAutoDigest
  b := HashBuf.putRaw32 b identHash
  b := HashBuf.putRaw32 b spanDigest
  return sha256Hex b

-- Matches `_private.<mod>.0.<rest>` from the root downward so private names ending in `.0`
-- return `<mod>` rather than mis-parsing a trailing `.0` separator.
def privateDeclModule? (n : Name) : Option Name :=
  let rec toComponents : Name → List (Sum String Nat) → List (Sum String Nat)
    | .anonymous, acc => acc
    | .str p s, acc => toComponents p (.inl s :: acc)
    | .num p k, acc => toComponents p (.inr k :: acc)
  let rec takeMod (mod : Name) : List (Sum String Nat) → Option Name
    | .inr 0 :: _ => some mod
    | .inl s :: rest => takeMod (.str mod s) rest
    | .inr k :: rest => takeMod (.num mod k) rest
    | [] => none
  match toComponents n [] with
  | .inl "_private" :: rest => takeMod .anonymous rest
  | _ => none

def isForeignPrivateDecl (mainMod : Name) (declName : Name) : Bool :=
  match privateDeclModule? declName with
  | some m => m != mainMod
  | none => false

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
    pos
    endPos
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
    (recs : Array ProofCacheRecord) (cancelTk : RequestCancelState) :
    IO (Option (Command.State × ProofCacheRecord × Array Message)) := do
  let envPriv := preState.env.setExporting false
  let envPub := preState.env.setExporting true
  let preGen := preState.env.constGen
  for rec in recs do
    if rec.addedDecls.isEmpty then continue
    if rec.addedDecls.any (fun d => isForeignPrivateDecl mainMod d.name) then continue
    if rec.addedDecls.any (fun d => (envPriv.findAsync? d.name (skipRealize := true)).isSome) then continue
    if rec.fieldLookups.any (fun (n, names) => resolveFieldCandidates envPriv n != names) then continue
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

def buildTheoremCacheRecord?
    (ictx : Parser.InputContext)
    (anchorByte clampedEnd : Nat)
    (preEnv postEnv : Environment)
    (addedTop : Array AsyncConstantInfo)
    (addedFull : Array ConstantInfo)
    (sorryOwners : Array Name)
    (surfaceConsts : Array Name) (elabDeps : Except IO.Error ElabDeps)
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
  let .ok deps := elabDeps | return none
  let mut usedAll := surfaceConsts ++ deps.constants.toArray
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
  let fieldLookups := (dedupSortNames deps.fields.toArray).map fun n =>
    (n, resolveFieldCandidates prePriv n)
  for (_, cands) in fieldLookups do
    usedAll := usedAll ++ cands

  let mut depMap : NameMap String := {}
  for u in dedupSortNames usedAll do
    if newNames.contains u || u == ``sorryAx then continue
    match ← resolveTrackedConstOrParentSig prePriv prePub localModIdxs memoRef u with
    | .resolved dn dd _ => depMap := depMap.insert dn (bytesToHex dd)
    | .external => pure ()
    | .unresolved => return none

  let postPriv := postEnv.setExporting false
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
    depSigs := depArr
    fieldLookups
    declAxioms
    sorryDecls := sorryOwners
    diags := cachedDiags
  }

end LeanFastWorker
