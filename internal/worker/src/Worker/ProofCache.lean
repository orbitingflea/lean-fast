import Lean
import Lean.Server.Completion.CompletionUtils
import Worker.Crypto
import Worker.Hashing

namespace LeanFastWorker

open Lean

structure AddedDeclSig where
  name        : Name
  levelParams : List Name
  typeHex     : String
  deriving BEq, Repr, Inhabited

instance : ToJson AddedDeclSig where
  toJson d := Json.mkObj [
    ("name", toJson d.name.toString),
    ("levels", toJson (d.levelParams.map (·.toString))),
    ("type_hash", toJson d.typeHex)
  ]

private def parseSimpleOrHierName (s : String) : Name :=
  s.toName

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
  | .str s => return parseSimpleOrHierName s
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

def cachedDiagToJson (d : CachedTheoremDiag) : Json :=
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

def cachedDiagFromJson? (j : Json) : Except String CachedTheoremDiag := do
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

structure ElabDeps where
  constants : NameSet := {}
  fields    : NameSet := {}

private def ElabDeps.addFields (deps : ElabDeps) (types : Array Name) (field : Name)
    (opens : List OpenDecl) : ElabDeps := Id.run do
  let mut fields := deps.fields
  for type in types do
    let name := privateToUserName type ++ field
    fields := fields.insert name
    for op in opens do
      match op with
      | .simple ns except =>
        unless except.contains name do fields := fields.insert (ns ++ name)
      | .explicit alias target =>
        if alias.isPrefixOf name then fields := fields.insert (name.replacePrefix alias target)
  return { constants := deps.constants ++ NameSet.ofArray types, fields }

open Lean.Elab Lean.Server.Completion in
def collectElabDeps (state : InfoState) : IO ElabDeps := do
  state.trees.foldlM (init := {}) fun deps tree => tree.foldInfoM (init := deps) fun ctx info d => do
    match info with
    | .ofTermInfo t =>
      if let some n := t.expr.getAppFn.constName? then
        return { d with constants := d.constants.insert n }
      return d
    | .ofFieldInfo f => return { d with constants := d.constants.insert f.projName }
    | .ofCompletionInfo (.dot t _) =>
      let types ← ctx.runMetaM t.lctx do
        let type ← Meta.whnfCore (← instantiateMVars (← Meta.inferType t.expr))
        Meta.forallTelescope type fun xs body => do
          let mut result := body
          for x in xs.reverse do
            if let some value := (← Meta.inferType x).getOptParamDefault? then
              result := result.replaceFVar x value
          getDotCompletionTypeNames (← Meta.whnfCore result)
      return d.addFields types t.stx.getId.eraseMacroScopes ctx.openDecls
    | .ofCompletionInfo (.dotId _ id lctx (some expected)) =>
      let types ← ctx.runMetaM lctx (getDotIdCompletionTypeNames expected)
      return d.addFields types id ctx.openDecls
    | _ => return d

def resolveFieldCandidates (env : Environment) (field : Name) : Array Name :=
  (ResolveName.resolveGlobalName env {} .anonymous [] field).toArray.filterMap fun (n, projs) =>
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
  addedDecls : Array AddedDeclSig
  depSigs    : Array (Name × String)
  fieldLookups : Array (Name × Array Name)
  declAxioms : Array (Name × Array Name)
  sorryDecls : Array Name
  diags      : Array CachedTheoremDiag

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
  return { addedDecls := added, depSigs := deps, fieldLookups, declAxioms, sorryDecls := sorryDecls, diags := diags }

structure ProofCache where
  fetchFn : Option (String → IO (Option String))
  mem     : Std.Mutex (Std.HashMap String (Array ProofCacheRecord))

def ProofCache.new (fetchFn : Option (String → IO (Option String)) := none) : IO ProofCache := do
  return { fetchFn, mem := (← Std.Mutex.new {}) }

private def parseProofPayload? (raw : String) : Option (Array ProofCacheRecord) := do
  let j ← (Json.parse raw).toOption
  let schema ← ((j.getObjVal? "schema") >>= (·.getStr?)).toOption
  if schema != "LFPCv5" then none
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
    ("schema", Json.str "LFPCv5"),
    ("records", Json.arr (updated.map recordToJson))
  ]).compress

def computeProofCacheKeyHex
    (toolchainDigest externalEnvDigest localModAutoDigest trackedInputsDigest : String)
    (isModule : Bool) (modName : Name) (pkgName : String)
    (scopeFp fileAutoDigest identHash spanDigest : ByteArray) : String := Id.run do
  let mut b := HashBuf.putStr HashBuf.empty "LFPCv5_KEY2"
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

private def privateDeclModule? : Name → Option Name
  | .num (.str _ "_private") 0 => some .anonymous
  | .num p 0 =>
    let rec stripPriv : Name → Option Name
      | .str .anonymous "_private" => some .anonymous
      | .str q s => (stripPriv q).map (fun m => .str m s)
      | .num q n => (stripPriv q).map (fun m => .num m n)
      | .anonymous => none
    stripPriv p
  | .str p _ => privateDeclModule? p
  | .num p _ => privateDeclModule? p
  | .anonymous => none

def isForeignPrivateDecl (mainMod : Name) (declName : Name) : Bool :=
  match privateDeclModule? declName with
  | some m => m != mainMod
  | none => false


end LeanFastWorker
