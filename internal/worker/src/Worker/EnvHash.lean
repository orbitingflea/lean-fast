import Lean
import Worker.Crypto

namespace LeanFastWorker

open Lean

private partial def putLevel (buf : ByteArray) : Level → ByteArray
  | .zero => buf.push 0
  | .succ u => putLevel (buf.push 1) u
  | .max u v => putLevel (putLevel (buf.push 2) u) v
  | .imax u v => putLevel (putLevel (buf.push 3) u) v
  | .param n => HashBuf.putName (buf.push 4) n
  | .mvar id => HashBuf.putName (buf.push 5) id.name

private def binderInfoByte : BinderInfo → UInt8
  | .default => 0
  | .implicit => 1
  | .strictImplicit => 2
  | .instImplicit => 3

-- Builtin `Expr.hash` ignores binder names and BinderInfo (`{x : α} -> P` vs `(x : α) -> P`),
-- while naive recursion explodes on shared DAG subterms; `ExprStructMap` checks pointer/structural
-- equality including BinderInfo so every distinct DAG node hashes once with full binder fidelity.
private partial def exprStructDigestM (e : Expr) : StateM (ExprStructMap ByteArray) ByteArray := do
  let key : ExprStructEq := e
  if let some d := (← get)[key]? then
    return d
  let d ← match e with
    | .bvar idx =>
      pure <| sha256 (HashBuf.putNat (HashBuf.empty.push 0) idx)
    | .fvar id =>
      pure <| sha256 (HashBuf.putName (HashBuf.empty.push 1) id.name.eraseMacroScopes)
    | .mvar id =>
      pure <| sha256 (HashBuf.putName (HashBuf.empty.push 2) id.name.eraseMacroScopes)
    | .sort u =>
      pure <| sha256 (putLevel (HashBuf.empty.push 3) u)
    | .const declName us => do
      let mut b := HashBuf.putName (HashBuf.empty.push 4) declName
      b := HashBuf.putNat b us.length
      for u in us do
        b := putLevel b u
      pure <| sha256 b
    | .app fn arg => do
      let df ← exprStructDigestM fn
      let da ← exprStructDigestM arg
      pure <| sha256 (HashBuf.putRaw32 (HashBuf.putRaw32 (HashBuf.empty.push 5) df) da)
    | .lam bn bt body bi => do
      let dt ← exprStructDigestM bt
      let db ← exprStructDigestM body
      let mut b := HashBuf.empty.push 6 |>.push (binderInfoByte bi)
      b := HashBuf.putName b bn.eraseMacroScopes
      b := HashBuf.putRaw32 (HashBuf.putRaw32 b dt) db
      pure <| sha256 b
    | .forallE bn bt body bi => do
      let dt ← exprStructDigestM bt
      let db ← exprStructDigestM body
      let mut b := HashBuf.empty.push 7 |>.push (binderInfoByte bi)
      b := HashBuf.putName b bn.eraseMacroScopes
      b := HashBuf.putRaw32 (HashBuf.putRaw32 b dt) db
      pure <| sha256 b
    | .letE dn ty val body nonDep => do
      let dt ← exprStructDigestM ty
      let dv ← exprStructDigestM val
      let db ← exprStructDigestM body
      let mut b := HashBuf.putBool (HashBuf.empty.push 8) nonDep
      b := HashBuf.putName b dn.eraseMacroScopes
      b := HashBuf.putRaw32 (HashBuf.putRaw32 (HashBuf.putRaw32 b dt) dv) db
      pure <| sha256 b
    | .lit (.natVal n) =>
      pure <| sha256 (HashBuf.putNat (HashBuf.empty.push 9) n)
    | .lit (.strVal s) =>
      pure <| sha256 (HashBuf.putStr (HashBuf.empty.push 10) s)
    | .mdata md inner => do
      let di ← exprStructDigestM inner
      let entries := md.entries.toArray.qsort (fun a b => Name.lt a.1 b.1)
      let mut b := HashBuf.putNat (HashBuf.empty.push 11) entries.size
      for (k, v) in entries do
        b := HashBuf.putName b k
        b := HashBuf.putStr b (toString (repr v))
      b := HashBuf.putRaw32 b di
      pure <| sha256 b
    | .proj tyName idx s => do
      let ds ← exprStructDigestM s
      let mut b := HashBuf.putName (HashBuf.empty.push 12) tyName
      b := HashBuf.putNat b idx
      b := HashBuf.putRaw32 b ds
      pure <| sha256 b
  modify (·.insert key d)
  return d

def exprStructDigest (e : Expr) : ByteArray :=
  (exprStructDigestM e).run' {}

def exprStructHex (e : Expr) : String :=
  bytesToHex (exprStructDigest e)

def constKindByte : ConstantKind → UInt8
  | .defn => 0
  | .thm => 1
  | .axiom => 2
  | .opaque => 3
  | .quot => 4
  | .induct => 5
  | .ctor => 6
  | .recursor => 7

private def safetyByte : DefinitionSafety → UInt8
  | .unsafe => 0
  | .safe => 1
  | .partial => 2

private def quotKindByte : QuotKind → UInt8
  | .type => 0
  | .ctor => 1
  | .lift => 2
  | .ind => 3

private def putReducibilityHints (buf : ByteArray) : ReducibilityHints → ByteArray
  | .opaque => buf.push 0
  | .abbrev => buf.push 1
  | .regular h => HashBuf.putNat (buf.push 2) h.toNat

def constInfoExtraExprs : ConstantInfo → Array Expr
  | .defnInfo v => #[v.value]
  | .opaqueInfo v => #[v.value]
  | .thmInfo _ => #[]
  | .axiomInfo _ => #[]
  | .quotInfo _ => #[]
  | .inductInfo _ => #[]
  | .ctorInfo _ => #[]
  | .recInfo v => v.rules.toArray.map (·.rhs)

def isTrackedConst (envPriv : Environment) (localModIdxs : Std.HashSet ModuleIdx) (c : Name) : Bool :=
  match envPriv.getModuleIdxFor? c with
  | none => true
  | some idx => localModIdxs.contains idx

private def reducibilityStatusByte : Lean.ReducibilityStatus → UInt8
  | .reducible => 1
  | .semireducible => 2
  | .irreducible => 3
  | .implicitReducible => 4
  | .instanceReducible => 5

private def putConstModifierTags (buf : ByteArray) (envPriv envPub : Environment) (c : Name) : ByteArray :=
  let isPub := (envPub.findAsync? c (skipRealize := true)).isSome
  let hasDefEq := Lean.defeqAttr.hasTag envPriv c
  let hasBackwardDefEq := Lean.backwardDefeqAttr.hasTag envPriv c
  let isMeta := Lean.isMarkedMeta envPriv c
  let isNoncomp := Lean.isNoncomputable envPriv c (asyncMode := .local)
  let isProt := Lean.isProtected envPriv c
  let redB := reducibilityStatusByte (Lean.getReducibilityStatusCore envPriv c)
  let buf := HashBuf.putBool buf isPub
  let buf := HashBuf.putBool buf hasDefEq
  let buf := HashBuf.putBool buf hasBackwardDefEq
  let buf := HashBuf.putBool buf isMeta
  let buf := HashBuf.putBool buf isNoncomp
  let buf := HashBuf.putBool buf isProt
  buf.push redB

private def putNonThmConstantInfo (buf : ByteArray) : ConstantInfo → ByteArray
  | .defnInfo v =>
    let b := putReducibilityHints (buf.push 10) v.hints |>.push (safetyByte v.safety)
    HashBuf.putListName (HashBuf.putRaw32 b (exprStructDigest v.value)) v.all
  | .opaqueInfo v =>
    let b := HashBuf.putBool (buf.push 11) v.isUnsafe
    HashBuf.putListName (HashBuf.putRaw32 b (exprStructDigest v.value)) v.all
  | .axiomInfo v =>
    HashBuf.putBool (buf.push 12) v.isUnsafe
  | .quotInfo v =>
    buf.push 13 |>.push (quotKindByte v.kind)
  | .inductInfo v =>
    let b := HashBuf.putNat (buf.push 14) v.numParams
    let b := HashBuf.putNat b v.numIndices
    let b := HashBuf.putBool b v.isRec
    let b := HashBuf.putBool b v.isUnsafe
    let b := HashBuf.putBool b v.isReflexive
    let b := HashBuf.putBool b v.isNested
    HashBuf.putListName (HashBuf.putListName b v.all) v.ctors
  | .ctorInfo v =>
    let b := HashBuf.putName (buf.push 15) v.induct
    let b := HashBuf.putNat b v.cidx
    let b := HashBuf.putNat b v.numParams
    let b := HashBuf.putNat b v.numFields
    HashBuf.putBool b v.isUnsafe
  | .recInfo v => Id.run do
    let mut b := HashBuf.putListName (buf.push 16) v.all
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
    return b
  | .thmInfo _ =>
    buf.push 17

structure MerkleState where
  memo     : NameMap ByteArray := {}
  visiting : NameSet := {}

inductive TrackedSigResult where
  | external
  | resolved (name : Name) (digest : ByteArray) (hitCycle : Bool)
  | unresolved
  deriving Inhabited

mutual
private partial def computeMerkleConstSigCore
    (envPriv : Environment) (envPub : Environment)
    (localModIdxs : Std.HashSet ModuleIdx)
    (memoRef : IO.Ref MerkleState) (c : Name) : BaseIO (Option (ByteArray × Bool)) := do
  unless isTrackedConst envPriv localModIdxs c do
    return none
  let st ← memoRef.get
  if let some d := st.memo.find? c then
    return some (d, false)
  if st.visiting.contains c then
    return some (sha256 (HashBuf.putName (HashBuf.putStr HashBuf.empty "LFCYCLE") c), true)
  let some ainfo := envPriv.findAsync? c (skipRealize := true) | return none
  memoRef.modify fun s => { s with visiting := s.visiting.insert c }

  let sig := ainfo.toConstantVal
  let mut b := HashBuf.putStr HashBuf.empty "LFCONSTv3"
  b := b.push (constKindByte ainfo.kind)
  b := HashBuf.putName b c
  b := putConstModifierTags b envPriv envPub c
  b := HashBuf.putListName b sig.levelParams
  b := HashBuf.putRaw32 b (exprStructDigest sig.type)

  let mut usedArr : Array Name := sig.type.getUsedConstants
  if ainfo.kind != .thm then
    let cinfo := ainfo.toConstantInfo
    b := putNonThmConstantInfo b cinfo
    for ex in constInfoExtraExprs cinfo do
      usedArr := usedArr ++ ex.getUsedConstants

  let mut depPairs : Array (Name × ByteArray) := #[]
  let mut hitCycle := false
  for u in dedupSortNames usedArr do
    if u != c then
      match ← resolveTrackedConstOrParentSig envPriv envPub localModIdxs memoRef u with
      | .resolved dn dd cyc =>
        depPairs := depPairs.push (dn, dd)
        if cyc then hitCycle := true
      | .external | .unresolved => pure ()
  b := HashBuf.putNat b depPairs.size
  for (dn, dd) in depPairs do
    b := HashBuf.putName b dn
    b := HashBuf.putRaw32 b dd

  let digest := sha256 b
  memoRef.modify fun s =>
    { memo := if hitCycle then s.memo else s.memo.insert c digest
      visiting := s.visiting.erase c }
  return some (digest, hitCycle)

partial def resolveTrackedConstOrParentSig
    (envPriv envPub : Environment) (localModIdxs : Std.HashSet ModuleIdx)
    (memoRef : IO.Ref MerkleState) (u : Name) : BaseIO TrackedSigResult := do
  unless isTrackedConst envPriv localModIdxs u do
    return .external
  if let some (d, cyc) ← computeMerkleConstSigCore envPriv envPub localModIdxs memoRef u then
    return .resolved u d cyc
  let mut cur := u.getPrefix
  while !cur.isAnonymous do
    if !isTrackedConst envPriv localModIdxs cur then
      return .external
    if (envPriv.findAsync? cur (skipRealize := true)).isSome then
      if let some (d, cyc) ← computeMerkleConstSigCore envPriv envPub localModIdxs memoRef cur then
        return .resolved cur d cyc
      return .unresolved
    cur := cur.getPrefix
  return .unresolved
end

def computeMerkleConstSig
    (envPriv : Environment) (envPub : Environment)
    (localModIdxs : Std.HashSet ModuleIdx)
    (memoRef : IO.Ref MerkleState) (c : Name) : BaseIO (Option ByteArray) := do
  return (← computeMerkleConstSigCore envPriv envPub localModIdxs memoRef c).map Prod.fst

private def isTheoremSubDeclCore (thmSet : NameSet) : Name → Bool
  | .anonymous => false
  | .str p s =>
    (thmSet.contains p && (s.startsWith "_" || s.startsWith "match_")) || isTheoremSubDeclCore thmSet p
  | .num p _ => isTheoremSubDeclCore thmSet p

def isTheoremSubDecl (thmSet : NameSet) (n : Name) : Bool :=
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
private def collectAddedLocalDecls (env : Environment) (baseGen : Nat) : Array (Nat × AsyncConstantInfo) :=
  if env.constGen <= baseGen then
    #[]
  else
    let envPriv := env.setExporting false
    env.constAddedGens.foldl (init := #[]) fun acc n g =>
      if g > baseGen && !Lean.isReservedName envPriv n then
        match envPriv.findAsync? n (skipRealize := true) with
        | some a => if (envPriv.getModuleIdxFor? n).isNone then acc.push (g, a) else acc
        | none => acc
      else
        acc

def collectNewMainDecls (preEnv postEnv : Environment) : Array AsyncConstantInfo :=
  let sorted := (collectAddedLocalDecls postEnv preEnv.constGen).qsort fun a b =>
    if a.1 != b.1 then a.1 < b.1 else Name.lt a.2.name b.2.name
  filterPrincipalDecls (sorted.map (·.2))

def diffCheckedLocalConsts (preEnv postEnv : Environment) : Array ConstantInfo := Id.run do
  let preMap := preEnv.constants.map₂
  return postEnv.constants.map₂.foldl (init := #[]) fun acc n ci =>
    if preMap.contains n then acc else acc.push ci

def collectRawLocalAsyncDecls (finalEnv : Environment) (baseGen : Nat) : Array AsyncConstantInfo :=
  (collectAddedLocalDecls finalEnv baseGen).map (·.2) |>.qsort (fun a c => Name.lt a.name c.name)

structure AxiomCollectorState where
  memo     : NameMap (Array Name) := {}
  visiting : NameSet := {}

private partial def collectDeclAxiomsMemoCore
    (envPriv : Environment) (localAxiomOverlay : NameMap (Array Name))
    (stRef : IO.Ref AxiomCollectorState) (c : Name) : BaseIO (Array Name × NameSet) := do
  if let some ov := localAxiomOverlay.find? c then
    return (ov, {})
  let st ← stRef.get
  if let some cached := st.memo.find? c then
    return (cached, {})
  if st.visiting.contains c then
    return (#[], NameSet.empty.insert c)
  stRef.modify fun s => { s with visiting := s.visiting.insert c }
  let collectExprs (exprs : Array Expr) : BaseIO (Array Name × NameSet) := do
    let mut seen : NameSet := {}
    let mut acc : Array Name := #[]
    let mut openCycles : NameSet := {}
    for ex in exprs do
      for d in ex.getUsedConstants do
        if !seen.contains d then
          seen := seen.insert d
          let (sub, subOpen) ← collectDeclAxiomsMemoCore envPriv localAxiomOverlay stRef d
          for cyc in subOpen do
            openCycles := openCycles.insert cyc
          for ax in sub do
            acc := acc.push ax
    return (dedupSortNames acc, openCycles)
  let (res, openCycles) ←
    if (envPriv.getModuleIdxFor? c).isSome then
      pure (dedupSortNames (@Lean.collectAxioms (ReaderT Environment Id) _ ⟨read, fun _ => pure ()⟩ c envPriv), {})
    else
      match envPriv.checked.get.find? c with
      | some (.axiomInfo v) =>
        if c == `Lean.ofReduceBool || c == `Lean.ofReduceNat then
          pure (#[c], {})
        else
          let (rest, cyc) ← collectExprs #[v.type]
          pure (dedupSortNames (#[v.name] ++ rest), cyc)
      | some (.defnInfo v) => collectExprs #[v.type, v.value]
      | some (.thmInfo v) => collectExprs #[v.type, v.value]
      | some (.opaqueInfo v) => collectExprs #[v.type, v.value]
      | some (.inductInfo v) => collectExprs #[v.type]
      | some (.ctorInfo v) => collectExprs #[v.type]
      | some (.recInfo v) => collectExprs (#[v.type] ++ v.rules.toArray.map (·.rhs))
      | some (.quotInfo _) => pure (#[], {})
      | none =>
        match envPriv.findAsync? c (skipRealize := true) with
        | some a => collectExprs #[a.toConstantVal.type]
        | none => pure (#[], {})
  -- Once all back-edges resolve at or below `c`, `res` is the complete axiom set of `c`'s SCC
  -- and can be memoized so acyclic callers above a mutual cycle stay linear-time.
  let remaining := openCycles.erase c
  stRef.modify fun s =>
    { memo := if remaining.isEmpty then s.memo.insert c res else s.memo
      visiting := s.visiting.erase c }
  return (res, remaining)

def collectDeclAxiomsMemo
    (envPriv : Environment) (localAxiomOverlay : NameMap (Array Name))
    (stRef : IO.Ref AxiomCollectorState) (c : Name) : BaseIO (Array Name) := do
  return (← collectDeclAxiomsMemoCore envPriv localAxiomOverlay stRef c).1

private def computeExportHashCore
    (tag : String) (includePrivate : Bool)
    (finalEnv : Environment) (baseGen : Nat) (isModule isPrelude : Bool)
    (modName pkgName externalEnvDigest modAutoHash : String)
    (upstreamHashes : Array (String × String)) : BaseIO String := do
  let envPriv := finalEnv.setExporting false
  let envPub := finalEnv.setExporting true
  let localDecls := (filterPrincipalDecls (collectRawLocalAsyncDecls finalEnv baseGen)).qsort
    (fun a c => Name.lt a.name c.name)
  let sortedImps := finalEnv.header.imports.qsort fun a c =>
    if a.module != c.module then Name.lt a.module c.module
    else if a.importAll != c.importAll then !a.importAll && c.importAll
    else if a.isExported != c.isExported then !a.isExported && c.isExported
    else !a.isMeta && c.isMeta
  let includeAll := includePrivate || !isModule
  let exportImps := if includeAll then sortedImps else sortedImps.filter (·.isExported)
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
    let sig := ainfo.toConstantVal
    b := b.push (constKindByte ainfo.kind)
    b := HashBuf.putName b aName
    b := putConstModifierTags b envPriv envPub aName
    b := HashBuf.putListName b sig.levelParams
    b := HashBuf.putRaw32 b (exprStructDigest sig.type)
    if ainfo.kind != .thm then
      b := putNonThmConstantInfo b ainfo.toConstantInfo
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

end LeanFastWorker
