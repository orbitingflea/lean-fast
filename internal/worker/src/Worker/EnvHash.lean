import Lean
import Worker.Crypto
import Worker.Compat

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
    | .lit l =>
      pure <| literalStructDigest l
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
    let b := putInductiveFlags b v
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
  memo : NameMap ByteArray := {}

inductive TrackedSigResult where
  | external
  | resolved (name : Name) (digest : ByteArray) (hitCycle : Bool)
  | unresolved
  deriving Inhabited

private structure MerkleTarjanState where
  nextIdx  : Nat := 0
  index    : NameMap Nat := {}
  onStack  : NameSet := {}
  stack    : Array Name := #[]
  localHdr : NameMap ByteArray := {}
  depNodes : NameMap (Array Name) := {}

private def resolveTrackedNode?
    (envPriv : Environment) (localModIdxs : Std.HashSet ModuleIdx) (u : Name) : Option Name := Id.run do
  unless isTrackedConst envPriv localModIdxs u do
    return none
  if (envPriv.findAsync? u (skipRealize := true)).isSome then
    return some u
  let mut cur := u.getPrefix
  while !cur.isAnonymous do
    if !isTrackedConst envPriv localModIdxs cur then
      return none
    if (envPriv.findAsync? cur (skipRealize := true)).isSome then
      return some cur
    cur := cur.getPrefix
  return none

private def merkleLocalInfo
    (envPriv envPub : Environment) (localModIdxs : Std.HashSet ModuleIdx)
    (c : Name) (ainfo : AsyncConstantInfo) : ByteArray × Array Name := Id.run do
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
  let mut resolvedDeps : Array Name := #[]
  for u in dedupSortNames usedArr do
    if let some dn := resolveTrackedNode? envPriv localModIdxs u then
      if dn != c then
        resolvedDeps := resolvedDeps.push dn
  return (b, dedupSortNames resolvedDeps)

private partial def computeMerkleTarjan
    (envPriv envPub : Environment)
    (localModIdxs : Std.HashSet ModuleIdx)
    (memoRef : IO.Ref MerkleState)
    (tRef : IO.Ref MerkleTarjanState)
    (c : Name) : BaseIO (Option Nat) := do
  if (← memoRef.get).memo.contains c then
    return none
  let some ainfo := envPriv.findAsync? c (skipRealize := true) | return none
  let enter ← tRef.modifyGet fun ts =>
    if ts.onStack.contains c then
      (Sum.inl (ts.index.find? c), ts)
    else
      let idx := ts.nextIdx
      (Sum.inr idx, {
        ts with
        nextIdx := idx + 1
        index := ts.index.insert c idx
        onStack := ts.onStack.insert c
        stack := ts.stack.push c
      })
  let idx ← match enter with
    | .inl backIdx? => return backIdx?
    | .inr idx => pure idx
  let (hdrBuf, deps) := merkleLocalInfo envPriv envPub localModIdxs c ainfo
  tRef.modify fun ts => {
    ts with
    localHdr := ts.localHdr.insert c hdrBuf
    depNodes := ts.depNodes.insert c deps
  }
  let mut low := idx
  for dn in deps do
    if let some subLow ← computeMerkleTarjan envPriv envPub localModIdxs memoRef tRef dn then
      low := min low subLow
  if low == idx then
    let popped ← tRef.modifyGet fun ts => Id.run do
      let mut stk := ts.stack
      let mut onS := ts.onStack
      let mut out : Array Name := #[]
      while !stk.isEmpty do
        let u := stk.back!
        stk := stk.pop
        onS := onS.erase u
        out := out.push u
        if u == c then
          break
      return (out, { ts with onStack := onS, stack := stk })
    let st ← memoRef.get
    if popped.size == 1 then
      let mut b := HashBuf.putNat hdrBuf deps.size
      for dn in deps do
        if let some dd := st.memo.find? dn then
          b := HashBuf.putName b dn
          b := HashBuf.putRaw32 b dd
      let digest := sha256 b
      memoRef.modify fun s => { memo := s.memo.insert c digest }
    else
      let ts ← tRef.get
      let scc := popped.qsort Name.lt
      let sccSet := NameSet.ofArray scc
      let mut sb := HashBuf.putStr HashBuf.empty "LFMERKLESCCv1"
      sb := HashBuf.putNat sb scc.size
      for u in scc do
        let uHdr := (ts.localHdr.find? u).getD HashBuf.empty
        let uDeps := (ts.depNodes.find? u).getD #[]
        sb := HashBuf.putName sb u
        sb := HashBuf.putBytes sb uHdr
        sb := HashBuf.putNat sb uDeps.size
        for dn in uDeps do
          sb := HashBuf.putName sb dn
          if sccSet.contains dn then
            sb := sb.push 1
          else if let some dd := st.memo.find? dn then
            sb := HashBuf.putRaw32 (sb.push 0) dd
          else
            sb := sb.push 2
      let sccDigest := sha256 sb
      memoRef.modify fun s =>
        let m := scc.foldl (init := s.memo) fun acc u =>
          let nodeDigest := sha256 (HashBuf.putRaw32 (HashBuf.putName (HashBuf.putStr HashBuf.empty "LFMERKLESCCNODEv1") u) sccDigest)
          acc.insert u nodeDigest
        { memo := m }
    return none
  return some low

def computeMerkleConstSig
    (envPriv : Environment) (envPub : Environment)
    (localModIdxs : Std.HashSet ModuleIdx)
    (memoRef : IO.Ref MerkleState) (c : Name) : BaseIO (Option ByteArray) := do
  unless isTrackedConst envPriv localModIdxs c do
    return none
  if let some d := (← memoRef.get).memo.find? c then
    return some d
  if (envPriv.findAsync? c (skipRealize := true)).isNone then
    return none
  let tRef ← IO.mkRef ({} : MerkleTarjanState)
  let _ ← computeMerkleTarjan envPriv envPub localModIdxs memoRef tRef c
  return (← memoRef.get).memo.find? c

def resolveTrackedConstOrParentSig
    (envPriv envPub : Environment) (localModIdxs : Std.HashSet ModuleIdx)
    (memoRef : IO.Ref MerkleState) (u : Name) : BaseIO TrackedSigResult := do
  unless isTrackedConst envPriv localModIdxs u do
    return .external
  if (envPriv.findAsync? u (skipRealize := true)).isSome then
    if let some d ← computeMerkleConstSig envPriv envPub localModIdxs memoRef u then
      return .resolved u d false
    return .unresolved
  let mut cur := u.getPrefix
  while !cur.isAnonymous do
    if !isTrackedConst envPriv localModIdxs cur then
      return .external
    if (envPriv.findAsync? cur (skipRealize := true)).isSome then
      if let some d ← computeMerkleConstSig envPriv envPub localModIdxs memoRef cur then
        return .resolved cur d false
      return .unresolved
    cur := cur.getPrefix
  return .unresolved

def foldTrackedConstSigs
    (buf : ByteArray) (envPriv envPub : Environment)
    (localModIdxs : Std.HashSet ModuleIdx) (memoRef : IO.Ref MerkleState)
    (names : Array Name) : BaseIO ByteArray := do
  let mut resolved : NameMap ByteArray := {}
  for n in dedupSortNames names do
    match ← resolveTrackedConstOrParentSig envPriv envPub localModIdxs memoRef n with
    | .resolved dn dd _ => resolved := resolved.insert dn dd
    | .external | .unresolved => pure ()
  let mut pairs : Array (Name × ByteArray) := Array.mkEmpty resolved.size
  for (dn, dd) in resolved do
    pairs := pairs.push (dn, dd)
  pairs := pairs.qsort (fun a c => Name.lt a.1 c.1)
  let mut b := HashBuf.putNat buf pairs.size
  for (dn, dd) in pairs do
    b := HashBuf.putName b dn
    b := HashBuf.putRaw32 b dd
  return b

private unsafe def ptrEqUnsafe {α : Type u} (a b : α) : Bool :=
  ptrAddrUnsafe a == ptrAddrUnsafe b

private partial def collectPHashNode {α : Type} {β : Type} [BEq α] [Hashable α]
    (pred : α → β → Bool) (node : PersistentHashMap.Node α β) (acc : Array (α × β)) : Array (α × β) :=
  match node with
  | .collision ks vs h => Id.run do
    let mut out := acc
    for i in *...ks.size do
      if hi : i < ks.size then
        let k := ks[i]
        let v := vs[i]'(h ▸ hi)
        if pred k v then
          out := out.push (k, v)
    return out
  | .entries arr => Id.run do
    let mut out := acc
    for e in arr do
      match e with
      | .null => pure ()
      | .entry k v =>
        if pred k v then
          out := out.push (k, v)
      | .ref child =>
        out := collectPHashNode pred child out
    return out

private unsafe def diffPHashNodeUnsafe {α : Type} {β : Type} [BEq α] [Hashable α]
    (pred : α → β → Bool)
    (preNode postNode : PersistentHashMap.Node α β)
    (acc : Array (α × β)) : Array (α × β) :=
  if ptrEqUnsafe preNode postNode then
    acc
  else
    match preNode, postNode with
    | .entries preArr, .entries postArr => Id.run do
      if hsz : preArr.size = postArr.size then
        let mut out := acc
        for i in *...postArr.size do
          if hi : i < postArr.size then
            match preArr[i]'(hsz ▸ hi), postArr[i] with
            | _, .null => pure ()
            | .ref p1, .ref p2 =>
              out := diffPHashNodeUnsafe pred p1 p2 out
            | _, .entry k2 v2 =>
              if pred k2 v2 then
                out := out.push (k2, v2)
            | _, .ref child =>
              out := collectPHashNode pred child out
        return out
      else
        return collectPHashNode pred postNode acc
    | _, _ =>
      collectPHashNode pred postNode acc

private unsafe def phashMapDiffChangedUnsafe {α : Type} {β : Type} [BEq α] [Hashable α]
    (pre post : PHashMap α β) (sameVal : β → β → Bool) (pred : α → β → Bool) : Array (α × β) :=
  let keep (k : α) (v : β) : Bool :=
    if !pred k v then
      false
    else
      match pre.find? k with
      | some v0 => !sameVal v0 v
      | none => true
  diffPHashNodeUnsafe keep pre.root post.root #[]

@[implemented_by phashMapDiffChangedUnsafe]
private def phashMapDiffChanged {α : Type} {β : Type} [BEq α] [Hashable α]
    (pre post : PHashMap α β) (sameVal : β → β → Bool) (pred : α → β → Bool) : Array (α × β) :=
  post.foldl (init := #[]) fun acc k v =>
    if !pred k v then
      acc
    else
      match pre.find? k with
      | some v0 => if sameVal v0 v then acc else acc.push (k, v)
      | none => acc.push (k, v)

def diffAddedConstGens (preEnv postEnv : Environment) : Array (Name × Nat) :=
  if postEnv.constGen <= preEnv.constGen then
    #[]
  else
    let baseGen := preEnv.constGen
    phashMapDiffChanged preEnv.constAddedGens postEnv.constAddedGens (· == ·) fun _ g => g > baseGen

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

private def isExplicitDeclName (explicitNames : NameSet) (n : Name) : Bool :=
  explicitNames.contains n ||
    match Lean.privateToUserName? n with
    | some un => explicitNames.contains un
    | none => false

def filterPrincipalDecls
    (decls : Array AsyncConstantInfo) (explicitNames : NameSet := {}) : Array AsyncConstantInfo := Id.run do
  let mut thms : NameSet := {}
  for d in decls do
    if d.kind == .thm then
      thms := thms.insert d.name
  return decls.filter (fun d => isExplicitDeclName explicitNames d.name || !isTheoremSubDecl thms d.name)

private def collectAddedLocalDeclsSince (env : Environment) (baseGen : Nat) : Array (Nat × AsyncConstantInfo) :=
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

private def collectAddedLocalDeclsDiff (preEnv postEnv : Environment) : Array (Nat × AsyncConstantInfo) := Id.run do
  let fresh := diffAddedConstGens preEnv postEnv
  if fresh.isEmpty then
    return #[]
  let envPriv := postEnv.setExporting false
  let mut acc : Array (Nat × AsyncConstantInfo) := Array.mkEmpty fresh.size
  for (n, g) in fresh do
    if !Lean.isReservedName envPriv n then
      if let some a := envPriv.findAsync? n (skipRealize := true) then
        if (envPriv.getModuleIdxFor? n).isNone then
          acc := acc.push (g, a)
  return acc

def collectAllAddedLocalDecls (preEnv postEnv : Environment) : Array AsyncConstantInfo :=
  let sorted := (collectAddedLocalDeclsDiff preEnv postEnv).qsort fun a b =>
    if a.1 != b.1 then a.1 < b.1 else Name.lt a.2.name b.2.name
  sorted.map (·.2)

def collectNewMainDecls
    (preEnv postEnv : Environment) (explicitNames : NameSet := {}) : Array AsyncConstantInfo :=
  filterPrincipalDecls (collectAllAddedLocalDecls preEnv postEnv) explicitNames

def diffCheckedLocalConsts (preEnv postEnv : Environment) : Array ConstantInfo :=
  (phashMapDiffChanged preEnv.constants.map₂ postEnv.constants.map₂ (fun _ _ => true) (fun _ _ => true)).map Prod.snd

def collectRawLocalAsyncDecls (finalEnv : Environment) (baseGen : Nat) : Array AsyncConstantInfo := Id.run do
  let envPriv := finalEnv.setExporting false
  let mut byName : NameMap AsyncConstantInfo := {}
  for (_, a) in collectAddedLocalDeclsSince finalEnv baseGen do
    byName := byName.insert a.name a
  for (n, _) in envPriv.constants.map₂ do
    if !byName.contains n && !Lean.isReservedName envPriv n && (envPriv.getModuleIdxFor? n).isNone then
      if let some a := envPriv.findAsync? n (skipRealize := true) then
        byName := byName.insert n a
  let mut out : Array AsyncConstantInfo := Array.mkEmpty byName.size
  for (_, a) in byName do
    out := out.push a
  return out.qsort (fun a c => Name.lt a.name c.name)

structure AxiomCollectorState where
  memo       : NameMap (Array Name) := {}
  localSorry : NameMap Bool := {}

private structure AxiomTarjanState where
  nextIdx : Nat := 0
  index   : NameMap Nat := {}
  onStack : NameSet := {}
  stack   : Array Name := #[]

private def declAxiomStep (envPriv : Environment) (c : Name) : Array Name × Array Expr :=
  match envPriv.checked.get.find? c with
  | some (.axiomInfo v) =>
    if c == `Lean.ofReduceBool || c == `Lean.ofReduceNat then (#[c], #[])
    else (#[v.name], #[v.type])
  | some (.defnInfo v) => (#[], #[v.type, v.value])
  | some (.thmInfo v) => (#[], #[v.type, v.value])
  | some (.opaqueInfo v) => (#[], #[v.type, v.value])
  | some (.inductInfo v) => (#[], #[v.type])
  | some (.ctorInfo v) => (#[], #[v.type])
  | some (.recInfo v) => (#[], #[v.type] ++ v.rules.toArray.map (·.rhs))
  | some (.quotInfo _) => (#[], #[])
  | none =>
    match envPriv.findAsync? c (skipRealize := true) with
    | some a => (#[], #[a.toConstantVal.type])
    | none => (#[], #[])

private partial def collectDeclAxiomsTarjan
    (envPriv : Environment) (localAxiomOverlay : NameMap (Array Name))
    (stRef : IO.Ref AxiomCollectorState) (tRef : IO.Ref AxiomTarjanState)
    (c : Name) : BaseIO (Option Nat × NameSet × Bool) := do
  if let some ov := localAxiomOverlay.find? c then
    return (none, NameSet.ofArray ov, false)
  let st ← stRef.get
  if let some cached := st.memo.find? c then
    return (none, NameSet.ofArray cached, (st.localSorry.find? c).getD false)
  if (envPriv.getModuleIdxFor? c).isSome then
    let axs := dedupSortNames (collectImportedAxioms envPriv c)
    let isDirectSorry := c == ``sorryAx
    stRef.modify fun s => {
      memo := s.memo.insert c axs
      localSorry := s.localSorry.insert c isDirectSorry
    }
    return (none, NameSet.ofArray axs, isDirectSorry)
  let enter ← tRef.modifyGet fun ts =>
    if ts.onStack.contains c then
      (Sum.inl (ts.index.find? c), ts)
    else
      let idx := ts.nextIdx
      (Sum.inr idx, {
        nextIdx := idx + 1
        index := ts.index.insert c idx
        onStack := ts.onStack.insert c
        stack := ts.stack.push c
      })
  let idx ← match enter with
    | .inl backIdx? => return (backIdx?, {}, false)
    | .inr idx => pure idx
  let (direct, exprs) := declAxiomStep envPriv c
  let mut acc : NameSet := NameSet.ofArray direct
  let mut hasLocalSorry := c == ``sorryAx
  let mut low := idx
  let mut seen : NameSet := {}
  for ex in exprs do
    for d in ex.getUsedConstants do
      if !seen.contains d then
        seen := seen.insert d
        let (subLow?, subAxs, subLocalSorry) ← collectDeclAxiomsTarjan envPriv localAxiomOverlay stRef tRef d
        if let some subLow := subLow? then
          low := min low subLow
        acc := acc ++ subAxs
        if subLocalSorry then
          hasLocalSorry := true
  if low == idx then
    let finalArr := dedupSortNames acc.toArray
    let popped ← tRef.modifyGet fun ts => Id.run do
      let mut stk := ts.stack
      let mut onS := ts.onStack
      let mut popped : Array Name := #[]
      while !stk.isEmpty do
        let u := stk.back!
        stk := stk.pop
        onS := onS.erase u
        popped := popped.push u
        if u == c then
          break
      return (popped, { ts with onStack := onS, stack := stk })
    stRef.modify fun s => {
      memo := popped.foldl (fun m u => m.insert u finalArr) s.memo
      localSorry := popped.foldl (fun m u => m.insert u hasLocalSorry) s.localSorry
    }
    return (none, acc, hasLocalSorry)
  return (some low, acc, hasLocalSorry)

def collectDeclAxiomsAndLocalSorryMemo
    (envPriv : Environment) (localAxiomOverlay : NameMap (Array Name))
    (stRef : IO.Ref AxiomCollectorState) (c : Name) : BaseIO (Array Name × Bool) := do
  if let some ov := localAxiomOverlay.find? c then
    return (ov, false)
  let st ← stRef.get
  if let some cached := st.memo.find? c then
    return (cached, (st.localSorry.find? c).getD false)
  let tRef ← IO.mkRef ({} : AxiomTarjanState)
  let (_, acc, hasLocalSorry) ← collectDeclAxiomsTarjan envPriv localAxiomOverlay stRef tRef c
  let st' ← stRef.get
  match st'.memo.find? c with
  | some cached => return (cached, (st'.localSorry.find? c).getD hasLocalSorry)
  | none => return (dedupSortNames acc.toArray, hasLocalSorry)

def collectDeclAxiomsMemo
    (envPriv : Environment) (localAxiomOverlay : NameMap (Array Name))
    (stRef : IO.Ref AxiomCollectorState) (c : Name) : BaseIO (Array Name) := do
  return (← collectDeclAxiomsAndLocalSorryMemo envPriv localAxiomOverlay stRef c).1

private def computeExportHashCore
    (tag : String) (includePrivate : Bool)
    (finalEnv : Environment) (baseGen : Nat) (isModule isPrelude : Bool)
    (modName pkgName externalEnvDigest modAutoHash : String)
    (upstreamHashes : Array (String × String)) : BaseIO String := do
  let envPriv := finalEnv.setExporting false
  let envPub := finalEnv.setExporting true
  let localDecls := collectRawLocalAsyncDecls finalEnv baseGen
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
