import Lean
import Worker.Crypto

namespace LeanFastWorker

open Lean Elab Command Parser Language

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

private def isDocSyntaxKind (k : Name) : Bool :=
  k == ``Parser.Command.docComment ||
  k == ``Parser.Command.plainDocComment ||
  k == ``Parser.Command.moduleDoc

-- Strips `SourceInfo` offsets/whitespace/comments and drops docstring nodes before encoding child
-- counts so adding, removing, or editing docstrings keeps `optional docComment` nodes identical.
partial def putSyntaxDocless (buf : ByteArray) : Syntax → ByteArray
  | .missing => buf.push 0
  | .node _info kind args => Id.run do
    if isDocSyntaxKind kind then
      return buf
    let kept := args.filter (fun a => !isDocSyntaxKind a.getKind)
    let mut b := HashBuf.putName (buf.push 2) kind
    b := HashBuf.putNat b kept.size
    for a in kept do
      b := putSyntaxDocless b a
    return b
  | .atom _info val =>
    HashBuf.putStr (buf.push 3) val
  | .ident _info _rawVal val preresolved => Id.run do
    let mut b := HashBuf.putName (buf.push 4) val.eraseMacroScopes
    b := HashBuf.putNat b preresolved.length
    for pr in preresolved do
      match pr with
      | .namespace ns =>
        b := HashBuf.putName (b.push 1) ns
      | .decl n fields =>
        b := HashBuf.putName (b.push 2) n
        b := HashBuf.putNat b fields.length
        for f in fields do
          b := HashBuf.putStr b f
    return b

def syntaxDoclessDigest (stx : Syntax) : ByteArray :=
  sha256 (putSyntaxDocless HashBuf.empty stx)

private def putDataValue (buf : ByteArray) : DataValue → ByteArray
  | .ofString s => HashBuf.putStr (buf.push 0) s
  | .ofBool v => HashBuf.putBool (buf.push 1) v
  | .ofName n => HashBuf.putName (buf.push 2) n
  | .ofNat n => HashBuf.putNat (buf.push 3) n
  | .ofInt i => HashBuf.putStr (buf.push 4) (toString i)
  | .ofSyntax s => HashBuf.putRaw32 (buf.push 5) (syntaxDoclessDigest s)

-- Only async/compilation/stub mechanics stay outside the scope hash; every linter, `warn.*`,
-- `warningAsError`, `pp.*`, and `trace.*` option affects emitted diagnostics and must participate.
private def isIgnoredScopeOpt (n : Name) : Bool :=
  n == `Elab.async ||
  n == `debug.proofAsSorry ||
  n == `compiler.postponeCompile

def computeScopeOptsDigest (opts : Options) : ByteArray := Id.run do
  let mut optPairs : Array (Name × DataValue) := #[]
  for (k, v) in opts do
    unless isIgnoredScopeOpt k do
      optPairs := optPairs.push (k, v)
  optPairs := optPairs.qsort (fun a c => Name.lt a.1 c.1)
  let mut b := HashBuf.putNat (HashBuf.putStr HashBuf.empty "LFOPTSv2") optPairs.size
  for (k, v) in optPairs do
    b := HashBuf.putName b k
    b := putDataValue b v
  return sha256 b

-- Anchors at column 0 of the command's opening line so leading spaces and line column widths are
-- hashed, while stopping at byte 0 of `nextCmd`'s line when `nextCmd` sits on a later line so
-- editing or indenting the next command does not invalidate this theorem's span.
def computeClampedSpanBounds
    (fmap : FileMap) (srcSize : Nat)
    (beginPos nextPos : String.Pos.Raw) (cmdStx : Syntax) : Nat × Nat := Id.run do
  let headPos := cmdStx.getPos?.getD beginPos
  let headLine := (fmap.toPosition headPos).line
  let anchorPos := if headLine >= 1 then fmap.lineStart headLine else ⟨0⟩
  let anchorByte := Nat.min anchorPos.byteIdx srcSize
  let tailPos := cmdStx.getTailPos?.getD nextPos
  let tailLine := (fmap.toPosition tailPos).line
  let nextLine := (fmap.toPosition nextPos).line
  let rawEnd :=
    if nextLine > tailLine then
      (fmap.lineStart nextLine).byteIdx
    else
      Nat.max tailPos.byteIdx nextPos.byteIdx
  let clampedEnd := Nat.min (Nat.max rawEnd anchorByte) srcSize
  return (anchorByte, clampedEnd)

def computeCommandSpanDigest
    (srcBytes : ByteArray) (anchorByte clampedEnd : Nat) (doclessDigest : ByteArray) : ByteArray := Id.run do
  let spanSlice := srcBytes.extract anchorByte clampedEnd
  let mut b := HashBuf.putStr HashBuf.empty "LFSTXv3"
  b := HashBuf.putBytes b spanSlice
  b := HashBuf.putRaw32 b doclessDigest
  return sha256 b

def computeScopeFingerprint
    (env : Environment) (pkgName : String) (sc : Scope) (optsDigest : ByteArray) : ByteArray := Id.run do
  let mut b := HashBuf.putStr HashBuf.empty "LFSCOPEv2"
  b := HashBuf.putBool b env.header.isModule
  b := HashBuf.putBool b env.isExporting
  b := HashBuf.putName b env.header.mainModule
  b := HashBuf.putStr b pkgName
  b := HashBuf.putStr b sc.header
  b := HashBuf.putName b sc.currNamespace
  b := HashBuf.putNat b sc.openDecls.length
  for od in sc.openDecls do
    match od with
    | .simple ns exs =>
      b := HashBuf.putName (b.push 0) ns
      b := HashBuf.putListName b exs
    | .explicit id decl =>
      b := HashBuf.putName (b.push 1) id
      b := HashBuf.putName b decl
  b := HashBuf.putListName b sc.levelNames
  b := HashBuf.putNat b sc.varDecls.size
  for vd in sc.varDecls do
    b := HashBuf.putRaw32 b (syntaxDoclessDigest vd.raw)
  -- `varUIds` attach macro scopes whose counters vary with earlier edits; mapping to positional
  -- indices + erased user names makes `include`/`omit` fingerprints stable across line/decl edits.
  b := HashBuf.putNat b sc.varUIds.size
  for uid in sc.varUIds do
    b := HashBuf.putName b uid.eraseMacroScopes
  let putVarRef (acc : ByteArray) (v : Name) : ByteArray :=
    let idx := sc.varUIds.findIdx? (· == v) |>.getD sc.varUIds.size
    HashBuf.putNat (HashBuf.putName acc v.eraseMacroScopes) idx
  b := HashBuf.putNat b sc.includedVars.length
  for v in sc.includedVars do
    b := putVarRef b v
  b := HashBuf.putNat b sc.omittedVars.length
  for v in sc.omittedVars do
    b := putVarRef b v
  b := HashBuf.putBool b sc.isNoncomputable
  b := HashBuf.putBool b sc.isPublic
  b := HashBuf.putBool b sc.isMeta
  b := HashBuf.putNat b sc.attrs.length
  for a in sc.attrs do
    b := HashBuf.putRaw32 b (syntaxDoclessDigest a.raw)
  b := HashBuf.putRaw32 b optsDigest
  return sha256 b

private partial def collectSurfaceIdentsAndOpens (stx : Syntax)
    (ids : Array Name) (extraOpens : Array Name) : Array Name × Array Name := Id.run do
  match stx with
  | .missing => (ids, extraOpens)
  | .atom _ _ => (ids, extraOpens)
  | .ident _ _ val _ =>
    let clean := val.eraseMacroScopes
    if clean.isAnonymous then (ids, extraOpens) else (ids.push clean, extraOpens)
  | .node _ kind args =>
    if kind == ``Parser.Command.docComment ||
       kind == ``Parser.Command.plainDocComment ||
       kind == ``Parser.Command.moduleDoc then
      (ids, extraOpens)
    else
      let mut ids := ids
      let mut extraOpens := extraOpens
      if kind == ``Parser.Command.openSimple || kind == ``Parser.Command.openScoped then
        for a in args.flatMap (fun x => if x.getKind == nullKind then x.getArgs else #[x]) do
          if let .ident _ _ v _ := a then
            extraOpens := extraOpens.push v.eraseMacroScopes
      else if kind == ``Parser.Command.openOnly ||
              kind == ``Parser.Command.openHiding ||
              kind == ``Parser.Command.openRenaming then
        if let some a0 := args[0]? then
          if let Syntax.ident _ _ v _ := a0 then
            extraOpens := extraOpens.push v.eraseMacroScopes
      for a in args do
        let (i', o') := collectSurfaceIdentsAndOpens a ids extraOpens
        ids := i'
        extraOpens := o'
      (ids, extraOpens)

private def nameHasNum : Name → Bool
  | .anonymous => false
  | .str p _ => nameHasNum p
  | .num _ _ => true

private def resolveNsSafe (env : Environment) (currNs : Name) (openDecls : List OpenDecl) (id : Name) : List Name :=
  if nameHasNum currNs then
    ResolveName.resolveNamespaceUsingOpenDecls env id openDecls
  else
    ResolveName.resolveNamespace env currNs openDecls id

private def collectNamespaceAncestors (ns : Name) : Array Name := Id.run do
  let mut out : Array Name := #[]
  let mut cur := ns
  while !cur.isAnonymous do
    out := out.push cur
    cur := cur.getPrefix
  out := out.push .anonymous
  return out

private partial def collectDeclIdNsScopes (currNs : Name) (stx : Syntax) (acc : Array Name) : Array Name := Id.run do
  match stx with
  | .node _ kind args =>
    let mut out := acc
    if kind == ``Parser.Command.declId && args.size >= 1 then
      let pfx := args[0]!.getId.eraseMacroScopes.getPrefix
      if !pfx.isAnonymous then
        let eff :=
          if pfx.getRoot == rootNamespace then pfx.replacePrefix rootNamespace .anonymous
          else currNs ++ pfx
        if !out.contains eff then
          out := out.push eff
    for a in args do
      out := collectDeclIdNsScopes currNs a out
    out
  | _ => acc

def computeIdentResolutionHash (env : Environment) (sc : Scope) (cmdStx : Syntax) : ByteArray := Id.run do
  let (rawIds, extraNs) := collectSurfaceIdentsAndOpens cmdStx #[] #[]
  let sortedIds := rawIds.qsort Name.lt
  let mut dedupIds : Array Name := #[]
  for id in sortedIds do
    if dedupIds.back? != some id then
      dedupIds := dedupIds.push id
  let envLookup := env.setExporting false
  let mut nsAncestors : Array Name := #[]
  if !extraNs.isEmpty then
    let scopes := collectDeclIdNsScopes sc.currNamespace cmdStx #[sc.currNamespace]
    let mut seenAnc : NameSet := {}
    for effNs in scopes do
      for a in collectNamespaceAncestors effNs do
        if !seenAnc.contains a then
          seenAnc := seenAnc.insert a
          nsAncestors := nsAncestors.push a
  let mut openDecls := sc.openDecls
  let mut b := HashBuf.putStr HashBuf.empty "LFIDENTv2"
  -- `linter.ambiguousOpen` probes `env.isNamespace (pfx ++ id)` across every scope prefix `pfx`
  -- of `currNamespace`, which `plainValueDecl` definitions in sibling namespaces mutate without
  -- touching `fileAutoDigest` or `resolveGlobalName` on body identifiers.
  b := HashBuf.putNat b extraNs.size
  for ns in extraNs do
    b := HashBuf.putName b ns
    let resPub := resolveNsSafe env sc.currNamespace openDecls ns
    let resPriv := resolveNsSafe envLookup sc.currNamespace openDecls ns
    b := HashBuf.putListName b resPub
    b := HashBuf.putListName b resPriv
    let rootStripped := ns.replacePrefix rootNamespace .anonymous
    for pfx in nsAncestors do
      let cand := if pfx.isAnonymous then rootStripped else pfx ++ ns
      b := HashBuf.putBool b (env.isNamespace cand)
      b := HashBuf.putBool b (envLookup.isNamespace cand)
    let resolvedForScope := if resPriv.isEmpty then [ns] else resPriv
    for r in resolvedForScope do
      openDecls := OpenDecl.simple r [] :: openDecls
  b := HashBuf.putNat b dedupIds.size
  for id in dedupIds do
    b := HashBuf.putName b id
    let cands := ResolveName.resolveGlobalName envLookup sc.opts sc.currNamespace openDecls id
    b := HashBuf.putNat b cands.length
    for (resolved, projs) in cands do
      b := HashBuf.putName b resolved
      b := HashBuf.putNat b projs.length
      for p in projs do
        b := HashBuf.putStr b p
  return sha256 b

-- Lean 4.36 `MutualDef.lean:1537` attaches implicit `@[defeq]` iff `declVal` syntactically matches
-- `:= rfl`; including this bit in `headerNorm` invalidates downstream `dsimp`/`simp` when a theorem
-- switches between `:= rfl` and `:= by ...` while keeping `:= by tac1` -> `:= by tac2` invariant.
private def isSyntacticRfl (declVal : Syntax) : Bool :=
  declVal matches `(Parser.Command.declVal| := rfl)

private def isDeclValSyntax (stx : Syntax) : Bool :=
  let k := stx.getKind
  k == ``Parser.Command.declValSimple ||
  k == ``Parser.Command.declValEqns ||
  k == ``Parser.Command.whereStructInst ||
  k == ``Parser.Command.declVal

private def declModsHaveAttrs (mods : Syntax) (sc : Scope) : Bool :=
  !sc.attrs.isEmpty || (mods.getNumArgs > 1 && !mods[1].isNone)

private def mkThmHeaderDigest (mods idStx sigStx valStx : Syntax) : ByteArray := Id.run do
  let mut b := HashBuf.putStr HashBuf.empty "LFTHMHDRv1"
  b := putSyntaxDocless b mods
  b := putSyntaxDocless b idStx
  b := putSyntaxDocless b sigStx
  b := HashBuf.putBool b (isSyntacticRfl valStx)
  return sha256 b

private def matchSingleTheoremStx? (stx : Syntax) (sc : Scope) : Option (Bool × ByteArray) := Id.run do
  -- Shape 1a: standard `Command.declaration` wrapping `Command.theorem`.
  if stx.isOfKind ``Parser.Command.declaration && stx.getNumArgs == 2 then
    let mods := stx[0]
    let decl := stx[1]
    if mods.isOfKind ``Parser.Command.declModifiers &&
       decl.isOfKind ``Parser.Command.theorem && decl.getNumArgs == 4 then
      return some (declModsHaveAttrs mods sc, mkThmHeaderDigest mods decl[1] decl[2] decl[3])
  -- Shape 1b: Mathlib/Batteries `syntax declModifiers group("lemma " declId declSig declVal)`.
  if stx.getNumArgs == 2 && stx[0].isOfKind ``Parser.Command.declModifiers then
    let mods := stx[0]
    let body := stx[1]
    if body.getNumArgs == 4 then
      if let .atom _ "lemma" := body[0] then
        if body[1].isOfKind ``Parser.Command.declId &&
           body[2].isOfKind ``Parser.Command.declSig &&
           isDeclValSyntax body[3] then
          return some (declModsHaveAttrs mods sc, mkThmHeaderDigest mods body[1] body[2] body[3])
  -- Shape 2: flat custom `macro mods:declModifiers "lemma" id:declId sig:declSig val:declVal`.
  if stx.getNumArgs == 5 && stx[0].isOfKind ``Parser.Command.declModifiers then
    if let .atom _ "lemma" := stx[1] then
      if stx[2].isOfKind ``Parser.Command.declId &&
         stx[3].isOfKind ``Parser.Command.declSig &&
         isDeclValSyntax stx[4] then
        return some (declModsHaveAttrs stx[0] sc, mkThmHeaderDigest stx[0] stx[2] stx[3] stx[4])
  return none

private def isPureScopeOnlyCmd (k : Name) : Bool :=
  k == ``Parser.Command.variable ||
  k == ``Parser.Command.universe ||
  k == ``Parser.Command.include ||
  k == ``Parser.Command.omit ||
  k == ``Parser.Command.set_option ||
  k == ``Parser.Command.unlock_limits

private def isPureInPrefixCmd (k : Name) : Bool :=
  isPureScopeOnlyCmd k || k == ``Parser.Command.open

private def isPureQueryCmd (k : Name) : Bool :=
  k == ``Parser.Command.check ||
  k == ``Parser.Command.print ||
  k == ``Parser.Command.printSig ||
  k == ``Parser.Command.printAxioms ||
  k == ``Parser.Command.printEqns ||
  k == ``Parser.Command.synth ||
  k == ``Parser.Command.where ||
  k == ``Parser.Command.version ||
  k == `Lean.Parser.Command.reduce

private def applySetOptionStx (opts : Options) (stx : Syntax) : Options :=
  if (stx.isOfKind ``Parser.Command.set_option ||
      stx.isOfKind ``Parser.Term.set_option ||
      stx.isOfKind ``Parser.Tactic.set_option) && stx.getNumArgs >= 4 then
    let id := stx[1].getId.eraseMacroScopes
    let canon := if id.getRoot == `weak && id != `weak then id.replacePrefix `weak .anonymous else id
    -- `identWithPartialTrailingDot` emits two children (`stx[1]` ident + `stx[2]` optional dot),
    -- placing `optionValue` at `stx[3]`.
    let rawVal := stx[3]
    let valStx := if rawVal.getNumArgs == 1 then rawVal[0] else rawVal
    match valStx with
    | .atom _ "true" => opts.setBool canon true
    | .atom _ "false" => opts.setBool canon false
    | _ => opts
  else
    opts

inductive CmdClass where
  | pureNoop
  | stubbableTheorem (hasAttrs : Bool) (headerDigest : ByteArray) (fullDigest : ByteArray)
  | plainValueDecl
  | automationMutator (fullDigest : ByteArray)
  deriving Inhabited

partial def classifyCommand (stx : Syntax) (sc : Scope) (parseHadErr : Bool) : CmdClass := Id.run do
  let full := syntaxDoclessDigest stx
  if parseHadErr || stx.hasMissing then
    return .automationMutator full
  let k := stx.getKind
  if isPureQueryCmd k || isPureScopeOnlyCmd k then
    return .pureNoop
  -- Deprecated old section variable mode allows proof-body references to alter theorem binders,
  -- breaking header/body independence under `debug.proofAsSorry = true`.
  let allowStub := !(sc.opts.getBool `deprecated.oldSectionVars false)
  if allowStub then
    if let some (hasAttrs, hdr) := matchSingleTheoremStx? stx sc then
      return .stubbableTheorem hasAttrs hdr full
    if k == ``Parser.Command.mutual && stx.getNumArgs >= 3 then
      let elems := stx[1].getArgs
      if !elems.isEmpty then
        let mut allThms := true
        let mut anyAttrs := false
        let mut hb := HashBuf.putStr HashBuf.empty "LFMUTTHMv1"
        hb := HashBuf.putNat hb elems.size
        for e in elems do
          match matchSingleTheoremStx? e sc with
          | some (ha, hd) =>
            anyAttrs := anyAttrs || ha
            hb := HashBuf.putRaw32 hb hd
          | none =>
            allThms := false
        if allThms then
          return .stubbableTheorem anyAttrs (sha256 hb) full
    if k == ``Parser.Command.in && stx.getNumArgs == 3 then
      let c1 := stx[0]
      let c2 := stx[2]
      if isPureInPrefixCmd c1.getKind then
        let sc2 := { sc with opts := applySetOptionStx sc.opts c1 }
        match classifyCommand c2 sc2 false with
        | .stubbableTheorem hasAttrs hdr _ =>
          let hb := HashBuf.putRaw32 (HashBuf.putRaw32 (HashBuf.putStr HashBuf.empty "LFINv1") (syntaxDoclessDigest c1)) hdr
          return .stubbableTheorem hasAttrs (sha256 hb) full
        | _ => pure ()
  if k == ``Parser.Command.declaration && stx.getNumArgs == 2 then
    let mods := stx[0]
    let decl := stx[1]
    if mods.isOfKind ``Parser.Command.declModifiers && !declModsHaveAttrs mods sc then
      let dk := decl.getKind
      let isPlain :=
        dk == ``Parser.Command.abbrev || dk == ``Parser.Command.opaque || dk == ``Parser.Command.axiom ||
        (dk == ``Parser.Command.definition && !(decl.getNumArgs >= 5 && !decl[4].isNone))
      if isPlain then
        return .plainValueDecl
  return .automationMutator full

private def isTaintingKeywordAtom (v : String) : Bool :=
  v == "initialize" ||
  v == "builtin_initialize" ||
  v == "register_option" ||
  v == "register_builtin_option" ||
  v == "register_linter_set" ||
  v == "register_simp_attr" ||
  v == "register_label_attr" ||
  v == "#reset_min_imports" ||
  v == "#import_bumps"

def isMinImportsActive (env : Environment) (opts : Options) : Bool :=
  let lo : Linter.LinterOptions := {
    toOptions := opts
    linterSets := (Linter.linterSetsExt.getState env).merged
  }
  Linter.getLinterValue { name := `linter.minImports, defValue := false } lo

-- These mutate or accumulate process-global `IO.Ref` state that outlives snapshots and warm
-- checks (including `linter.minImports` via `register_linter_set` aliases).
partial def cmdTouchesProcessGlobalRefs
    (env : Environment) (opts : Options) (stx : Syntax) : Bool := Id.run do
  if stx.isOfKind ``Parser.Command.in && stx.getNumArgs == 3 then
    let c1 := stx[0]
    let c2 := stx[2]
    if c1.isOfKind ``Parser.Command.set_option then
      let opts' := applySetOptionStx opts c1
      return isMinImportsActive env opts' || cmdTouchesProcessGlobalRefs env opts' c2
    return cmdTouchesProcessGlobalRefs env opts c1 || cmdTouchesProcessGlobalRefs env opts c2
  if stx.isOfKind ``Parser.Command.withExporting && stx.getNumArgs >= 2 then
    return cmdTouchesProcessGlobalRefs env opts stx[1]
  if stx.isOfKind ``Parser.Command.set_option then
    return isMinImportsActive env (applySetOptionStx opts stx)
  if (stx.find? fun s =>
      (s.isOfKind ``Parser.Term.set_option || s.isOfKind ``Parser.Tactic.set_option) &&
      isMinImportsActive env (applySetOptionStx opts s)).isSome then
    return true
  let ks := stx.getKind.toString
  if ks.endsWith ".initialize" ||
     ks.endsWith ".register_option" ||
     ks.endsWith ".register_builtin_option" ||
     ks.endsWith ".register_linter_set" ||
     ks.endsWith ".register_simp_attr" ||
     ks.endsWith ".register_label_attr" then
    return true
  for a in stx.getArgs do
    match a with
    | .atom _ v =>
      if isTaintingKeywordAtom v then return true
    | .node _ nk nargs =>
      if nk != ``Parser.Command.declModifiers then
        for na in nargs do
          if let .atom _ v := na then
            if isTaintingKeywordAtom v then return true
    | _ => pure ()
  return false

def constKindByte : ConstantKind → UInt8
  | .defn => 0
  | .thm => 1
  | .axiom => 2
  | .opaque => 3
  | .quot => 4
  | .induct => 5
  | .ctor => 6
  | .recursor => 7

def safetyByte : DefinitionSafety → UInt8
  | .unsafe => 0
  | .safe => 1
  | .partial => 2

def quotKindByte : QuotKind → UInt8
  | .type => 0
  | .ctor => 1
  | .lift => 2
  | .ind => 3

def putReducibilityHints (buf : ByteArray) : ReducibilityHints → ByteArray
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

structure MerkleState where
  memo     : NameMap ByteArray := {}
  visiting : NameSet := {}

private def reducibilityStatusByte : Lean.ReducibilityStatus → UInt8
  | .reducible => 1
  | .semireducible => 2
  | .irreducible => 3
  | .implicitReducible => 4
  | .instanceReducible => 5

def putConstModifierTags (buf : ByteArray) (envPriv envPub : Environment) (c : Name) : ByteArray :=
  let isPub := (envPub.findAsync? c (skipRealize := true)).isSome
  let hasDefEq := Lean.defeqAttr.hasTag envPriv c
  let isMeta := Lean.isMarkedMeta envPriv c
  let isNoncomp := Lean.isNoncomputable envPriv c (asyncMode := .local)
  let isProt := Lean.isProtected envPriv c
  let redB := reducibilityStatusByte (Lean.getReducibilityStatusCore envPriv c)
  let buf := HashBuf.putBool buf isPub
  let buf := HashBuf.putBool buf hasDefEq
  let buf := HashBuf.putBool buf isMeta
  let buf := HashBuf.putBool buf isNoncomp
  let buf := HashBuf.putBool buf isProt
  buf.push redB

-- `(env.setExporting false).findAsync? c (skipRealize := true)` is mandatory so private and
-- non-`@[expose]` definitions in a `module` file expose their full `DefinitionVal.value` while
-- theorems hash only their signature + `defeqAttr` (preserving proof irrelevance).
partial def computeMerkleConstSig
    (envPriv : Environment) (envPub : Environment)
    (localModIdxs : Std.HashSet ModuleIdx)
    (memoRef : IO.Ref MerkleState) (c : Name) : BaseIO (Option ByteArray) := do
  unless isTrackedConst envPriv localModIdxs c do
    return none
  let st ← memoRef.get
  if let some d := st.memo.find? c then
    return some d
  if st.visiting.contains c then
    return some (sha256 (HashBuf.putName (HashBuf.putStr HashBuf.empty "LFCYCLE") c))
  let some ainfo := envPriv.findAsync? c (skipRealize := true) | return none
  memoRef.modify fun s => { s with visiting := s.visiting.insert c }

  let sig := ainfo.toConstantVal

  let mut b := HashBuf.putStr HashBuf.empty "LFCONSTv2"
  b := b.push (constKindByte ainfo.kind)
  b := HashBuf.putName b c
  b := putConstModifierTags b envPriv envPub c
  b := HashBuf.putListName b sig.levelParams
  b := HashBuf.putRaw32 b (exprStructDigest sig.type)

  let mut usedArr : Array Name := sig.type.getUsedConstants
  if ainfo.kind != .thm then
    let cinfo := ainfo.toConstantInfo
    match cinfo with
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
    for ex in constInfoExtraExprs cinfo do
      usedArr := usedArr ++ ex.getUsedConstants

  let sortedUsed := usedArr.qsort Name.lt
  let mut depPairs : Array (Name × ByteArray) := #[]
  let mut prev : Option Name := none
  for u in sortedUsed do
    if prev != some u && u != c then
      prev := some u
      if let some ud ← resolveTrackedConstOrParentSig envPriv envPub localModIdxs memoRef u then
        depPairs := depPairs.push ud
  b := HashBuf.putNat b depPairs.size
  for (dn, dd) in depPairs do
    b := HashBuf.putName b dn
    b := HashBuf.putRaw32 b dd

  let digest := sha256 b
  memoRef.modify fun s => { memo := s.memo.insert c digest, visiting := s.visiting.erase c }
  return some digest
where
  -- Tactics like `simp [g]` reference realized equational theorems `g.eq_1` that do not yet exist
  -- in `preEnv` before elaboration; resolving `g.eq_1` upward to its owning declaration `g` binds
  -- the dependency cleanly to `g`'s definition signature without failing lookup in a fresh check.
  resolveTrackedConstOrParentSig
      (envPriv envPub : Environment) (localModIdxs : Std.HashSet ModuleIdx)
      (memoRef : IO.Ref MerkleState) (u : Name) : BaseIO (Option (Name × ByteArray)) := do
    unless isTrackedConst envPriv localModIdxs u do
      return none
    if let some d ← computeMerkleConstSig envPriv envPub localModIdxs memoRef u then
      return some (u, d)
    let mut cur := u.getPrefix
    while !cur.isAnonymous do
      if !isTrackedConst envPriv localModIdxs cur then
        return none
      if (envPriv.findAsync? cur (skipRealize := true)).isSome then
        if let some d ← computeMerkleConstSig envPriv envPub localModIdxs memoRef cur then
          return some (cur, d)
        return none
      cur := cur.getPrefix
    return none


end LeanFastWorker
