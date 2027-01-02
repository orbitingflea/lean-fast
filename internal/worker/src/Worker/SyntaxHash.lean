import Lean
import Worker.Crypto

namespace LeanFastWorker

open Lean Elab Command Parser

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
    if isDocSyntaxKind kind then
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

def computeIdentResolutionHashAndSurfaceConsts (env : Environment) (sc : Scope) (cmdStx : Syntax)
    (scopeStx : Syntax := cmdStx) :
    ByteArray × Array Name := Id.run do
  let (rawIds, extraNs) := collectSurfaceIdentsAndOpens cmdStx #[] #[]
  let dedupIds := dedupSortNames rawIds
  let envLookup := env.setExporting false
  let scopes := collectDeclIdNsScopes sc.currNamespace scopeStx #[sc.currNamespace]
  let mut nsAncestors : Array Name := #[]
  if !extraNs.isEmpty then
    let mut seenAnc : NameSet := {}
    for effNs in scopes do
      for a in collectNamespaceAncestors effNs do
        if !seenAnc.contains a then
          seenAnc := seenAnc.insert a
          nsAncestors := nsAncestors.push a
  let mut openDecls := sc.openDecls
  let mut b := HashBuf.putStr HashBuf.empty "LFIDENTv3"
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
  let mut surfaceConsts : Array Name := #[]
  let mut seenConsts : NameSet := {}
  let encodeCands (b : ByteArray) (surfaceConsts : Array Name) (seenConsts : NameSet)
      (cands : List (Name × List String)) : ByteArray × Array Name × NameSet := Id.run do
    let mut b := HashBuf.putNat b cands.length
    let mut sc := surfaceConsts
    let mut seen := seenConsts
    for (resolved, projs) in cands do
      b := HashBuf.putName b resolved
      b := HashBuf.putNat b projs.length
      for p in projs do
        b := HashBuf.putStr b p
      if !seen.contains resolved then
        seen := seen.insert resolved
        sc := sc.push resolved
    return (b, sc, seen)
  b := HashBuf.putNat b dedupIds.size
  for id in dedupIds do
    b := HashBuf.putName b id
    let cands := ResolveName.resolveGlobalName envLookup sc.opts sc.currNamespace openDecls id
    let (b', sc', seen') := encodeCands b surfaceConsts seenConsts cands
    b := b'; surfaceConsts := sc'; seenConsts := seen'
    b := HashBuf.putNat b (scopes.size - 1)
    for i in [1:scopes.size] do
      let extraCands := ResolveName.resolveGlobalName envLookup sc.opts scopes[i]! openDecls id
      let (b', sc', seen') := encodeCands b surfaceConsts seenConsts extraCands
      b := b'; surfaceConsts := sc'; seenConsts := seen'
  return (sha256 b, surfaceConsts)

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

private def hasNestedAttributes (stx : Syntax) : Bool :=
  (stx.find? fun s => s.isOfKind ``Parser.Term.attributes).isSome

private def mkThmHeaderDigest (mods idStx sigStx valStx : Syntax) : ByteArray := Id.run do
  let mut b := HashBuf.putStr HashBuf.empty "LFTHMHDRv1"
  b := putSyntaxDocless b mods
  b := putSyntaxDocless b idStx
  b := putSyntaxDocless b sigStx
  b := HashBuf.putBool b (isSyntacticRfl valStx)
  return sha256 b

private def resolveDeclIdName (currNs : Name) (idStx : Syntax) : Option Name :=
  if idStx.isOfKind ``Parser.Command.declId && idStx.getNumArgs >= 1 then
    let id := idStx[0].getId.eraseMacroScopes
    if id.isAnonymous then
      none
    else if id.getRoot == rootNamespace then
      some (id.replacePrefix rootNamespace .anonymous)
    else
      some (currNs ++ id)
  else
    none

private def matchSingleTheoremStx? (stx : Syntax) (sc : Scope) : Option (ByteArray × Bool × Option Name) := Id.run do
  if stx.isOfKind ``Parser.Command.declaration && stx.getNumArgs == 2 then
    let mods := stx[0]
    let decl := stx[1]
    if mods.isOfKind ``Parser.Command.declModifiers &&
       decl.isOfKind ``Parser.Command.theorem && decl.getNumArgs == 4 &&
       !hasNestedAttributes decl then
      let hasAuto := declModsHaveAttrs mods sc || isSyntacticRfl decl[3]
      return some (mkThmHeaderDigest mods decl[1] decl[2] decl[3], hasAuto, resolveDeclIdName sc.currNamespace decl[1])
  if stx.getNumArgs == 2 && stx[0].isOfKind ``Parser.Command.declModifiers then
    let mods := stx[0]
    let body := stx[1]
    if body.getNumArgs == 4 && !hasNestedAttributes body then
      if let .atom _ "lemma" := body[0] then
        if body[1].isOfKind ``Parser.Command.declId &&
           body[2].isOfKind ``Parser.Command.declSig &&
           isDeclValSyntax body[3] then
          let hasAuto := declModsHaveAttrs mods sc || isSyntacticRfl body[3]
          return some (mkThmHeaderDigest mods body[1] body[2] body[3], hasAuto, resolveDeclIdName sc.currNamespace body[1])
  if stx.getNumArgs == 5 && stx[0].isOfKind ``Parser.Command.declModifiers then
    if let .atom _ "lemma" := stx[1] then
      if stx[2].isOfKind ``Parser.Command.declId &&
         stx[3].isOfKind ``Parser.Command.declSig &&
         isDeclValSyntax stx[4] &&
         !hasNestedAttributes stx[3] &&
         !hasNestedAttributes stx[4] then
        let hasAuto := declModsHaveAttrs stx[0] sc || isSyntacticRfl stx[4]
        return some (mkThmHeaderDigest stx[0] stx[2] stx[3] stx[4], hasAuto, resolveDeclIdName sc.currNamespace stx[2])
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

def applySetOptionStx (opts : Options) (stx : Syntax) : Options :=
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

private def isStandardDeclKind (dk : Name) : Bool :=
  dk == ``Parser.Command.instance ||
  dk == ``Parser.Command.structure ||
  dk == ``Parser.Command.inductive ||
  dk == ``Parser.Command.classInductive ||
  dk == ``Parser.Command.definition ||
  dk == ``Parser.Command.abbrev ||
  dk == ``Parser.Command.opaque ||
  dk == ``Parser.Command.axiom ||
  dk == ``Parser.Command.theorem

private def isSafeSimpleDeclAttr (n : Name) : Bool :=
  n == `reducible || n == `semireducible || n == `irreducible ||
  n == `implicit_reducible || n == `instance_reducible ||
  n == `defeq || n == `coe || n == `inline || n == `noinline ||
  n == `always_inline || n == `specialize || n == `nospecialize ||
  n == `expose || n == `default_instance || n == `refl || n == `symm || n == `trans

private def isSafeAttrItem (allowModifierTags : Bool) (item : Syntax) : Bool :=
  if item.isAtom then
    true
  else if item.isOfKind ``Parser.Term.attrInstance && item.getNumArgs >= 2 then
    let attr := item[1]
    let k := attr.getKind
    if k == ``Parser.Attr.simp || k == ``Parser.Attr.instance || k == `Lean.Parser.Attr.ext then
      true
    else if allowModifierTags && (k == ``Parser.Attr.specialize ||
        (k == ``Parser.Attr.simple && attr.getNumArgs >= 1 &&
          isSafeSimpleDeclAttr attr[0].getId.eraseMacroScopes)) then
      true
    else
      false
  else
    false

private def declModsAttrsSafe (mods : Syntax) (sc : Scope) : Bool :=
  if !sc.attrs.isEmpty then
    false
  else if mods.getNumArgs <= 1 || mods[1].isNone then
    true
  else if mods[1].getNumArgs == 1 then
    let attrs := mods[1][0]
    attrs.isOfKind ``Parser.Term.attributes &&
      attrs.getNumArgs >= 2 &&
      attrs[1].getArgs.all (isSafeAttrItem true)
  else
    false

private partial def isDeclCmd (stx : Syntax) (safeAttrsIn? : Option Scope := none) : Bool :=
  if stx.isOfKind ``Parser.Command.declaration && stx.getNumArgs == 2 then
    let mods := stx[0]
    let decl := stx[1]
    mods.isOfKind ``Parser.Command.declModifiers &&
      isStandardDeclKind decl.getKind &&
      match safeAttrsIn? with
      | none => true
      | some sc => !hasNestedAttributes decl && declModsAttrsSafe mods sc
  else if stx.isOfKind ``Parser.Command.mutual && stx.getNumArgs >= 3 then
    let elems := stx[1].getArgs
    !elems.isEmpty && elems.all (fun e => isDeclCmd e safeAttrsIn?)
  else if stx.isOfKind ``Parser.Command.in && stx.getNumArgs == 3 then
    isPureInPrefixCmd stx[0].getKind &&
      isDeclCmd stx[2] (safeAttrsIn?.map fun sc => { sc with opts := applySetOptionStx sc.opts stx[0] })
  else
    false

private def isScopeStructureCmd (stx : Syntax) : Bool :=
  let k := stx.getKind
  k == ``Parser.Command.section ||
  k == ``Parser.Command.namespace ||
  k == ``Parser.Command.end ||
  k == ``Parser.Command.open

private partial def hasAnyIdent (stx : Syntax) : Bool :=
  match stx with
  | .ident _ _ val _ => !val.eraseMacroScopes.isAnonymous
  | .node _ kind args => !isDocSyntaxKind kind && args.any hasAnyIdent
  | _ => false

private partial def collectUnsafeAttrNodes (stx : Syntax) (acc : Array Syntax) : Array Syntax := Id.run do
  match stx with
  | .node _ kind args =>
    if isDocSyntaxKind kind then
      return acc
    if kind == ``Parser.Term.attrInstance && args.size >= 2 then
      if isSafeAttrItem true stx then
        return acc
      let attr := args[1]!
      if attr.isOfKind ``Parser.Attr.simple && attr.getNumArgs >= 1 then
        let mut out := acc
        for i in [1:attr.getNumArgs] do
          if hasAnyIdent attr[i]! then
            out := out.push attr[i]!
        return out
      if hasAnyIdent attr then
        return acc.push attr
      return acc
    let mut out := acc
    for a in args do
      out := collectUnsafeAttrNodes a out
    return out
  | _ => acc

private def surfaceFallbackSyntax? (stx : Syntax) (sc : Scope) : Option Syntax := Id.run do
  if isScopeStructureCmd stx then
    return none
  else if isDeclCmd stx then
    let mut attrs := collectUnsafeAttrNodes stx #[]
    for a in sc.attrs do
      if a.raw.isOfKind ``Parser.Term.attrInstance then
        attrs := collectUnsafeAttrNodes a.raw attrs
      else if hasAnyIdent a.raw then
        attrs := attrs.push a.raw
    if attrs.isEmpty then
      return none
    else
      let mut parts : Array Syntax := #[]
      let mut cur := stx
      while cur.isOfKind ``Parser.Command.in && cur.getNumArgs == 3 do
        if cur[0].isOfKind ``Parser.Command.open then
          parts := parts.push cur[0]
        cur := cur[2]
      return some (Syntax.node .none nullKind (parts ++ attrs))
  else
    return some stx

def computeMutatorFallbackSurfaceConsts (env : Environment) (sc : Scope) (cmdStx : Syntax) :
    Array Name :=
  match surfaceFallbackSyntax? cmdStx sc with
  | none => #[]
  | some fbStx => (computeIdentResolutionHashAndSurfaceConsts env sc fbStx cmdStx).2

private def cmdMayMutateExistingModifiers (stx : Syntax) (sc : Scope) : Bool :=
  if isDeclCmd stx (some sc) then
    false
  else if stx.isOfKind ``Parser.Command.attribute && stx.getNumArgs >= 3 && sc.attrs.isEmpty then
    !stx[2].getArgs.all (isSafeAttrItem false)
  else
    true

inductive CmdClass where
  | pureNoop
  | stubbableTheorem (headerDigest : ByteArray) (fullDigest : ByteArray) (hasAutomation : Bool) (explicitNames : Array Name)
  | plainValueDecl
  | automationMutator (fullDigest : ByteArray) (mayMutateExisting : Bool)
  deriving Inhabited

partial def classifyCommand (stx : Syntax) (sc : Scope) (parseHadErr : Bool) : CmdClass := Id.run do
  let full := syntaxDoclessDigest stx
  if parseHadErr || stx.hasMissing then
    return .automationMutator full true
  let k := stx.getKind
  if isPureQueryCmd k || isPureScopeOnlyCmd k then
    return .pureNoop
  let allowStub :=
    !(sc.opts.getBool `deprecated.oldSectionVars false) &&
    sc.opts.getBool `backward.dsimp.useDefEqAttr true
  if allowStub then
    if let some (hdr, hasAuto, declName?) := matchSingleTheoremStx? stx sc then
      let explicitNames := match declName? with | some n => #[n] | none => #[]
      return .stubbableTheorem hdr full hasAuto explicitNames
    if k == ``Parser.Command.mutual && stx.getNumArgs >= 3 then
      let elems := stx[1].getArgs
      if !elems.isEmpty then
        let mut allThms := true
        let mut anyAuto := false
        let mut explicitNames : Array Name := Array.mkEmpty elems.size
        let mut hb := HashBuf.putStr HashBuf.empty "LFMUTTHMv1"
        hb := HashBuf.putNat hb elems.size
        for e in elems do
          match matchSingleTheoremStx? e sc with
          | some (hd, ea, declName?) =>
            hb := HashBuf.putRaw32 hb hd
            anyAuto := anyAuto || ea
            if let some n := declName? then
              explicitNames := explicitNames.push n
          | none => allThms := false
        if allThms then
          return .stubbableTheorem (sha256 hb) full anyAuto explicitNames
    if k == ``Parser.Command.in && stx.getNumArgs == 3 then
      let c1 := stx[0]
      let c2 := stx[2]
      if isPureInPrefixCmd c1.getKind then
        let sc2 := { sc with opts := applySetOptionStx sc.opts c1 }
        match classifyCommand c2 sc2 false with
        | .stubbableTheorem hdr _ hasAuto explicitNames =>
          let hb := HashBuf.putRaw32 (HashBuf.putRaw32 (HashBuf.putStr HashBuf.empty "LFINv1") (syntaxDoclessDigest c1)) hdr
          return .stubbableTheorem (sha256 hb) full hasAuto explicitNames
        | _ => pure ()
  if k == ``Parser.Command.declaration && stx.getNumArgs == 2 then
    let mods := stx[0]
    let decl := stx[1]
    if mods.isOfKind ``Parser.Command.declModifiers &&
       !declModsHaveAttrs mods sc &&
       !hasNestedAttributes decl then
      let dk := decl.getKind
      let isPlain :=
        dk == ``Parser.Command.abbrev || dk == ``Parser.Command.opaque || dk == ``Parser.Command.axiom ||
        (dk == ``Parser.Command.definition && !(decl.getNumArgs >= 5 && !decl[4].isNone))
      if isPlain then
        return .plainValueDecl
  return .automationMutator full (cmdMayMutateExistingModifiers stx sc)

end LeanFastWorker
