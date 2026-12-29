import Lean
import Lean.Server.Completion.CompletionUtils
import Worker.Crypto

namespace LeanFastWorker

open Lean Elab

structure ElabDeps where
  constants : NameSet := {}
  fields    : NameSet := {}

private def ElabDeps.addFields (deps : ElabDeps) (constTypes fieldPrefixes : Array Name) (field : Name)
    (opens : List OpenDecl) : ElabDeps := Id.run do
  let mut fields := deps.fields
  for pfx in fieldPrefixes do
    let name := privateToUserName pfx ++ field
    fields := fields.insert name
    for op in opens do
      match op with
      | .simple ns except =>
        unless except.contains name do fields := fields.insert (ns ++ name)
      | .explicit alias target =>
        if alias.isPrefixOf name then fields := fields.insert (name.replacePrefix alias target)
  return { constants := deps.constants ++ NameSet.ofArray constTypes, fields }

private def trySynthInst? (d : Expr) : MetaM (Option Expr) := do
  let d ← instantiateMVars d
  try Meta.synthInstance? d catch _ => pure none

private def tryResolveDefaultInst (mvarId : MVarId) : MetaM Bool := do
  if (← mvarId.isAssigned) then return false
  let ty ← instantiateMVars (← mvarId.getType)
  let some cls ← Meta.isClass? ty | return false
  for (defInst, _) in (← Meta.getDefaultInstances cls) do
    let ok ← commitWhen do
      try
        let cand ← Meta.mkConstWithFreshMVarLevels defInst
        let (mvars, bis, _) ← Meta.forallMetaTelescopeReducing (← Meta.inferType cand)
        if !(← Meta.withAssignableSyntheticOpaque <| Meta.isDefEqGuarded (mkMVar mvarId) (mkAppN cand mvars)) then
          return false
        for i in *...bis.size do
          if bis[i]! == .instImplicit then
            let mv := mvars[i]!.mvarId!
            if !(← mv.isAssigned) then
              if let some inst ← trySynthInst? (← mv.getType) then
                mv.assign inst
        return true
      catch _ => return false
    if ok then return true
  return false

private partial def collectDotReceiverTypes (type : Expr) : MetaM (Array Name × Array Name) := do
  let (_, (cs, ps, _)) ← visit type |>.run (#[], #[], #[])
  return (cs, ps)
where
  pushConst (n : Name) : StateRefT (Array Name × Array Name × Array MVarId) MetaM Unit :=
    modify fun (cs, ps, pend) => (cs.push n, ps.push n, pend)
  pushNamespace (n : Name) : StateRefT (Array Name × Array Name × Array MVarId) MetaM Unit :=
    modify fun (cs, ps, pend) => (cs, ps.push n, pend)
  pushPending (m : MVarId) : StateRefT (Array Name × Array Name × Array MVarId) MetaM Unit :=
    modify fun (cs, ps, pend) => (cs, ps, pend.push m)
  resolvePending : StateRefT (Array Name × Array Name × Array MVarId) MetaM Bool := do
    let pend := (← get).2.2
    let mut progressed := false
    for mv in pend do
      if !(← mv.isAssigned) then
        if let some inst ← trySynthInst? (← mv.getType) then
          mv.assign inst
          progressed := true
    if progressed then return true
    for mv in pend do
      if (← tryResolveDefaultInst mv) then
        return true
    return false
  visit (type : Expr) : StateRefT (Array Name × Array Name × Array MVarId) MetaM Unit := do
    let type ← Meta.whnfCore (← instantiateMVars type)
    match type with
    | .forallE _ d b bi =>
      if bi.isInstImplicit then
        if let some inst ← trySynthInst? d then
          visit (b.instantiate1 inst)
        else
          let mvar ← Meta.mkFreshExprMVar d
          pushPending mvar.mvarId!
          visit (b.instantiate1 mvar)
      else if bi.isImplicit || bi.isStrictImplicit then
        if bi.isStrictImplicit then
          pushNamespace `Function
        let mvar ← Meta.mkFreshExprMVar d
        visit (b.instantiate1 mvar)
      else if let some defVal := d.getOptParamDefault? then
        visit (b.instantiate1 defVal)
      else
        pushNamespace `Function
    | _ =>
      if type.getAppFn.isMVar then
        if (← resolvePending) then
          visit type
          return ()
      let .const typeName _ := type.getAppFn | return ()
      pushConst typeName
      if isStructure (← getEnv) typeName then
        for parentName in (← getAllParentStructures typeName) do
          pushConst parentName
      if let some unfolded ← Lean.Server.Completion.unfoldDefinitionGuarded? type then
        visit unfolded

private partial def peelExplicitArgs (ty : Expr) (n : Nat) : MetaM (Option Expr) := do
  let ty ← Meta.whnfCore (← instantiateMVars ty)
  match ty with
  | .forallE _ d b bi =>
    if bi.isInstImplicit then
      let arg ← match ← trySynthInst? d with
        | some inst => pure inst
        | none => Meta.mkFreshExprMVar d
      peelExplicitArgs (b.instantiate1 arg) n
    else if bi.isImplicit || bi.isStrictImplicit then
      peelExplicitArgs (b.instantiate1 (← Meta.mkFreshExprMVar d)) n
    else if let some defVal := d.getOptParamDefault? then
      peelExplicitArgs (b.instantiate1 defVal) n
    else if n == 0 then
      return some ty
    else
      peelExplicitArgs (b.instantiate1 (← Meta.mkFreshExprMVar d)) (n - 1)
  | _ =>
    if n == 0 then
      return some ty
    if let some unfolded ← Lean.Server.Completion.unfoldDefinitionGuarded? ty then
      peelExplicitArgs unfolded n
    else
      return none

private def countExplicitArgs (fnName : Name) (args : Array Expr) : MetaM Nat := do
  if args.isEmpty then return 0
  let mut fnTy ← try Meta.inferType (← Meta.mkConstWithFreshMVarLevels fnName) catch _ => return 0
  let mut nExp := 0
  for arg in args do
    fnTy ← Meta.whnf fnTy
    match fnTy with
    | .forallE _ _ b bi =>
      if bi.isExplicit then nExp := nExp + 1
      fnTy := b.instantiate1 arg
    | _ => break
  return nExp

private def resolveMethodTargets
    (env : Environment) (opts : Options) (opens : List OpenDecl)
    (prefixes : Array Name) (field : Name) : Array Name := Id.run do
  let mut out : Array Name := #[]
  for pfx in prefixes do
    if isStructure env pfx then
      if let some baseStruct := findField? env pfx field then
        if let some fi := getFieldInfo? env baseStruct field then
          out := out.push fi.projFn
    for (n, projs) in ResolveName.resolveGlobalName env opts .anonymous opens (privateToUserName pfx ++ field) do
      if projs.isEmpty then
        out := out.push n
  return dedupSortNames out

private partial def collectDotChainFields
    (d : ElabDeps) (ty : Expr) (fields : List Name) (opens : List OpenDecl) : MetaM ElabDeps := do
  match fields with
  | [] => return d
  | field :: rest =>
    let (constTypes, fieldPrefixes) ← collectDotReceiverTypes ty
    let mut d := d.addFields constTypes fieldPrefixes field opens
    if rest.isEmpty then return d
    let methods := resolveMethodTargets (← getEnv) (← getOptions) opens fieldPrefixes field
    for m in methods do
      d := { d with constants := d.constants.insert m }
      try
        let mTy ← Meta.inferType (← Meta.mkConstWithFreshMVarLevels m)
        if let some nextTy ← peelExplicitArgs mTy 1 then
          d ← collectDotChainFields d nextTy rest opens
      catch _ => pure ()
    return d

private def resolveIdCandidates (ctx : ContextInfo) (stx : Syntax) (id : Name) :
    MetaM (List (Name × List String)) := do
  if (← resolveLocalName id).isSome then
    return []
  if let .ident _ _ _ preresolved := stx then
    let decls := preresolved.filterMap fun
      | .decl n projs => some (n, projs)
      | _ => none
    if !decls.isEmpty then
      return decls
  return ResolveName.resolveGlobalName ctx.env ctx.options ctx.currNamespace ctx.openDecls id.eraseMacroScopes

private def addOverloadGroup (m : NameMap (Array Name)) (names : Array Name) : NameMap (Array Name) :=
  names.foldl (init := m) fun acc n =>
    let others := names.filter (· != n)
    let prev := acc.find? n |>.getD #[]
    acc.insert n (dedupSortNames (prev ++ others))

open Lean.Server.Completion in
def collectElabDeps (state : InfoState) : IO ElabDeps := do
  let (deps, overloads) ← state.trees.foldlM (init := ({}, ({} : NameMap (Array Name)))) fun acc tree =>
    tree.foldInfoM (init := acc) fun ctx info (d, ov) => do
      match info with
      | .ofTermInfo t =>
        if let some n := t.expr.getAppFn.constName? then
          return ({ d with constants := d.constants.insert n }, ov)
        return (d, ov)
      | .ofFieldInfo f =>
        return ({ d with constants := d.constants.insert f.projName }, ov)
      | .ofCompletionInfo (.id stx id false lctx _) =>
        ctx.runMetaM lctx do
          let cands ← resolveIdCandidates ctx stx id
          if cands.length <= 1 then
            return (d, ov)
          let mut d := d
          let mut bare : Array Name := #[]
          for (declName, projs) in cands do
            d := { d with constants := d.constants.insert declName }
            if projs.isEmpty then
              bare := bare.push declName
            else
              try
                let ty ← Meta.inferType (← Meta.mkConstWithFreshMVarLevels declName)
                d ← collectDotChainFields d ty (projs.map Name.mkSimple) ctx.openDecls
              catch _ => pure ()
          bare := dedupSortNames bare
          let ov := if bare.size > 1 then addOverloadGroup ov bare else ov
          return (d, ov)
      | .ofCompletionInfo (.dotId _ id lctx (some expected)) =>
        let types ← ctx.runMetaM lctx (getDotIdCompletionTypeNames expected)
        return (d.addFields types types id ctx.openDecls, ov)
      | _ => return (d, ov)
  let (deps, _) ← state.trees.foldlM (init := (deps, overloads)) fun acc tree =>
    tree.foldInfoM (init := acc) fun ctx info (d, ov) => do
      match info with
      | .ofCompletionInfo (.dot t _) =>
        ctx.runMetaM t.lctx do
          let field := t.stx.getId.eraseMacroScopes
          let (constTypes, fieldPrefixes) ← collectDotReceiverTypes (← Meta.inferType t.expr)
          let mut d := d.addFields constTypes fieldPrefixes field ctx.openDecls
          let mut ov := ov
          if let some chosenFn := t.expr.getAppFn.constName? then
            if let some alts := ov.find? chosenFn then
              let nExp ← countExplicitArgs chosenFn t.expr.getAppArgs
              let chosenMethods := resolveMethodTargets ctx.env ctx.options ctx.openDecls fieldPrefixes field
              let mut altMethods : Array Name := #[]
              for altName in alts do
                try
                  let altTy ← Meta.inferType (← Meta.mkConstWithFreshMVarLevels altName)
                  if let some recvTy ← peelExplicitArgs altTy nExp then
                    let (aConsts, aPrefixes) ← collectDotReceiverTypes recvTy
                    d := d.addFields aConsts aPrefixes field ctx.openDecls
                    altMethods := altMethods ++ resolveMethodTargets ctx.env ctx.options ctx.openDecls aPrefixes field
                catch _ => pure ()
              if !chosenMethods.isEmpty && !altMethods.isEmpty then
                let altDedup := dedupSortNames altMethods
                for cm in chosenMethods do
                  let others := altDedup.filter (· != cm)
                  if !others.isEmpty then
                    let prev := ov.find? cm |>.getD #[]
                    ov := ov.insert cm (dedupSortNames (prev ++ others))
          return (d, ov)
      | _ => return (d, ov)
  return deps

end LeanFastWorker
