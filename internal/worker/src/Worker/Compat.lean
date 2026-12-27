import Lean
import Worker.Crypto

namespace LeanFastWorker

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fn := mkIdent `literalStructDigest
  if env.contains `Lean.Literal.byteArrayVal then
    elabCommand (← `(
      def $fn : Literal → ByteArray
        | .natVal n => sha256 (HashBuf.putNat (HashBuf.empty.push 9) n)
        | .strVal s => sha256 (HashBuf.putStr (HashBuf.empty.push 10) s)
        | .byteArrayVal bs => sha256 (HashBuf.putBytes (HashBuf.empty.push 13) bs)
    ))
  else
    elabCommand (← `(
      def $fn : Literal → ByteArray
        | .natVal n => sha256 (HashBuf.putNat (HashBuf.empty.push 9) n)
        | .strVal s => sha256 (HashBuf.putStr (HashBuf.empty.push 10) s)
    ))

run_cmd do
  let env ← getEnv
  let fn := mkIdent `putInductiveFlags
  if env.contains `Lean.InductiveVal.isReflexive then
    elabCommand (← `(
      def $fn (b : ByteArray) (v : InductiveVal) : ByteArray :=
        HashBuf.putBool b v.isReflexive
    ))
  else
    elabCommand (← `(
      def $fn (b : ByteArray) (v : InductiveVal) : ByteArray :=
        let b := HashBuf.putBool b v.isImpredicative
        let b := HashBuf.putBool b v.isK
        let b := HashBuf.putBool b v.hasProjections
        let b := HashBuf.putBool b v.hasEta
        HashBuf.putBool b v.hasLargeElim
    ))

run_cmd do
  let env ← getEnv
  let fn := mkIdent `collectImportedAxioms
  if env.contains `Lean.collectAxiomsCore then
    elabCommand (← `(
      def $fn (_envPriv : Environment) (c : Name) : Array Name :=
        #[Name.mkStr (Name.mkNum .anonymous 0) "leanfast_imported" ++ c]
    ))
  else
    let legacyFn := mkIdent `Lean.collectAxioms
    elabCommand (← `(
      def $fn (envPriv : Environment) (c : Name) : Array Name :=
        @$legacyFn (ReaderT Environment Id) _ ⟨read, fun _ => pure ()⟩ c envPriv
    ))

run_cmd do
  let env ← getEnv
  let fn := mkIdent `applyRestrictMeta
  if env.contains `Lean.restrictMetaIfRequested then
    let restrictFn := mkIdent `Lean.restrictMetaIfRequested
    elabCommand (← `(
      def $fn (opts : Options) : BaseIO Unit :=
        $restrictFn opts
    ))
  else
    elabCommand (← `(
      def $fn (_opts : Options) : BaseIO Unit :=
        pure ()
    ))

run_cmd do
  let env ← getEnv
  let fn := mkIdent `handleCollectAxiomsJson
  if env.contains `Lean.CollectAxioms.handleRequest then
    let reqTy := mkIdent `Lean.CollectAxioms.Request
    let handleFn := mkIdent `Lean.CollectAxioms.handleRequest
    elabCommand (← `(
      def $fn (reqLine : String) (importArts : NameMap ImportArtifacts) : IO String := do
        let req : $reqTy ← IO.ofExcept (Json.parse reqLine >>= fromJson?)
        let res ← ($handleFn:ident req importArts)
        return (toJson res).compress
    ))
  else
    elabCommand (← `(
      def $fn (_reqLine : String) (_importArts : NameMap ImportArtifacts) : IO String :=
        throw <| IO.userError "collect-axioms is not supported by this Lean toolchain"
    ))

end LeanFastWorker
