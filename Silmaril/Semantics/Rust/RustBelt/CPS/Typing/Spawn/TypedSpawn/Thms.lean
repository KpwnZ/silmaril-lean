module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.TypedSpawn.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.SpawnTyped

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Lifetime Packed
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF] [TokenG GF]
local bi (IProp GF)

/-- Apply the frozen worker to the new protocol address. It allocates a
fresh child pool, calls the represented function, and publishes the
returned box at the parent index. -/
theorem wp_spawn_worker (E : ExternalCtx) (sig : FunctionParams GF 1)
    (parent : NaInvPoolName) (f arg : Value)
    (env : ∀ κ, ExternalCtxSat (GF := GF) E [] (sig.external κ))
    (sendArg : Send sig.args[0]) (sendResult : Send sig.result) :
    ⊢ lftCtx -∗ externalCtx E -∗ functionOwnership (fun _ : Unit => sig) parent [f] -∗
      packedBox sig.args[0] parent [arg] -∗
      ∀ c : Location, finishHandle c (fun r => packedBox sig.result parent [r]) -∗
        WP (Expr.app (spawnWorker f arg).toExpr [Expr.lit (.loc c)]) {{ _v, True }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.wp_spawn_worker E sig parent f arg env sendArg sendResult

/-- The substituted body of frozen spawn evaluates the typed worker value,
forks with a fresh pool, allocates a boxed handle, and returns to `k`. -/
theorem wp_spawn_library_body (fty retty : PackedType GF) (fwf : TyWf fty) (rwf : TyWf retty)
    (sendF : Send fty) (sendR : Send retty) (f k arg : Value)
    (typed : TypedVal f (packedUnaryFunction (spawnCallOnceParams fty retty fwf rwf)).own)
    (κ : Lft) (L : LocalCtx) (parent : NaInvPoolName) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx (spawnFunctionExternal fty retty fwf rwf κ) -∗
      NonAtomicInvariant.own parent ⊤ -∗ localCtx L -∗ packedBox fty parent [arg] -∗
      (∀ b : Value, NonAtomicInvariant.own parent ⊤ -∗ localCtx L -∗
        packedBox (joinHandleType retty) parent [b] -∗
        WP (Expr.app k.toExpr [b.toExpr]) {{ post }}) -∗
      WP (spawnLibraryBody f k.toExpr arg.toExpr) {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.wp_spawn_library_body fty retty fwf rwf sendF sendR
    f k arg typed κ L parent post

/-- Frozen `spawn_type` (`typing/lib/spawn.v:75–114`).
The only type-level transfer premises are `Send` for the worker's
environment and result. The child's call and publication use its own pool. -/
theorem spawn_type (fty retty : PackedType GF) (fwf : TyWf fty) (rwf : TyWf retty)
    (sendF : Send fty) (sendR : Send retty) (f : Value)
    (typed : TypedVal f (packedUnaryFunction (spawnCallOnceParams fty retty fwf rwf)).own) :
    TypedVal (spawnLibraryFn f) (spawnFunctionType fty retty fwf rwf).own :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.spawn_type fty retty fwf rwf sendF sendR f typed

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
