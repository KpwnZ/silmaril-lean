module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.CallOnce.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Traits.Thms
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.SpawnCallOnce

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Lifetime Packed

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- The worker's fresh call lifetime satisfies the frozen `call_once`
signature under the parent spawn signature's external context. -/
theorem spawn_call_once_external_sat (fty retty : PackedType GF) (fwf : TyWf fty)
    (rwf : TyWf retty) (parent call : Lft) :
    ExternalCtxSat (GF := GF) (spawnFunctionExternal fty retty fwf rwf parent) []
      ((spawnCallOnceParams fty retty fwf rwf).external call) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.spawn_call_once_external_sat fty retty fwf rwf parent call

/-- Call the typed worker in an initialized child pool. The boxed argument
is transported from the parent by `Send`, and the call ends its own lifetime. -/
theorem wp_call_once_in_child (E : ExternalCtx) (sig : FunctionParams GF 1)
    (parent child : NaInvPoolName) (f arg k : Value)
    (env : ∀ κ, ExternalCtxSat (GF := GF) E [] (sig.external κ))
    (sendArg : Send sig.args[0]) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own child ⊤ -∗
      functionOwnership (fun _ : Unit => sig) parent [f] -∗ packedBox sig.args[0] parent [arg] -∗
      callResult sig.result 1 k -∗ WP (callValues f (Vector.singleton arg) k) {{ _v, True }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.wp_call_once_in_child E sig parent child f arg k env sendArg

/-- Run the frozen unary `call_once` shape inside an actual fork. The
continuation applies `finish` to the handle and returned box after
changing the result ownership back to the parent index. -/
theorem wp_fork_call_once (E : ExternalCtx) (sig : FunctionParams GF 1) (parent : NaInvPoolName)
    (f arg finish handle : Value) (frame : IProp GF)
    (env : ∀ κ, Packed.ExternalCtxSat (GF := GF) E [] (sig.external κ))
    (sendArg : Packed.Send sig.args[0]) (sendResult : Packed.Send sig.result) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own parent ⊤ -∗
      functionOwnership (fun _ : Unit => sig) parent [f] -∗ packedBox sig.args[0] parent [arg] -∗
      spawnFinishResult sig.result parent finish handle -∗ frame -∗
      WP (Expr.fork (callValues f (Vector.singleton arg) (spawnFinishCont finish handle)))
        {{ w, ⌜w = .lit .poison⌝ ∗ NonAtomicInvariant.own parent ⊤ ∗ frame }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.wp_fork_call_once E sig parent f arg finish handle
    frame env sendArg sendResult

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
