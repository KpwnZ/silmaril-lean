module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.CallOnce.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Traits.Thms
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.SpawnCallOnce

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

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
