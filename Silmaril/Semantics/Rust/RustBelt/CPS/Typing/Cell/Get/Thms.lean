module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Get.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Cell.Get

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Lifetime Packed
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

/-- Frozen [`cell_get_type`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/cell.v#L121-138)
(SHA-256 `9c0abc9598c84a78b5bb6591bc505f31d75c60da595edea9e79d26c97f3169cc`).
The actual function produces a boxed copy from a shared Cell reference
for any well-formed packed pointee with the frozen Copy laws. -/
theorem cell_get_type (ty : PackedType GF) (wf : TyWf ty) (copy : PackedCopy ty) :
    TypedVal (cellGet ty.size) (cellGetType ty wf).own :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.cell_get_type ty wf copy

/-- Register the delayed Cell payload, apply the actual CPS function to its
reference box, and pass the boxed copy to the continuation. The one-shot
recovery for the original payload survives the copy. -/
theorem wp_cell_get_registered (ty : PackedType GF) (copy : PackedCopy ty)
    (α : Lft) (tid : NaInvPoolName) (c ptr : Location) (k : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
      ▷ ownedCells ptr ty.own tid -∗
      ▷ mapstoVec c 1 [.lit (.loc ptr)] -∗ ▷ freeable c 1 1 -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
        packedBox ty tid [r] -∗
        (lft_dead G.atomicName α ={⊤}=∗ ▷ ownedCells ptr ty.own tid) -∗
        WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗
      WP (Expr.app (cellGet ty.size).toExpr [k.toExpr, .lit (.loc c)]) {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.wp_cell_get_registered ty copy α tid c ptr k post

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
