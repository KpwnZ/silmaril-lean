module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Replace.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Cell.Replace

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Lifetime Packed
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

/-- Frozen [`cell_replace_type`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/cell.v#L141-190)
(SHA-256 `9c0abc9598c84a78b5bb6591bc505f31d75c60da595edea9e79d26c97f3169cc`).
The only pointee premise is `TyWf`. The boxed old value goes to the
continuation after the two copies, the loan close, and both deletions. -/
theorem cell_replace_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal (cellReplace ty.size) (cellReplaceType ty wf).own :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.cell_replace_type ty wf

/-- A direct WP for the substituted body. The aliveness premise is discharged
by the elaborated external context in `cell_replace_type`. -/
theorem wp_cell_replace_body (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (α : Lft) (ty : PackedType GF) (alive : LocalLifetimeAlive (GF := GF) E L α)
    (k c x : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      packedBox (sharedRef α (cellType ty)) tid [c] -∗ packedBox ty tid [x] -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
        packedBox ty tid [r] -∗ WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗
      WP (cellReplaceBody ty.size k.toExpr c.toExpr x.toExpr) {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.wp_cell_replace_body E L tid α ty alive k c x post

/-- Register a real two-cell loan and apply the actual replacement function
to integer vectors `[17, -9]` and `[-3, 42]`. The continuation receives a
typed result box and the registration's death recovery. -/
theorem wp_cell_replace_integer_pair (α : Lft) (tid : NaInvPoolName) (c ptr x : Location)
    (k : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
      ▷ mapstoVec ptr 1 [.lit (.int 17), .lit (.int (-9))] -∗
      ▷ mapstoVec c 1 [.lit (.loc ptr)] -∗ ▷ freeable c 1 1 -∗
      ▷ mapstoVec x 1 [.lit (.int (-3)), .lit (.int 42)] -∗ ▷ freeable x 1 2 -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
        packedBox cellIntegerPair tid [r] -∗
        (lft_dead G.atomicName α ={⊤}=∗ ▷ ownedCells ptr (cellIntegerPair (GF := GF)).own tid) -∗
        WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗
      WP (Expr.app (cellReplace 2).toExpr [k.toExpr, .lit (.loc c), .lit (.loc x)]) {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.wp_cell_replace_integer_pair α tid c ptr x k post

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
