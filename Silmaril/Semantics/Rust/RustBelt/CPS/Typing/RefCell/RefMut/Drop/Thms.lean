module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefMut.Drop.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefMutDrop

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.BI Iris.OFE Iris.Std Lifetime Packed
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [TypeG GF] [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

/-- A CPS application of the actual drop closure to an owned boxed guard
at a live local lifetime. The continuation receives boxed unit and the
original local lifetime context and pool. -/
theorem wp_refmut_drop_call (α : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (k x : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
      packedBox (refmutType α ty) tid [x] -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
        packedBox packedUnit tid [r] -∗ WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗
      WP (Expr.app refmutDrop.toExpr [k.toExpr, x.toExpr]) {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refmut_drop_call α ty tid k x post

/-- Frozen [`refmut_drop_type`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/refcell/refmut_code.v#L104-149)
(SHA-256 `dddf7af48d590d16f8342a96996135ffed8a1efd31b960755562a13ea16e006c`).
The boxed guard supplies both count-pointer access and the exclusive token.
The closure spends the token during release and frees the original two cells. -/
theorem refmut_drop_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal refmutDrop (refmutDropType ty wf).own :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.refmut_drop_type ty wf

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
