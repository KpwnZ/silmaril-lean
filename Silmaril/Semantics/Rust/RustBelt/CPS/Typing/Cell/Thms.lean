module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Traits.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Cell

/-!
Frozen [`cell.v`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/cell.v)
(SHA-256 `9c0abc9598c84a78b5bb6591bc505f31d75c60da595edea9e79d26c97f3169cc`).
-/

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.Std Lifetime Packed Shared
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

/-- Frozen `cell_new_type` (lines 85–94) for any well-formed packed pointee. -/
theorem cell_new_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal cellNew (packedUnaryFunction (cellUnaryParams ty (cellType ty) wf (cellWf ty wf))).own :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.cell_new_type ty wf

/-- Frozen `cell_into_inner_type` (lines 96–106), recovering the same box. -/
theorem cell_into_inner_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal cellIntoInner
      (packedUnaryFunction (cellUnaryParams (cellType ty) ty (cellWf ty wf) wf)).own :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.cell_into_inner_type ty wf

/-- Frozen `cell_send` (lines 76–79). The owning predicate is unchanged. -/
theorem cell_send (ty : PackedType GF) (send : Send ty) : Send (cellType ty) := send

/-- Register a Boolean cell's ownership, share it and write through its exclusive
non-atomic loan. Closing returns the original token and pool, and the actual
registration's death continuation still recovers ownership of the cell. -/
theorem wp_cell_bool_store (κ : Lft) (tid : NaInvPoolName) (l : Location) (q : Qp)
    (E F : CoPset) (hE : ↑lftN ⊆ E) (hNE : ↑(shrCellN l) ⊆ E) (hNF : ↑(shrCellN l) ⊆ F) :
    ⊢ lftCtx -∗ ▷ ownedCells l (boolPacked (GF := GF)).own tid -∗
      lft_tok G.atomicName q κ -∗ NonAtomicInvariant.own tid F -∗
        WP (Expr.write .na1 (.lit (.loc l)) (.lit (.int 1))) @ E {{ v,
          ⌜v = .lit .poison⌝ ∗ lft_tok G.atomicName q κ ∗ NonAtomicInvariant.own tid F ∗
          (lft_dead G.atomicName κ ={E}=∗ ▷ ownedCells l (boolPacked (GF := GF)).own tid) }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.wp_cell_bool_store κ tid l q E F hE hNE hNF

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
