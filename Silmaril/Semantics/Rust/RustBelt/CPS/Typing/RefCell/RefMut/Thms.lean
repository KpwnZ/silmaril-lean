module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefMut.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefMut

/-!
Frozen RefMut ownership, sharing, lifetime shortening and well-formedness at
[`refmut.v:22–76`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/refcell/refmut.v#L22-76)
(SHA-256 `184169beab9a8137126bdc9ca9b3f74a26d43547bb334d499a856c7b14fa1c2e`).
The shared-pointee read is the second read of
[`refmut_code.v:13–53`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/refcell/refmut_code.v#L13-53)
(SHA-256 `dddf7af48d590d16f8342a96996135ffed8a1efd31b960755562a13ea16e006c`).
-/

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.BI Iris.OFE Iris.Std Lifetime Packed
open Operational (Location)
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

theorem refmut_shared_shorten (α : Lft) (ty : PackedType GF) (κ κ' : Lft)
    (tid : NaInvPoolName) (l : Location) :
    ⊢ lft_incl G.atomicName κ' κ -∗ refmutShared α ty κ tid l -∗ refmutShared α ty κ' tid l :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.refmut_shared_shorten α ty κ κ' tid l

variable [ElemG GF (constOF RefCellGhost)]

theorem refmut_own_size (α : Lft) (ty : PackedType GF) :
    OwnershipHasSize (refmutOwnership α ty) 2 :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.refmut_own_size α ty

/-- Register the two pointer cells as a fractional loan and derive the
delayed pointee view from the guard's actual nested borrow and fresh token. -/
theorem refmut_share (α : Lft) (ty : PackedType GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) (q : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (ownedCells l (refmutOwnership α ty) tid) -∗
      lft_tok G.atomicName q κ ={E}=∗ refmutShared α ty κ tid l ∗ lft_tok G.atomicName q κ :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.refmut_share α ty κ tid l q E hE

@[expose] noncomputable def refmutType (α : Lft) (ty : PackedType GF) : PackedType GF :=
  packPointee {
    own := refmutOwnership α ty
    shared := refmutShared α ty
    shared_persistent := fun _ _ _ => inferInstance
    share := refmut_share α ty
    shorten := refmut_shared_shorten α ty
  } 2 (refmut_own_size α ty)

/-- Frozen `refmut_wf` records the guard lifetime and the pointee's
well-formedness and outlives constraints. -/
@[expose] def refmutWf (α : Lft) (ty : PackedType GF) (wf : TyWf ty) : TyWf (refmutType α ty) :=
  ⟨[α], wf.wfE ++ ty_outlives_E wf α⟩

/-- Execute the shared guard's actual non-atomic pointee-pointer load.
Both lifetimes' fractions and the original pool return with the shared pointee. -/
theorem wp_refmut_read_shared (α κ : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (l : Location) (qα qκ : Qp) (F : CoPset) :
    ⊢ lftCtx -∗ (refmutType α ty).shared κ tid l -∗ lft_tok G.atomicName qα α -∗
      lft_tok G.atomicName qκ κ -∗ NonAtomicInvariant.own tid F -∗
      WP (Expr.read .na1 (.lit (.loc l))) {{ v,
        ∃ value : Location, ⌜v = .lit (.loc value)⌝ ∗ ty.shared (lft_intersect α κ) tid value ∗
          lft_tok G.atomicName qα α ∗ lft_tok G.atomicName qκ κ ∗ NonAtomicInvariant.own tid F }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refmut_read_shared α κ ty tid l qα qκ F

/-- Start with an ordinary borrow of the packed guard, introduce its sharing,
and run the real CPS load using the newly registered pointer loan. -/
theorem wp_refmut_share_read (α κ : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (l : Location) (qα qκ : Qp) (F : CoPset) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (ownedCells l (refmutType α ty).own tid) -∗
      lft_tok G.atomicName qα α -∗ lft_tok G.atomicName qκ κ -∗ NonAtomicInvariant.own tid F -∗
      WP (Expr.read .na1 (.lit (.loc l))) {{ v,
        ∃ value : Location, ⌜v = .lit (.loc value)⌝ ∗ ty.shared (lft_intersect α κ) tid value ∗
          lft_tok G.atomicName qα α ∗ lft_tok G.atomicName qκ κ ∗ NonAtomicInvariant.own tid F }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refmut_share_read α κ ty tid l qα qκ F

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
