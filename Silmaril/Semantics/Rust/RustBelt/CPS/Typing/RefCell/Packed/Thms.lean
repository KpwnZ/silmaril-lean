module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Packed.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Packed

/-!
Frozen RefCell packing, well-formedness and conditional Send at
[`refcell.v:100–160,199–201`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/refcell/refcell.v#L100-160)
(SHA-256 `b1e7d43e1b62b07b77b1368ba9f149918a85eece293b64efaf009eef6824cc2a`).
The accessor follows the token and pool loans in
[`refcell_code.v:256–259,278–279,291–293`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/refcell/refcell_code.v#L251-303)
(SHA-256 `5417678cc9c758527a954bbfe45c5beb694543fd4cd5b7adbee452ff93d08e60`).
-/

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.BI Iris.OFE Iris.ProgramLogic Iris.Std Lifetime Packed
open Operational (Location)
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

theorem refcell_own_size (ty : PackedType GF) :
    OwnershipHasSize (refcellOwnership ty) (ty.size + 1) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.refcell_own_size ty

/-- Split or reconstruct the contiguous count-plus-payload ownership. -/
theorem refcell_cells (ty : PackedType GF) (tid : NaInvPoolName) (l : Location) :
    ownedCells l (refcellOwnership ty) tid ⊣⊢
      iprop(refcellCountAt (GF := GF) l ∗ ownedCells (l.shift 1) ty.own tid) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.refcell_cells ty tid l

variable [ElemG GF (constOF RefCellGhost)]

/-- Register the count invariant while preserving the backing payload borrow
and returning the caller's exact lifetime fraction at the same mask. -/
theorem refcell_share (ty : PackedType GF) (κ : Lft) (tid : NaInvPoolName) (l : Location)
    (q : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (ownedCells l (refcellOwnership ty) tid) -∗
      lft_tok G.atomicName q κ ={E}=∗ refcellShared ty κ tid l ∗ lft_tok G.atomicName q κ :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.refcell_share ty κ tid l q E hE

theorem refcell_shorten (ty : PackedType GF) (κ κ' : Lft) (tid : NaInvPoolName) (l : Location) :
    ⊢ lft_incl G.atomicName κ' κ -∗ refcellShared ty κ tid l -∗ refcellShared ty κ' tid l :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.refcell_shorten ty κ κ' tid l

/-- The four frozen packed laws, with sharing at the original thread index. -/
@[expose] noncomputable def refcellType (ty : PackedType GF) : PackedType GF :=
  packPointee {
    own := refcellOwnership ty
    shared := refcellShared ty
    shared_persistent := fun _ _ _ => inferInstance
    share := refcell_share ty
    shorten := refcell_shorten ty
  } (ty.size + 1) (refcell_own_size ty)

/-- Frozen `refcell_wf` inherits the pointee's lifetime and external contexts. -/
def refcellWf (ty : PackedType GF) (wf : TyWf ty) : TyWf (refcellType ty) :=
  ⟨wf.lfts, wf.wfE⟩

/-- Frozen `refcell_send` transports only the owned count-plus-payload vector. -/
theorem refcell_send (ty : PackedType GF) (send : Send ty) : Send (refcellType ty) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.refcell_send_ownership ty send

/-- Open the backing invariant from a packed shared view. The close wand
returns the input token and pool at the input mask using the same invariant. -/
theorem refcell_shared_acc (ty : PackedType GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) (q : Qp) (E F : CoPset) (hE : ↑lftN ⊆ E)
    (hNE : ↑refcellInvN ⊆ E) (hNF : ↑refcellInvN ⊆ F) :
    ⊢ lftCtx -∗ (refcellType ty).shared κ tid l -∗ lft_tok G.atomicName q κ -∗
      NonAtomicInvariant.own tid F ={E}=∗
      ∃ (β : Lft) (γ : GName), lft_incl G.atomicName κ β ∗
        naBorrow β tid refcellInvN (refcellInvariant tid l γ β ty) ∗
        ▷ refcellInvariant tid l γ β ty ∗ NonAtomicInvariant.own tid (F \ ↑refcellInvN) ∗
        (▷ refcellInvariant tid l γ β ty -∗ NonAtomicInvariant.own tid (F \ ↑refcellInvN) ={E}=∗
          lft_tok G.atomicName q κ ∗ NonAtomicInvariant.own tid F) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.refcell_shared_acc ty κ tid l q E F hE hNE hNF

/-- The real acquisition branch builds the owned two-pointer RefMut guard.
The busy branch restores the observed count state. Both return the caller's
lifetime fraction and pool. -/
theorem wp_refcell_acquire_shared (ty : PackedType GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) (q : Qp) (F : CoPset) (hF : ↑refcellInvN ⊆ F)
    (success busy : Expr) (successClosed : success.Closed []) (busyClosed : busy.Closed [])
    (post : Value → IProp GF) :
    ⊢ lftCtx -∗ (refcellType ty).shared κ tid l -∗ lft_tok G.atomicName q κ -∗
      NonAtomicInvariant.own tid F -∗
      (refmutOwnership κ ty tid [.lit (.loc (l.shift 1)), .lit (.loc l)] -∗
        lft_tok G.atomicName q κ -∗ NonAtomicInvariant.own tid F -∗ WP success {{ post }}) -∗
      (lft_tok G.atomicName q κ -∗ NonAtomicInvariant.own tid F -∗ WP busy {{ post }}) -∗
      WP (acquireCountThen l success busy) {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refcell_acquire_shared
    ty κ tid l q F hF success busy successClosed busyClosed post

/-- From a borrow of the packed layout, check the acquisition and conditional
release code, returning the shared view and exact caller resources. -/
theorem wp_refcell_acquire_release (ty : PackedType GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) (q : Qp) (F : CoPset) (hF : ↑refcellInvN ⊆ F) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (ownedCells l (refcellType ty).own tid) -∗
      lft_tok G.atomicName q κ -∗ NonAtomicInvariant.own tid F -∗
      WP (refcellAcquireRelease l) {{ v, ⌜v = .lit (.int 0) ∨ v = .lit (.int 1)⌝ ∗
        (refcellType ty).shared κ tid l ∗ lft_tok G.atomicName q κ ∗ NonAtomicInvariant.own tid F }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refcell_acquire_release ty κ tid l q F hF

/-- Start from physical count and Boolean cells. Register the packed owning borrow
and check the real count code with its success and busy continuations. -/
theorem wp_refcell_bool_acquire_release (κ : Lft) (tid : NaInvPoolName) (l : Location) (z : Int)
    (bound : -1 ≤ z) (q : Qp) (F : CoPset) (hF : ↑refcellInvN ⊆ F) :
    ⊢ lftCtx -∗ ▷ mapstoVec l 1 [.lit (.int z), .lit (.int 0)] -∗
      lft_tok G.atomicName q κ -∗ NonAtomicInvariant.own tid F -∗
      WP (refcellAcquireRelease l) {{ v, ⌜v = .lit (.int 0) ∨ v = .lit (.int 1)⌝ ∗
        (refcellType boolPacked).shared κ tid l ∗ lft_tok G.atomicName q κ ∗ NonAtomicInvariant.own tid F }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refcell_bool_acquire_release
    κ tid l z bound q F hF

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
