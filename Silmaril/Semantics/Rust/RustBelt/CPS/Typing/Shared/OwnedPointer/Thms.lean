module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Thms

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer

open Iris Iris.Std Iris.BI Lifetime Packed
open Borrow (ownPtrOwnership)
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

/-- Frozen [`bor_later_tok`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/lifetime.v#L113-120).
Replace the registered delayed payload across one step and return the same token. -/
theorem bor_later_tok (κ : Lft) (P : IProp GF) (q : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ iprop(▷ P) -∗ lft_tok G.atomicName q κ
      ={E}[E]▷=∗ bor G.atomicName G.intersectionName κ P ∗ lft_tok G.atomicName q κ :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.bor_later_tok κ P q E hE

/-- Frozen [`delay_sharing_later`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/util.v#L28-48).
Use the registered stored index and the pointee's sharing law to memoize sharing
in the sharing namespace. Access restores that namespace and the exact token. -/
theorem delay_sharing_later (ty : PackedType GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ iprop(▷ ownedCells l ty.own tid)
      ={E}=∗ delayedSharing ty.toPointee κ tid l :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.delay_sharing_later ty κ tid l E hE

theorem own_ptr_has_size (n size : Nat) (own : Ownership GF) :
    OwnershipHasSize (ownPtrOwnership n size own) 1 :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.own_ptr_has_size n size own

instance ownPtrShared_persistent (ty : PackedType GF) (κ : Lft) (tid : NaInvPoolName) (l : Location) :
    Persistent (ownPtrShared ty κ tid l) := by
  unfold ownPtrShared delayedSharing
  infer_instance

/-- Sharing introduction for frozen
[`own_ptr`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/own.v#L49-88),
with the original lifetime fraction and caller mask. -/
theorem share_own_ptr (n : Nat) (ty : PackedType GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) (q : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ
      (ownedCells l (ownPtrOwnership n ty.size ty.own) tid) -∗
      lft_tok G.atomicName q κ ={E}=∗ ownPtrShared ty κ tid l ∗ lft_tok G.atomicName q κ :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.share_own_ptr n ty κ tid l q E hE

theorem own_ptr_shared_shorten (ty : PackedType GF) (κ κ' : Lft) (tid : NaInvPoolName) (l : Location) :
    ⊢ lft_incl G.atomicName κ' κ -∗ ownPtrShared ty κ tid l -∗ ownPtrShared ty κ' tid l :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.own_ptr_shared_shorten ty κ κ' tid l

/-- The size-one packed owning pointer with the original freeability and
the checked sharing laws. -/
noncomputable def packedOwnPtr (n : Nat) (ty : PackedType GF) : PackedType GF :=
  packPointee
    { own := ownPtrOwnership n ty.size ty.own
      shared := ownPtrShared ty
      shared_persistent := ownPtrShared_persistent ty
      share := share_own_ptr n ty
      shorten := own_ptr_shared_shorten ty }
    1 (own_ptr_has_size n ty.size ty.own)

/-- Frozen `box ty := own_ptr (ty_size ty) ty`. -/
noncomputable def packedBox (ty : PackedType GF) : PackedType GF := packedOwnPtr ty.size ty

@[simp] theorem packedBox_own (ty : PackedType GF) :
    (packedBox ty).own = boxOwnership ty.size ty.own :=
  Borrow.own_ptr_box ty.size ty.own

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer
