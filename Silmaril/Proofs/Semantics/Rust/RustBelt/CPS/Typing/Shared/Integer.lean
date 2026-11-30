module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.CopyLayout

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt.Lifetime
open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Iris Iris.BI Iris.Std
open Silmaril.Semantics.Rust.RustBelt.Operational (Location)

variable {GF : BundledGFunctors}
local bi (IProp GF)

instance integerOwnership_persistent (tid : NaInvPoolName) (vs : List Value) :
    Persistent (integerOwnership (GF := GF) tid vs) := by
  unfold integerOwnership
  infer_instance

theorem integer_ownership_has_size : OwnershipHasSize (integerOwnership (GF := GF)) 1 := by
  intro tid vs
  iunfold integerOwnership
  iintro %h
  obtain ⟨_, rfl⟩ := h
  ipureintro
  rfl

variable [G : TypeG GF]

@[expose] def integerCopyLayout : FracturedCopyLayout GF :=
  ⟨1, integerOwnership, integer_ownership_has_size, integerOwnership_persistent⟩

theorem integerShared_persistent (κ : Lft) (tid : NaInvPoolName) (l : Location) :
    Persistent (integerShared (GF := GF) κ tid l) :=
  fracturedShared_persistent integerCopyLayout κ tid l

theorem integer_shr_mono (κ κ' : Lft) (tid : NaInvPoolName) (l : Location) :
    ⊢ lft_incl G.atomicName κ' κ -∗ integerShared κ tid l -∗ integerShared κ' tid l :=
  copy_layout_shr_mono integerCopyLayout κ κ' tid l

theorem integer_share (κ : Lft) (tid : NaInvPoolName) (l : Location) (q : Qp)
    (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (ownedCells l integerOwnership tid) -∗
      lft_tok G.atomicName q κ ={E}=∗ integerShared κ tid l ∗ lft_tok G.atomicName q κ :=
  copy_layout_share integerCopyLayout κ tid l q E hE

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
