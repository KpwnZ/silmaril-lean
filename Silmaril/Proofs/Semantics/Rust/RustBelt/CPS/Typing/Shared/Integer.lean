module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.Fractured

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

attribute [local instance] fracturedBorrow_persistent

theorem integerShared_persistent (κ : Lft) (tid : NaInvPoolName) (l : Location) :
    Persistent (integerShared (GF := GF) κ tid l) := by
  unfold integerShared
  infer_instance

theorem integer_shr_mono (κ κ' : Lft) (tid : NaInvPoolName) (l : Location) :
    ⊢ lft_incl G.atomicName κ' κ -∗ integerShared κ tid l -∗ integerShared κ' tid l := by
  iunfold integerShared
  iintro #Hincl ⟨%vs, Hfrac, Hown⟩
  iexists vs
  iframe Hown
  iapply frac_bor_shorten κ' κ (fun q => mapstoVec l q vs) $$ Hincl Hfrac

theorem integer_share (κ : Lft) (tid : NaInvPoolName) (l : Location) (q : Qp)
    (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (ownedCells l integerOwnership tid) -∗
      lft_tok G.atomicName q κ ={E}=∗ integerShared κ tid l ∗ lft_tok G.atomicName q κ := by
  iintro #HLft Hbor Htok
  ihave #Hctx := HLft
  iunfold lftCtx at Hctx
  imod bor_acc_cons G.atomicName G.intersectionName κ (ownedCells l integerOwnership tid) q E hE $$
    Hctx Hbor Htok with ⟨HP, Hclose⟩
  iunfold ownedCells at HP
  icases HP with ⟨%vs, Hcells, Hown⟩
  ihave #Hown := Hown
  -- The same delayed integer ownership restores the original payload
  -- on death and remains available in the shared interpretation.
  ihave Hrestore : iprop(▷ (▷ mapstoVec l 1 vs ={∅}=∗ ▷ ownedCells l integerOwnership tid)) $$ []
  · inext
    iintro Hcells
    imodintro
    inext
    iunfold ownedCells
    iexists vs
    iframe Hcells Hown
  imod Hclose $$ %(mapstoVec l 1 vs) Hrestore Hcells with ⟨Hbor, Htok⟩
  imod bor_fracture_tok κ (fun r => mapstoVec l r vs) q E hE $$ HLft Hbor Htok with
    ⟨Hfrac, Htok⟩
  imodintro
  iframe Htok
  iunfold integerShared
  iexists vs
  iframe Hfrac Hown

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
