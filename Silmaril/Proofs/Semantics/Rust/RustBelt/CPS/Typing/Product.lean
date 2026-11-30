module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Heap.Thms
import Silmaril.Semantics.Rust.RustBelt.Lifetime.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.Shared CPS.Typing.Shared.UniqueRef
open Iris Iris.BI Iris.Std Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

theorem split_prod_mt (left right : PackedType GF) (tid : NaInvPoolName) (q : Qp) (l : Location) :
    copyCellsAt (product2Ownership left right) l q tid ⊣⊢
      copyCellsAt left.own l q tid ∗ copyCellsAt right.own (l.shift left.size) q tid := by
  constructor <;> iunfold copyCellsAt
  · iintro ⟨%vs, Hcells, Hown⟩
    iunfold product2Ownership at Hown
    icases Hown with ⟨%xs, %ys, %concat, Hleft, Hright⟩
    subst vs
    have sized : left.own tid xs ⊢ ⌜xs.length = left.size⌝ := left.property.2.1 tid xs
    ihave %size := sized $$ Hleft
    icases (mapstoVec_append l q xs ys).mp $$ Hcells with ⟨Hxs, Hys⟩
    isimp only [size] at Hys
    isplitl [Hxs Hleft]
    · iexists xs
      iframe Hxs Hleft
    · iexists ys
      iframe Hys Hright
  · iintro ⟨⟨%xs, Hxs, Hleft⟩, ⟨%ys, Hys, Hright⟩⟩
    have sized : left.own tid xs ⊢ ⌜xs.length = left.size⌝ := left.property.2.1 tid xs
    ihave %size := sized $$ Hleft
    iexists (xs ++ ys)
    isplitl [Hxs Hys]
    · iapply (mapstoVec_append l q xs ys).mpr
      isimp only [size]
      iframe Hxs Hys
    · iunfold product2Ownership
      iexists xs, ys
      iframe Hleft Hright
      ipureintro
      rfl

theorem product2_size (left right : PackedType GF) :
    OwnershipHasSize (product2Ownership left right) (left.size + right.size) := by
  intro tid vs
  iunfold product2Ownership
  iintro ⟨%xs, %ys, %concat, Hleft, Hright⟩
  have sizedLeft : left.own tid xs ⊢ ⌜xs.length = left.size⌝ := left.property.2.1 tid xs
  have sizedRight : right.own tid ys ⊢ ⌜ys.length = right.size⌝ := right.property.2.1 tid ys
  ihave %lenLeft := sizedLeft $$ Hleft
  ihave %lenRight := sizedRight $$ Hright
  ipureintro
  rw [concat, List.length_append, lenLeft, lenRight]

theorem product2_persistent (left right : PackedType GF) (κ : Lft) (tid : NaInvPoolName) (l : Location) :
    Persistent (product2Shared left right κ tid l) := by
  letI : Persistent (left.shared κ tid l) := left.property.1 κ tid l
  letI : Persistent (right.shared κ tid (l.shift left.size)) := right.property.1 κ tid (l.shift left.size)
  unfold product2Shared
  infer_instance

theorem bor_product2_split (left right : PackedType GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (ownedCells l (product2Ownership left right) tid) ={E}=∗
      bor G.atomicName G.intersectionName κ (ownedCells l left.own tid) ∗
      bor G.atomicName G.intersectionName κ (ownedCells (l.shift left.size) right.own tid) := by
  let P := ownedCells l (product2Ownership left right) tid
  let Q₁ := ownedCells l left.own tid
  let Q₂ := ownedCells (l.shift left.size) right.own tid
  have split : P ⊣⊢ Q₁ ∗ Q₂ := split_prod_mt left right tid 1 l
  iintro #HLft Hbor
  ihave Hparts := bor_iff κ P iprop(Q₁ ∗ Q₂) $$ [] Hbor
  · inext
    iintro !>
    isplit
    · iintro H
      iapply split.mp $$ H
    · iintro H
      iapply split.mpr $$ H
  iunfold lftCtx at HLft
  iapply bor_sep G.atomicName G.intersectionName κ Q₁ Q₂ E hE $$ HLft Hparts

theorem bor_product2_merge (left right : PackedType GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (ownedCells l left.own tid) -∗
      bor G.atomicName G.intersectionName κ (ownedCells (l.shift left.size) right.own tid) ={E}=∗
      bor G.atomicName G.intersectionName κ (ownedCells l (product2Ownership left right) tid) := by
  let P := ownedCells l (product2Ownership left right) tid
  let Q₁ := ownedCells l left.own tid
  let Q₂ := ownedCells (l.shift left.size) right.own tid
  have split : P ⊣⊢ Q₁ ∗ Q₂ := split_prod_mt left right tid 1 l
  iintro #HLft Hleft Hright
  iunfold lftCtx at HLft
  imod bor_combine G.atomicName G.intersectionName κ Q₁ Q₂ E hE $$ HLft Hleft Hright with Hparts
  imodintro
  iapply bor_iff κ iprop(Q₁ ∗ Q₂) P $$ [] Hparts
  inext
  iintro !>
  isplit
  · iintro H
    iapply split.mpr $$ H
  · iintro H
    iapply split.mp $$ H

theorem product2_share (left right : PackedType GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) (q : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (ownedCells l (product2Ownership left right) tid) -∗
      lft_tok G.atomicName q κ ={E}=∗ product2Shared left right κ tid l ∗ lft_tok G.atomicName q κ := by
  iintro #HLft Hbor Htok
  imod bor_product2_split left right κ tid l E hE $$ HLft Hbor with ⟨Hleft, Hright⟩
  have share (ty : PackedType GF) (place : Location) :
      ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (ownedCells place ty.own tid) -∗
        lft_tok G.atomicName q κ ={E}=∗ ty.shared κ tid place ∗ lft_tok G.atomicName q κ :=
    ty.property.2.2.1 E κ place tid q hE
  imod share left l $$ HLft Hleft Htok with ⟨Hleft, Htok⟩
  imod share right (l.shift left.size) $$ HLft Hright Htok with ⟨Hright, Htok⟩
  imodintro
  iunfold product2Shared
  iframe Hleft Hright Htok

theorem product2_shorten (left right : PackedType GF) (κ κ' : Lft) (tid : NaInvPoolName)
    (l : Location) : ⊢ lft_incl G.atomicName κ' κ -∗
      product2Shared left right κ tid l -∗ product2Shared left right κ' tid l := by
  iunfold product2Shared
  iintro #Hincl ⟨Hleft, Hright⟩
  have shorten (ty : PackedType GF) (place : Location) :
      ⊢ lft_incl G.atomicName κ' κ -∗ ty.shared κ tid place -∗ ty.shared κ' tid place :=
    ty.property.2.2.2 κ κ' tid place
  isplitl [Hleft]
  · iapply shorten left l $$ Hincl Hleft
  · iapply shorten right (l.shift left.size) $$ Hincl Hright

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed
