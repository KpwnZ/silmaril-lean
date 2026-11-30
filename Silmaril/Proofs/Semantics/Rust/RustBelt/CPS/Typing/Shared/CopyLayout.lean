module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.FracAccess
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.Fractured
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Heap.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt.Lifetime
open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.Operational (Location)
open Iris Iris.BI Iris.ProgramLogic Iris.Std

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)
attribute [local instance] fracturedBorrow_persistent

theorem fracturedShared_persistent (layout : FracturedCopyLayout GF) (κ : Lft)
    (tid : NaInvPoolName) (l : Location) :
    Persistent (fracturedShared layout.own κ tid l) := by
  letI (vs : List Value) := layout.own_copy tid vs
  unfold fracturedShared
  infer_instance

theorem copy_layout_shr_mono (layout : FracturedCopyLayout GF) (κ κ' : Lft)
    (tid : NaInvPoolName) (l : Location) :
    ⊢ lft_incl G.atomicName κ' κ -∗ fracturedShared layout.own κ tid l -∗
      fracturedShared layout.own κ' tid l := by
  iunfold fracturedShared
  iintro #Hincl ⟨%vs, Hfrac, Hown⟩
  iexists vs
  iframe Hown
  iapply frac_bor_shorten κ' κ (fun q => mapstoVec l q vs) $$ Hincl Hfrac

theorem copy_layout_share (layout : FracturedCopyLayout GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) (q : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (ownedCells l layout.own tid) -∗
      lft_tok G.atomicName q κ ={E}=∗ fracturedShared layout.own κ tid l ∗ lft_tok G.atomicName q κ := by
  iintro #HLft Hbor Htok
  ihave #Hctx := HLft
  iunfold lftCtx at Hctx
  imod bor_acc_cons G.atomicName G.intersectionName κ (ownedCells l layout.own tid) q E hE $$
    Hctx Hbor Htok with ⟨HP, Hclose⟩
  iunfold ownedCells at HP
  icases HP with ⟨%vs, Hcells, Hown⟩
  letI : Persistent (layout.own tid vs) := layout.own_copy tid vs
  ihave #Hown := Hown
  -- The same delayed value ownership restores the original payload
  -- on death and remains available in the shared interpretation.
  ihave Hrestore : iprop(▷ (▷ mapstoVec l 1 vs ={∅}=∗ ▷ ownedCells l layout.own tid)) $$ []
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
  iunfold fracturedShared
  iexists vs
  iframe Hfrac Hown

theorem shrCopyOwnership_persistent (layout : FracturedCopyLayout GF) (κ : Lft)
    (tid : NaInvPoolName) (vs : List Value) : Persistent (shrCopyOwnership κ layout.own tid vs) := by
  letI (l : Location) := fracturedShared_persistent layout κ tid l
  unfold shrCopyOwnership
  split <;> infer_instance

theorem shr_copy_ownership_has_size (own : Ownership GF) (κ : Lft) :
    OwnershipHasSize (shrCopyOwnership κ own) 1 := by
  intro tid vs
  unfold shrCopyOwnership
  split
  · iintro _
    ipureintro
    rfl
  · iintro ⟨⟩

private theorem shrLocsE_succ (l : Location) (n : Nat) : shrLocsE l n ⊆ shrLocsE l (n + 1) := by
  induction n generalizing l with
  | zero => exact LawfulSet.empty_subset
  | succ n ih =>
    intro i hi
    rw [shrLocsE, LawfulSet.mem_union] at hi ⊢
    exact hi.imp id (ih (l.shift 1) i)

theorem copy_layout_shr_acc (layout : FracturedCopyLayout GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) (q : Qp) (E F : CoPset) (hE : ↑lftN ∪ ↑shrN ⊆ E)
    (hF : shrLocsE l (layout.size + 1) ⊆ F) :
    ⊢ lftCtx -∗ fracturedShared layout.own κ tid l -∗ NonAtomicInvariant.own tid F -∗
      lft_tok G.atomicName q κ ={E}=∗
        ∃ r : Qp, NonAtomicInvariant.own tid (F \ shrLocsE l layout.size) ∗
          (▷ copyCellsAt layout.own l r tid) ∗
          (NonAtomicInvariant.own tid (F \ shrLocsE l layout.size) -∗
            (▷ copyCellsAt layout.own l r tid) ={E}=∗ NonAtomicInvariant.own tid F ∗
              lft_tok G.atomicName q κ) := by
  iunfold fracturedShared
  iintro #HLft ⟨%vs, Hfrac, Hown⟩ Hpool Htok
  letI : Persistent (layout.own tid vs) := layout.own_copy tid vs
  ihave #Hown := Hown
  have covered := LawfulSet.subset_trans (shrLocsE_succ l layout.size) hF
  have splitPool := NonAtomicInvariant.own_union (GF := GF) (p := tid)
    (E1 := shrLocsE l layout.size) (E2 := F \ shrLocsE l layout.size)
    LawfulSet.disjoint_diff_right
  rw [LawfulSet.subset_union_diff covered] at splitPool
  icases splitPool.mp $$ Hpool with ⟨HreservedPool, Hpool⟩
  have hLft : ↑lftN ⊆ E := LawfulSet.subset_trans LawfulSet.union_subset_left hE
  letI : Fractional (fun r => mapstoVec (GF := GF) l r vs) := mapstoVec_fractional l vs
  imod frac_bor_acc κ (fun r => mapstoVec l r vs) q E hLft $$ HLft Hfrac Htok with
    ⟨%r, Hcells, Hclose⟩
  have halves := (mapstoVec_fractional (GF := GF) l vs).fractional r.half r.half
  rw [Qp.half_add_half] at halves
  have split := (later_mono halves.mp).trans later_sep.mp
  icases split $$ Hcells with ⟨Hloan, Hreserve⟩
  imodintro
  iexists r.half
  iframe Hpool
  isplitl [Hloan]
  · inext
    iunfold copyCellsAt
    iexists vs
    iframe Hloan Hown
  iintro Hpool Hloan
  iunfold copyCellsAt at Hloan
  icases Hloan with ⟨%ws, Hloan, Hown'⟩
  ihave Hlen : iprop(▷ ⌜vs.length = ws.length⌝) $$ [Hown']
  · inext
    ihave %left := layout.own_size tid vs $$ Hown
    ihave %right := layout.own_size tid ws $$ Hown'
    ipureintro
    exact left.trans right.symm
  imod Hlen with %len
  ihave Hpool := splitPool.mpr $$ [$HreservedPool $Hpool]
  iframe Hpool
  iapply Hclose
  inext
  have combine := (mapstoVec_op (GF := GF) l r.half r.half len).mp.trans and_elim_r
  rw [Qp.half_add_half] at combine
  iapply combine
  iframe Hreserve Hloan

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
