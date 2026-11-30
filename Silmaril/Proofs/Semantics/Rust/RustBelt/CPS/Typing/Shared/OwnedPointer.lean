module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Fracture.Thms
import Silmaril.Semantics.Rust.RustBelt.Lifetime.IndexedAccess

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Borrow CPS.Typing.Packed CPS.Typing.Shared CPS.Typing.Shared.OwnedPointer
open Iris Iris.Std Iris.BI Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

theorem bor_later_tok (κ : Lft) (P : IProp GF) (q : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ iprop(▷ P) -∗ lft_tok G.atomicName q κ
      ={E}[E]▷=∗ bor G.atomicName G.intersectionName κ P ∗ lft_tok G.atomicName q κ := by
  iintro HLft Hbor Htok
  iunfold lftCtx at HLft
  imod bor_acc_cons G.atomicName G.intersectionName κ iprop(▷ P) q E hE $$
    HLft Hbor Htok with ⟨HP, Hclose⟩
  imodintro
  inext
  iapply Hclose $$ %P [] HP
  inext
  iintro HP
  imodintro
  iapply later_intro $$ HP

private theorem lifetime_after_sharing_mask {F : CoPset}
    (hF : (↑shrN ∪ ↑lftN : CoPset) ⊆ F) : (↑lftN : CoPset) ⊆ F \ ↑shrN := by
  have disjoint : (↑lftN : CoPset) ## ↑lrustN :=
    ndot_ne_disjoint nroot (show "lft" ≠ "lrust" by decide)
  intro p hp
  refine LawfulSet.mem_diff.mpr ⟨hF p (LawfulSet.mem_union.mpr (Or.inr hp)), ?_⟩
  intro hs
  exact disjoint p ⟨hp, nclose_subseteq lrustN "shr" p hs⟩

theorem delay_sharing_later (ty : PackedType GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) (E : CoPset) (_hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ iprop(▷ ownedCells l ty.own tid)
      ={E}=∗ delayedSharing ty.toPointee κ tid l := by
  let P := ownedCells l ty.own tid
  iintro #HLft Hbor
  icases (bor_unfold_idx G.atomicName G.intersectionName κ iprop(▷ P)).mp $$ Hbor with
    ⟨%backing, %i, #Hdesc, Hi⟩
  imod inv_alloc shrN E
    (iprop(indexed_borrow_own G.intersectionName backing i 1 .stored ∨ ty.shared κ tid l)) $$
    [Hi] with #Hinv
  · inext
    ileft
    iexact Hi
  imodintro
  have shared : ty.toPointee.shared = ty.shared := rfl
  simp only [delayedSharing, shared]
  iintro !> %F %q %hF Htok
  have hShr : (↑shrN : CoPset) ⊆ F := LawfulSet.subset_trans LawfulSet.union_subset_left hF
  have hLft := lifetime_after_sharing_mask hF
  imod inv_acc hShr $$ Hinv with ⟨Hstate, Hclose⟩
  icases Hstate with (>Hi | #Hshared)
  · ihave Hbor := (bor_unfold_idx G.atomicName G.intersectionName κ iprop(▷ P)).mpr $$ [Hi]
    · iexists backing, i
      iframe Hdesc Hi
    imod bor_later_tok κ P q (F \ ↑shrN) hLft $$ HLft Hbor Htok with Hnext
    imodintro
    inext
    imod Hnext with ⟨Hbor, Htok⟩
    imod share ty κ tid l q (F \ ↑shrN) hLft $$ HLft Hbor Htok with ⟨#Hshared, Htok⟩
    imod Hclose $$ [] with _
    · inext
      iright
      iexact Hshared
    imodintro
    iframe Hshared Htok
  · imodintro
    inext
    imod Hclose $$ [] with _
    · inext
      iright
      iexact Hshared
    imodintro
    iframe Hshared Htok

theorem own_ptr_has_size (n size : Nat) (own : Ownership GF) :
    OwnershipHasSize (ownPtrOwnership n size own) 1 := by
  intro tid vs
  unfold ownPtrOwnership
  split
  · exact pure_intro rfl
  · exact false_elim

private theorem invalid_own_ptr_vector (n size : Nat) (own : Ownership GF) (tid : NaInvPoolName)
    (vs : List Value) (bad : ¬ ∃ l : Location, vs = [.lit (.loc l)]) :
    ownPtrOwnership n size own tid vs = iprop(False) := by
  unfold ownPtrOwnership
  split
  · exact (bad ⟨_, rfl⟩).elim
  · rfl

theorem share_own_ptr (n : Nat) (ty : PackedType GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) (q : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ
      (ownedCells l (ownPtrOwnership n ty.size ty.own) tid) -∗
      lft_tok G.atomicName q κ ={E}=∗ ownPtrShared ty κ tid l ∗ lft_tok G.atomicName q κ := by
  iintro #HLft Hbor Htok
  ihave #Hctx := HLft
  iunfold lftCtx at Hctx
  let own := ownPtrOwnership n ty.size ty.own
  have payload : ownedCells l (ownPtrOwnership n ty.size ty.own) tid =
      iprop(∃ vs, mapstoVec l 1 vs ∗ own tid vs) := rfl
  isimp only [payload] at Hbor
  imod bor_exists G.atomicName G.intersectionName κ
    (fun vs => iprop(mapstoVec l 1 vs ∗ own tid vs)) E hE $$ Hctx Hbor with ⟨%vs, Hbor⟩
  imod bor_sep G.atomicName G.intersectionName κ (mapstoVec l 1 vs) (own tid vs) E hE $$
    Hctx Hbor with ⟨Hcells, Hown⟩
  by_cases good : ∃ inner : Location, vs = [.lit (.loc inner)]
  · obtain ⟨inner, rfl⟩ := good
    have innerOwn : own tid [.lit (.loc inner)] =
        iprop(▷ ownedCells inner ty.own tid ∗ ▷ freeableSize n ty.size inner) := rfl
    isimp only [innerOwn] at Hown
    imod bor_sep G.atomicName G.intersectionName κ iprop(▷ ownedCells inner ty.own tid)
      iprop(▷ freeableSize n ty.size inner) E hE $$ Hctx Hown with ⟨Hinner, _⟩
    imod bor_fracture κ (fun r => mapstoVec l r [.lit (.loc inner)]) E hE $$ HLft Hcells with Hcells
    imod delay_sharing_later ty κ tid inner E hE $$ HLft Hinner with Hdelayed
    imodintro
    iframe Htok
    iunfold ownPtrShared
    iexists inner
    iframe Hcells Hdelayed
  · have bad := invalid_own_ptr_vector n ty.size ty.own tid vs good
    isimp only [own, bad] at Hown
    imod bor_persistent_tok G.atomicName G.intersectionName κ iprop(False) q E hE $$
      Hctx Hown Htok with ⟨Hbad, _⟩
    imod Hbad with ⟨⟩

theorem own_ptr_shared_shorten (ty : PackedType GF) (κ κ' : Lft) (tid : NaInvPoolName) (l : Location) :
    ⊢ lft_incl G.atomicName κ' κ -∗ ownPtrShared ty κ tid l -∗ ownPtrShared ty κ' tid l := by
  unfold ownPtrShared
  iintro #Hincl ⟨%inner, Hcells, Hdelayed⟩
  iexists inner
  isplitl [Hcells]
  · iapply frac_bor_shorten κ' κ (fun q => mapstoVec l q [.lit (.loc inner)]) $$ Hincl Hcells
  · iunfold delayedSharing at Hdelayed
    iunfold delayedSharing
    have shared : ty.toPointee.shared = ty.shared := rfl
    isimp only [shared] at Hdelayed
    isimp only [shared]
    ihave #Haccess := Hdelayed
    iintro !> %F %q %hF Htok
    have mask : (↑lftN : CoPset) ⊆ F := LawfulSet.subset_trans LawfulSet.union_subset_right hF
    imod lft_incl_acc G.atomicName κ' κ q F mask $$ Hincl Htok with ⟨%r, Htok, Hclose⟩
    imod Haccess $$ %F %r %hF Htok with Hstep
    imodintro
    inext
    imod Hstep with ⟨Hshared, Htok⟩
    imod Hclose $$ Htok with Htok
    imodintro
    iframe Htok
    iapply shared_shorten ty κ κ' tid inner $$ Hincl Hshared

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer
