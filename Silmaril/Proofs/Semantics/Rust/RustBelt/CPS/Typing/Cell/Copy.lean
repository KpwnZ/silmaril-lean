module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Copy.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.Shared
open Operational (Location)
open Iris Iris.BI Iris.Std Lifetime

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

theorem packed_copy_of_layout (layout : FracturedCopyLayout GF) :
    PackedCopy (packPointee (copyLayoutSharing layout) layout.size layout.own_size) :=
  ⟨layout.own_copy, copy_layout_shr_acc layout⟩

private theorem cell_copy_access (ty : PackedType GF) (copy : OwnershipCopy ty.own)
    (κ : Lft) (tid : NaInvPoolName) (l : Location) (q : Qp) (E F : CoPset)
    (hE : ↑lftN ∪ ↑shrN ⊆ E) (hF : shrLocsE l (ty.size + 1) ⊆ F) :
    ⊢ lftCtx -∗ naBorrow κ tid (shrCellN l) (ownedCells l ty.own tid) -∗
      NonAtomicInvariant.own tid F -∗ lft_tok G.atomicName q κ ={E}=∗
        ∃ r : Qp, NonAtomicInvariant.own tid (F \ shrLocsE l ty.size) ∗
          (▷ copyCellsAt ty.own l r tid) ∗
          (NonAtomicInvariant.own tid (F \ shrLocsE l ty.size) -∗
            (▷ copyCellsAt ty.own l r tid) ={E}=∗
              NonAtomicInvariant.own tid F ∗ lft_tok G.atomicName q κ) := by
  have hLft : ↑lftN ⊆ E := LawfulSet.subset_trans LawfulSet.union_subset_left hE
  have hShr : ↑shrN ⊆ E := LawfulSet.subset_trans LawfulSet.union_subset_right hE
  have hNamespace : ↑(shrCellN l) ⊆ E := LawfulSet.subset_trans (nclose_subseteq _ _) hShr
  have hPool : ↑(shrCellN l) ⊆ F := LawfulSet.subset_trans LawfulSet.union_subset_left hF
  let P := ownedCells l ty.own tid
  iintro #HLft #Hshr Hpool Htok
  imod na_bor_acc κ tid (shrCellN l) P q E F hLft hNamespace hPool $$
    HLft Hshr Htok Hpool with ⟨HP, Hpool, Hclose⟩
  have same : P = copyCellsAt ty.own l 1 tid := rfl
  by_cases empty : ty.size = 0
  · have pool : F \ shrLocsE l ty.size = F := by rw [empty, shrLocsE, LawfulSet.diff_empty]
    isimp only [pool]
    iunfold P, ownedCells at HP
    icases HP with ⟨%vs, Hcells, Hown⟩
    icases persistent_entails_right (later_mono (owned_size ty tid vs)) $$ Hown with ⟨Hsize, Hown⟩
    imod Hsize with %len
    have nil : vs = [] := List.length_eq_zero_iff.mp (len.trans empty)
    subst vs
    letI := copy tid []
    ihave #Hown := Hown
    imod Hclose $$ [Hcells] Hpool with ⟨Htok, Hpool⟩
    · inext
      iunfold P, ownedCells
      iexists []
      iframe Hcells Hown
    imodintro
    iexists 1
    iframe Hpool
    isplitl []
    · inext
      iunfold copyCellsAt
      iexists []
      iunfold mapstoVec
      iframe Hown
    · iintro Hpool _
      imodintro
      iframe Hpool Htok
  · obtain ⟨n, size⟩ := Nat.exists_eq_succ_of_ne_zero empty
    have hFootprint : ↑(shrCellN l) ⊆ shrLocsE l ty.size := by
      rw [size, shrLocsE]
      exact LawfulSet.union_subset_left
    have hReduced : F \ shrLocsE l ty.size ⊆ F \ ↑(shrCellN l) :=
      LawfulSet.diff_subset_diff_right hFootprint
    icases NonAtomicInvariant.own_acc hReduced $$ Hpool with ⟨Hpool, Hrestore⟩
    imodintro
    iexists 1
    isimp only [same] at HP Hclose
    iframe Hpool HP
    iintro Hpool HP
    ihave Hpool := Hrestore $$ Hpool
    imod Hclose $$ HP Hpool with ⟨Htok, Hpool⟩
    imodintro
    iframe Hpool Htok

theorem cell_copy (ty : PackedType GF) (copy : PackedCopy ty) : PackedCopy (cellType ty) :=
  ⟨copy.own_copy, cell_copy_access ty copy.own_copy⟩

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
