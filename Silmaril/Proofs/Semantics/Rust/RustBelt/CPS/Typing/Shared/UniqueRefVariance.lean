module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Thms

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Borrow CPS.Typing.Packed CPS.Typing.Shared CPS.Typing.Shared.UniqueRef
open Iris Iris.Std Iris.BI Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private theorem uniq_type_incl (κ₁ κ₂ : Lft) (source target : PackedType GF) :
    ⊢ lft_incl G.atomicName κ₂ κ₁ -∗ type_incl source target -∗ type_incl target source -∗
      type_incl (packedUniqueRef κ₁ source) (packedUniqueRef κ₂ target) := by
  iintro #Hincl Hforward Hreverse
  isimp only [type_incl, pointeeTypeIncl, PackedType.toPointee] at Hforward Hreverse
  icases Hforward with ⟨_, #Hown, #Hshared⟩
  icases Hreverse with ⟨_, #Hback, _⟩
  have fields : type_incl (packedUniqueRef κ₁ source) (packedUniqueRef κ₂ target) =
      iprop(⌜(1 : Nat) = 1⌝ ∗
        (□ ∀ (tid : NaInvPoolName) (vs : List Value),
          uniqOwnership κ₁ source.own tid vs -∗ uniqOwnership κ₂ target.own tid vs) ∗
        (□ ∀ (outer : Lft) (tid : NaInvPoolName) (l : Location),
          uniqShared κ₁ outer source.toPointee tid l -∗ uniqShared κ₂ outer target.toPointee tid l)) := rfl
  rw [fields]
  isplitl []
  · ipureintro
    rfl
  isplitl []
  · iintro !> %tid %vs
    iunfold uniqOwnership
    split
    · rename_i l
      iintro Hbor
      iapply bor_shorten G.atomicName G.intersectionName κ₂ κ₁ (ownedCells l target.own tid) $$ Hincl [Hbor]
      iapply bor_iff κ₁ (ownedCells l source.own tid) (ownedCells l target.own tid) $$ [] Hbor
      inext
      iintro !>
      iunfold ownedCells
      isplit
      · iintro ⟨%values, Hmapsto, Hvalue⟩
        iexists values
        iframe Hmapsto
        iapply Hown $$ %tid %values Hvalue
      · iintro ⟨%values, Hmapsto, Hvalue⟩
        iexists values
        iframe Hmapsto
        iapply Hback $$ %tid %values Hvalue
    · iintro Hfalse
      iexact Hfalse
  · iintro !> %outer %tid %l Hview
    iunfold uniqShared at Hview
    iunfold uniqShared
    icases Hview with ⟨%inner, Hcells, Hdelay⟩
    iexists inner
    iframe Hcells
    iapply delayed_sharing_mono source target (lft_intersect κ₁ outer) (lft_intersect κ₂ outer)
      tid inner $$ [] Hshared Hdelay
    iapply lft_intersect_mono G.atomicName κ₂ κ₁ outer outer $$ Hincl []
    iapply lft_incl_refl G.atomicName outer

theorem uniq_mono (E : ExternalCtx) (L : LocalCtx) (κ₁ κ₂ : Lft) (source target : PackedType GF)
    (incl : LocalLifetimeIncl (GF := GF) E L κ₂ κ₁) (same : eqtype E L source target) :
    subtype E L (packedUniqueRef κ₁ source) (packedUniqueRef κ₂ target) := by
  intro q
  iintro HL
  have keep := (and_intro (P := localCtxAt (GF := GF) q L) .rfl (incl q)).trans persistent_and_sep_mp
  icases keep $$ HL with ⟨HL, #HderiveIncl⟩
  have keep := persistent_entails_right (wand_entails (same.1 q))
  icases keep $$ HL with ⟨#HderiveForward, HL⟩
  ihave #HderiveBack := same.2 q $$ HL
  iintro !> #HE
  ihave #Hincl := HderiveIncl $$ HE
  ihave Hforward := HderiveForward $$ HE
  ihave Hreverse := HderiveBack $$ HE
  iapply uniq_type_incl κ₁ κ₂ source target $$ Hincl Hforward Hreverse

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef
