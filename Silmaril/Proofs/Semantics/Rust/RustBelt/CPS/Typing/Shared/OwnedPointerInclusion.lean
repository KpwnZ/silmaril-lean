module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Thms

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Borrow CPS.Typing.Packed CPS.Typing.Shared CPS.Typing.Shared.OwnedPointer
open Iris Iris.BI Iris.Std Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem own_type_incl (n m : Nat) (source target : PackedType GF) :
    ⊢ (▷ ⌜n = m⌝) -∗ (▷ type_incl source target) -∗
      type_incl (packedOwnPtr n source) (packedOwnPtr m target) := by
  iintro #Halloc #Hincl
  have fields : type_incl source target =
      iprop(⌜source.size = target.size⌝ ∗
        (□ ∀ (tid : NaInvPoolName) (vs : List Value), source.own tid vs -∗ target.own tid vs) ∗
        (□ ∀ (κ : Lft) (tid : NaInvPoolName) (l : Location), source.shared κ tid l -∗ target.shared κ tid l)) := rfl
  have output : type_incl (packedOwnPtr n source) (packedOwnPtr m target) =
      iprop(⌜(1 : Nat) = 1⌝ ∗
        (□ ∀ (tid : NaInvPoolName) (vs : List Value),
          ownPtrOwnership n source.size source.own tid vs -∗ ownPtrOwnership m target.size target.own tid vs) ∗
        (□ ∀ (κ : Lft) (tid : NaInvPoolName) (l : Location), ownPtrShared source κ tid l -∗ ownPtrShared target κ tid l)) := rfl
  rw [output]
  isimp only [fields] at Hincl
  isplitl []
  · ipureintro
    rfl
  isplitl []
  · iintro !> %tid %vs
    iunfold ownPtrOwnership
    split
    · iintro ⟨Hcells, Hfree⟩
      iapply later_sep.mp
      inext
      icases Halloc with %alloc
      icases Hincl with ⟨%size, #Hown, _⟩
      isplitr [Hfree]
      · iunfold ownedCells at Hcells
        iunfold ownedCells
        icases Hcells with ⟨%values, Hmapsto, HownValues⟩
        iexists values
        iframe Hmapsto
        iapply Hown $$ %tid %values HownValues
      · isimp only [← alloc, ← size]
        iexact Hfree
    · iintro Hfalse
      iexact Hfalse
  · iintro !> %κ %tid %l Hshared
    iunfold ownPtrShared at Hshared
    iunfold ownPtrShared
    icases Hshared with ⟨%inner, Hcells, Hdelayed⟩
    iexists inner
    iframe Hcells
    iunfold delayedSharing at Hdelayed
    iunfold delayedSharing
    have sourceShared : source.toPointee.shared = source.shared := rfl
    have targetShared : target.toPointee.shared = target.shared := rfl
    isimp only [sourceShared] at Hdelayed
    isimp only [targetShared]
    ihave #Haccess := Hdelayed
    iintro !> %F %q %hF Htok
    imod Haccess $$ %F %q %hF Htok with Hstep
    imodintro
    inext
    imod Hstep with ⟨Hshared, Htok⟩
    imodintro
    iframe Htok
    icases Hincl with ⟨_, _, #Hshr⟩
    iapply Hshr $$ %κ %tid %inner Hshared

theorem own_mono (E : ExternalCtx) (L : LocalCtx) (n : Nat) (source target : PackedType GF)
    (sub : subtype E L source target) : subtype E L (packedOwnPtr n source) (packedOwnPtr n target) := by
  intro q
  iintro HL
  ihave #Hsub := sub q $$ HL
  iintro !> #HE
  iapply own_type_incl n n source target $$ [] []
  · inext
    ipureintro
    rfl
  · inext
    iapply Hsub $$ HE

theorem box_type_incl (source target : PackedType GF) :
    ⊢ (▷ type_incl source target) -∗ type_incl (packedBox source) (packedBox target) := by
  iintro #Hincl
  unfold packedBox
  iapply own_type_incl source.size target.size source target $$ [] Hincl
  inext
  isimp only [type_incl, pointeeTypeIncl, PackedType.toPointee] at Hincl
  icases Hincl with ⟨Hsize, _, _⟩
  iexact Hsize

theorem box_mono (E : ExternalCtx) (L : LocalCtx) (source target : PackedType GF)
    (sub : subtype E L source target) : subtype E L (packedBox source) (packedBox target) := by
  intro q
  iintro HL
  ihave #Hsub := sub q $$ HL
  iintro !> #HE
  iapply box_type_incl source target
  inext
  iapply Hsub $$ HE

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer
