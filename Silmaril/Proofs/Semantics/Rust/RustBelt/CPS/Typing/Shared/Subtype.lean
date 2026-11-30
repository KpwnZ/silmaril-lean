module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Subtype.Defs
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared

open Silmaril.Semantics.Rust.RustBelt
open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow (LocalLifetimeIncl)
open Iris Iris.Std Iris.BI Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private theorem shared_reference_own_incl (κ₁ κ₂ : Lft) (source target : PointeeSharing GF) :
    ⊢ lft_incl G.atomicName κ₂ κ₁ -∗
      (□ ∀ (κ : Lft) (tid : NaInvPoolName) (l : Location), source.shared κ tid l -∗ target.shared κ tid l) -∗
      □ ∀ (tid : NaInvPoolName) (vs : List Value),
        shrOwnership (source.shared κ₁) tid vs -∗ shrOwnership (target.shared κ₂) tid vs := by
  iintro #Hincl #Hcov
  iintro !> %tid %vs
  iunfold shrOwnership
  split
  · rename_i l
    iintro Hown
    ihave Hown := source.shorten κ₁ κ₂ tid l $$ Hincl Hown
    iapply Hcov $$ %κ₂ %tid %l Hown
  · iintro Hbad
    iexact Hbad

private theorem fractured_shared_map (source target : Ownership GF) :
    ⊢ (□ ∀ (tid : NaInvPoolName) (vs : List Value), source tid vs -∗ target tid vs) -∗
      □ ∀ (κ : Lft) (tid : NaInvPoolName) (l : Location),
        fracturedShared source κ tid l -∗ fracturedShared target κ tid l := by
  iintro #Hown
  iintro !> %κ %tid %l
  iunfold fracturedShared
  iintro ⟨%vs, Hcells, HP⟩
  iexists vs
  iframe Hcells
  inext
  iapply Hown $$ %tid %vs HP

theorem shr_type_incl (κ₁ κ₂ : Lft) (source target : PointeeSharing GF)
    (sourceSize targetSize : Nat) :
    ⊢ lft_incl G.atomicName κ₂ κ₁ -∗ pointeeTypeIncl source target sourceSize targetSize -∗
      pointeeTypeIncl (sharedReference κ₁ source) (sharedReference κ₂ target) 1 1 := by
  iintro #Hincl Hty
  iunfold pointeeTypeIncl at Hty
  icases Hty with ⟨_, _, #Hcov⟩
  ihave #Hown := shared_reference_own_incl κ₁ κ₂ source target $$ Hincl Hcov
  isimp only [pointeeTypeIncl, sharedReference, copyLayoutSharing]
  isplitl []
  · ipureintro
    trivial
  iframe Hown
  iapply fractured_shared_map (shrOwnership (source.shared κ₁)) (shrOwnership (target.shared κ₂)) $$ Hown

theorem shr_mono (E : ExternalCtx) (L : LocalCtx) (κ₁ κ₂ : Lft)
    (source target : PointeeSharing GF) (sourceSize targetSize : Nat)
    (incl : LocalLifetimeIncl (GF := GF) E L κ₂ κ₁)
    (sub : PointeeSubtype E L source target sourceSize targetSize) :
    PointeeSubtype E L (sharedReference κ₁ source) (sharedReference κ₂ target) 1 1 := by
  intro q
  iintro HL
  have retain := (and_intro (P := localCtxAt (GF := GF) q L) .rfl (incl q)).trans
    persistent_and_sep_mp
  icases retain $$ HL with ⟨HL, #Hincl⟩
  ihave #Hsub := sub q $$ HL
  iintro !> #HE
  ihave #Hincl := Hincl $$ HE
  ihave Hsub := Hsub $$ HE
  iapply shr_type_incl κ₁ κ₂ source target sourceSize targetSize $$ Hincl Hsub

theorem pointee_subtype_ownership (E : ExternalCtx) (L : LocalCtx) (source target : PointeeSharing GF)
    (sourceSize targetSize : Nat) (sub : PointeeSubtype E L source target sourceSize targetSize) :
    OwnershipSubtype E L source.own target.own sourceSize targetSize := by
  intro q
  iintro HL
  ihave #Hsub := sub q $$ HL
  iintro !> #HE
  ihave Hsub := Hsub $$ HE
  iunfold pointeeTypeIncl at Hsub
  icases Hsub with ⟨Hsize, Hown, _⟩
  iframe Hsize Hown

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared
