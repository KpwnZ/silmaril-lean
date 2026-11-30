module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.Shared
open Iris Iris.Std Iris.BI Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

theorem bor_iff (κ : Lft) (P Q : IProp GF) :
    ⊢ (▷ □ (P ↔ Q)) -∗ bor G.atomicName G.intersectionName κ P -∗
      bor G.atomicName G.intersectionName κ Q := by
  unfold bor raw_bor
  iintro #Heq ⟨%backing, #Hincl, %i, Hi, %R, #Hrepr, #Hslice⟩
  iexists backing
  iframe Hincl
  iexists i
  iframe Hi
  iexists R
  iframe Hslice
  inext
  icases intuitionistically_elim $$ Hrepr with ⟨#HRP, #HPR⟩
  icases intuitionistically_elim $$ Heq with ⟨#HPQ, #HQP⟩
  imodintro
  isplit
  · iintro HR
    iapply HPQ
    iapply HRP $$ HR
  · iintro HQ
    iapply HPR
    iapply HQP $$ HQ

theorem delayed_sharing_mono (source target : PackedType GF) (κ κ' : Lft) (tid : NaInvPoolName)
    (l : Location) :
    ⊢ lft_incl G.atomicName κ' κ -∗
      (□ ∀ (k : Lft) (t : NaInvPoolName) (a : Location), source.shared k t a -∗ target.shared k t a) -∗
      delayedSharing source.toPointee κ tid l -∗ delayedSharing target.toPointee κ' tid l := by
  unfold delayedSharing
  have sourceShared : source.toPointee.shared = source.shared := rfl
  have targetShared : target.toPointee.shared = target.shared := rfl
  simp only [sourceShared, targetShared]
  iintro #Hincl #Hmap #Haccess !> %F %q %guard Htok
  have mask : (↑lftN : CoPset) ⊆ F := LawfulSet.subset_trans LawfulSet.union_subset_right guard
  imod lft_incl_acc G.atomicName κ' κ q F mask $$ Hincl Htok with ⟨%r, Htok, Hclose⟩
  imod Haccess $$ %F %r %guard Htok with Hstep
  imodintro
  inext
  imod Hstep with ⟨Hshared, Htok⟩
  imod Hclose $$ Htok with Htok
  imodintro
  iframe Htok
  iapply shared_shorten target κ κ' tid l $$ Hincl [Hshared]
  iapply Hmap $$ %κ %tid %l Hshared

theorem uniq_shared_shorten (ty : PackedType GF) (κ outer outer' : Lft) (tid : NaInvPoolName)
    (l : Location) :
    ⊢ lft_incl G.atomicName outer' outer -∗
      uniqShared κ outer ty.toPointee tid l -∗ uniqShared κ outer' ty.toPointee tid l := by
  unfold uniqShared
  iintro #Hincl ⟨%inner, Hcells, Hdelayed⟩
  iexists inner
  isplitl [Hcells]
  · iapply frac_bor_shorten outer' outer (fun r => mapstoVec l r [.lit (.loc inner)]) $$ Hincl Hcells
  · iapply delayed_sharing_mono ty ty (lft_intersect κ outer) (lft_intersect κ outer') tid inner $$
      [] [] Hdelayed
    · iapply lft_intersect_mono G.atomicName κ κ outer' outer $$ [] Hincl
      iapply lft_incl_refl G.atomicName κ
    · iintro !> %_ %_ %_ H
      iexact H

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef
