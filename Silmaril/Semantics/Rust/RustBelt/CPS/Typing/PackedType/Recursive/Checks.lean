module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Thms

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Iris Iris.Std Iris.BI Lifetime Shared
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

/-- The frozen fixpoint instantiated with the shared-reference constructor. -/
@[expose] noncomputable def sharedRecursive (κ : Lft) : PackedType GF :=
  type_fixpoint (sharedRef κ) (shr_type_contractive κ)

theorem sharedRecursive_unfold (κ : Lft) :
    sharedRecursive (GF := GF) κ = sharedRef κ (sharedRecursive κ) :=
  type_fixpoint_unfold _ (shr_type_contractive κ)

theorem sharedRecursive_size (κ : Lft) : (sharedRecursive (GF := GF) κ).size = 1 :=
  congrArg PackedType.size (sharedRecursive_unfold κ)

theorem sharedRecursive_own (κ : Lft) (tid : NaInvPoolName) (l : Location) :
    (sharedRecursive κ).own tid [.lit (.loc l)] = (sharedRecursive (GF := GF) κ).shared κ tid l :=
  congrArg (fun ty : PackedType GF => ty.own tid [.lit (.loc l)]) (sharedRecursive_unfold κ)

theorem sharedRecursive_shared (κ outer : Lft) (tid : NaInvPoolName) (l : Location) :
    (sharedRecursive (GF := GF) κ).shared outer tid l =
      iprop(∃ vs, fracturedBorrow outer (fun q => mapstoVec l q vs) ∗
        ▷ (sharedRecursive κ).own tid vs) := by
  have unfold := sharedRecursive_unfold (GF := GF) κ
  have hown : (sharedRecursive (GF := GF) κ).own = shrOwnership ((sharedRecursive κ).shared κ) :=
    congrArg PackedType.own unfold
  have hsharing : (sharedRecursive (GF := GF) κ).shared outer tid l =
      fracturedShared (shrOwnership ((sharedRecursive κ).shared κ)) outer tid l :=
    congrArg (fun ty => ty.shared outer tid l) unfold
  rw [hsharing, ← hown]
  rfl

noncomputable def sharedRecursiveWf (κ : Lft) : TyWf (sharedRecursive (GF := GF) κ) :=
  type_fixpoint_wf (sharedRef κ) (shr_type_contractive κ) (sharedRefWf κ)

theorem sharedRecursive_wf (κ : Lft) :
    (sharedRecursiveWf (GF := GF) κ).lfts = [κ] ∧
      (sharedRecursiveWf (GF := GF) κ).wfE = [(κ, κ)] :=
  ⟨rfl, rfl⟩

/-- Unfold the recursive pointee under another shared reference while
shortening the outer lifetime, using the same external/local contexts. -/
theorem sharedRecursive_shorten_unfold (E : ExternalCtx) (L : LocalCtx) (κ long short : Lft)
    (incl : Borrow.LocalLifetimeIncl (GF := GF) E L short long) :
    subtype E L (sharedRef long (sharedRecursive (GF := GF) κ))
      (sharedRef short (sharedRef κ (sharedRecursive κ))) :=
  shr_mono E L long short _ _ incl
    (fixpoint_unfold_eqtype E L (sharedRef κ) (shr_type_contractive κ)).1

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed
