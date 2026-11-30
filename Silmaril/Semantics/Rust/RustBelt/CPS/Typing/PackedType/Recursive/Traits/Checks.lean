module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Traits.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Checks

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Iris Iris.Std Iris.BI Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem sharedRecursive_sync (κ : Lft) : Sync (sharedRecursive (GF := GF) κ) :=
  fixpoint_sync (sharedRef κ) (shr_type_contractive κ) (shr_sync κ)

theorem sharedRecursive_send (κ : Lft) : Send (sharedRecursive (GF := GF) κ) :=
  (sharedRecursive_unfold (GF := GF) κ).symm ▸
    shr_send κ (sharedRecursive κ) (sharedRecursive_sync κ)

/-- Transport an owned reference and an independently shared view to
another thread index while framing the receiver's non-atomic pool. -/
theorem sharedRecursive_receive (κ outer : Lft) (sender receiver : NaInvPoolName)
    (value view : Location) (F : CoPset) :
    ⊢ NonAtomicInvariant.own receiver F -∗
      (sharedRecursive κ).own sender [.lit (.loc value)] -∗
      (sharedRecursive κ).shared outer sender view -∗
      NonAtomicInvariant.own receiver F ∗
        (sharedRecursive κ).own receiver [.lit (.loc value)] ∗
        (sharedRecursive κ).shared outer receiver view := by
  have send := sharedRecursive_send (GF := GF) κ
  have sync := sharedRecursive_sync (GF := GF) κ
  iintro Hpool Hown Hshared
  iframe Hpool
  isplitl [Hown]
  · iapply send sender receiver [.lit (.loc value)] $$ Hown
  · iapply sync outer sender receiver view $$ Hshared

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed
