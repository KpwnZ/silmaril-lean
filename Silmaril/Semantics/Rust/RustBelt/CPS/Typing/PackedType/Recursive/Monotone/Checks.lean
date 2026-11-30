module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Monotone.Thms

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Iris Iris.Std Iris.BI Lifetime
open Borrow (LocalLifetimeIncl)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

/-- Compare recursive shared-reference types with static and singleton
lifetimes, proving the pointwise premise by actual lifetime shortening
and pointee covariance. -/
theorem static_to_singleton_recursive (E : ExternalCtx) (L : LocalCtx) (atom : AtomicLft) :
    subtype E L
      (type_fixpoint (sharedRef (GF := GF) static) (shr_type_contractive static))
      (type_fixpoint (sharedRef ({atom} : Lft)) (shr_type_contractive {atom})) := by
  let short : Lft := {atom}
  have incl : LocalLifetimeIncl (GF := GF) E L short static := by
    intro q
    iintro _ !> _
    have h := lft_intersect_incl_r (GF := GF) G.atomicName short static
    have neutral : lft_intersect short static = short := by
      simp only [lft_intersect, static, disjUnion_empty_right]
    rw [neutral] at h
    iapply h
  exact fixpoint_mono E L (sharedRef static) (sharedRef short)
    (shr_type_contractive static) (shr_type_contractive short)
    (fun a b h => shr_mono E L static short a b incl h)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed
