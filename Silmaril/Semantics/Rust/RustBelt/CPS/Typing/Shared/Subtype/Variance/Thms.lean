module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Thms

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Iris Lifetime
open Borrow (LocalLifetimeIncl)

variable {GF : BundledGFunctors} [G : TypeG GF]

/-- Frozen [`shr_mono_flip`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/shr_bor.v#L40-42)
in the reversed subtype order. -/
theorem shr_mono_flip (E : ExternalCtx) (L : LocalCtx) (κ₁ κ₂ : Lft) (ty₁ ty₂ : PackedType GF)
    (incl : LocalLifetimeIncl (GF := GF) E L κ₁ κ₂) (sub : subtype E L ty₂ ty₁) :
    subtype E L (sharedRef κ₂ ty₂) (sharedRef κ₁ ty₁) :=
  shr_mono E L κ₂ κ₁ ty₂ ty₁ incl sub

/-- Frozen [`shr_proper`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/shr_bor.v#L43-45).
Contextual lifetime equality is the two inclusions of `lctx_lft_eq`. -/
theorem shr_proper (E : ExternalCtx) (L : LocalCtx) (κ₁ κ₂ : Lft) (ty₁ ty₂ : PackedType GF)
    (sameLft : LocalLifetimeIncl (GF := GF) E L κ₁ κ₂ ∧ LocalLifetimeIncl (GF := GF) E L κ₂ κ₁)
    (sameTy : eqtype E L ty₁ ty₂) : eqtype E L (sharedRef κ₁ ty₁) (sharedRef κ₂ ty₂) :=
  ⟨shr_mono E L κ₁ κ₂ ty₁ ty₂ sameLft.2 sameTy.1,
    shr_mono_flip E L κ₁ κ₂ ty₁ ty₂ sameLft.1 sameTy.2⟩

/-- Frozen [`shr_proper'`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/shr_bor.v#L70-72)
at a fixed reference lifetime. -/
theorem shr_proper' (E : ExternalCtx) (L : LocalCtx) (κ : Lft) (ty₁ ty₂ : PackedType GF)
    (same : eqtype E L ty₁ ty₂) : eqtype E L (sharedRef κ ty₁) (sharedRef κ ty₂) := by
  have refl : LocalLifetimeIncl (GF := GF) E L κ κ := by
    intro q
    iintro _ !> _
    iapply lft_incl_refl G.atomicName κ
  exact shr_proper E L κ κ ty₁ ty₂ ⟨refl, refl⟩ same

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed
