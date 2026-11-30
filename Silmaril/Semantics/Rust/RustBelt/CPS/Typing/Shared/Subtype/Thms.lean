module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Subtype.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.Subtype

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared

open Iris Iris.Std Iris.BI Lifetime
open Borrow (LocalLifetimeIncl)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

/-- Frozen `shr_type_incl` (`shr_bor.v:22–28`). Shorten the lifetime
first, then use the pointee inclusion at the shorter lifetime. -/
theorem shr_type_incl (κ₁ κ₂ : Lft) (source target : PointeeSharing GF)
    (sourceSize targetSize : Nat) :
    ⊢ lft_incl G.atomicName κ₂ κ₁ -∗ pointeeTypeIncl source target sourceSize targetSize -∗
      pointeeTypeIncl (sharedReference κ₁ source) (sharedReference κ₂ target) 1 1 :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.shr_type_incl κ₁ κ₂ source target sourceSize targetSize

/-- Frozen `shr_mono` (`shr_bor.v:30–39`). The external and local
contexts provide the lifetime inclusion and the forward pointee subtype. -/
theorem shr_mono (E : ExternalCtx) (L : LocalCtx) (κ₁ κ₂ : Lft)
    (source target : PointeeSharing GF) (sourceSize targetSize : Nat)
    (incl : LocalLifetimeIncl (GF := GF) E L κ₂ κ₁)
    (sub : PointeeSubtype E L source target sourceSize targetSize) :
    PointeeSubtype E L (sharedReference κ₁ source) (sharedReference κ₂ target) 1 1 :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.shr_mono E L κ₁ κ₂
    source target sourceSize targetSize incl sub

/-- Project a subtype proof into the existing hasty extraction interface. -/
theorem pointee_subtype_ownership (E : ExternalCtx) (L : LocalCtx) (source target : PointeeSharing GF)
    (sourceSize targetSize : Nat) (sub : PointeeSubtype E L source target sourceSize targetSize) :
    OwnershipSubtype E L source.own target.own sourceSize targetSize :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.pointee_subtype_ownership E L
    source target sourceSize targetSize sub

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared
