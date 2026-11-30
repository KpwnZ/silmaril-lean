module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Thms
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.PackedType.FixpointMonotone

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Iris Iris.OFE

variable {GF : BundledGFunctors} [G : TypeG GF]

/-- Contextual subtyping into a fixed target is preserved by completion
of a source chain. This discharges the limit premise of `fixpoint_mono`. -/
theorem subtype_left_limit_preserving (E : ExternalCtx) (L : LocalCtx) (target : PackedType GF) :
    LimitPreserving (fun source => subtype E L source target) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.subtype_left_limit_preserving E L target

/-- Frozen `fixpoint_mono` (`fixpoint.v:100–115`). Both constructors are
guarded and the pointwise premise uses the same contexts as the conclusion. -/
theorem fixpoint_mono (E : ExternalCtx) (L : LocalCtx)
    (T₁ T₂ : PackedType GF → PackedType GF)
    (guard₁ : TypeContractive T₁) (guard₂ : TypeContractive T₂)
    (mono : ∀ a b, subtype E L a b → subtype E L (T₁ a) (T₂ b)) :
    subtype E L (type_fixpoint T₁ guard₁) (type_fixpoint T₂ guard₂) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.fixpoint_mono E L T₁ T₂ guard₁ guard₂ mono

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed
