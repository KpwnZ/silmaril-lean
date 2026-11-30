module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed
open Iris Iris.Std Iris.BI Iris.OFE

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

theorem subtype_left_limit_preserving (E : ExternalCtx) (L : LocalCtx) (target : PackedType GF) :
    LimitPreserving (fun source => subtype E L source target) := by
  unfold subtype
  refine LimitPreserving.forall _ fun q => ?_
  letI : NonExpansive (fun source : PackedType GF =>
      iprop(localCtxAt q L -∗ □ (externalCtx E -∗ type_incl source target))) :=
    ⟨fun _ _ _ h =>
      wand_ne.ne .rfl (intuitionistically_ne.ne (wand_ne.ne .rfl (type_incl_ne.ne h .rfl)))⟩
  exact limitPreserving_emp_valid _

theorem fixpoint_mono (E : ExternalCtx) (L : LocalCtx)
    (T₁ T₂ : PackedType GF → PackedType GF)
    (guard₁ : TypeContractive T₁) (guard₂ : TypeContractive T₂)
    (mono : ∀ a b, subtype E L a b → subtype E L (T₁ a) (T₂ b)) :
    subtype E L (type_fixpoint T₁ guard₁) (type_fixpoint T₂ guard₂) := by
  letI : Inhabited (PackedType GF) := ⟨boolPacked⟩
  letI : Contractive (Nat.repeat T₁ 2) := type_2_contractive guard₁
  let target := type_fixpoint T₂ guard₂
  change subtype E L (fixpointK 2 T₁) target
  refine fixpointK_ind 2 T₁ (fun source => subtype E L source target)
    (fun _ _ eq h => eq ▸ h) target (subtype_refl E L target) ?_
    (subtype_left_limit_preserving E L target)
  intro source h
  exact subtype_trans E L (T₁ source) (T₂ target) target
    (mono source target h) (fixpoint_unfold_eqtype E L T₂ guard₂).2

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed
