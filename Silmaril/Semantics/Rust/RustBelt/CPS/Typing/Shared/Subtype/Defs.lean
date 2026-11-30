module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Nested.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Thms

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared

open Iris Iris.Std Iris.BI Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

/-- Frozen `type_incl` (`type.v:523–526`) on the model's ownership and
sharing fields. The two sizes are explicit. -/
noncomputable def pointeeTypeIncl (source target : PointeeSharing GF)
    (sourceSize targetSize : Nat) : IProp GF :=
  iprop(⌜sourceSize = targetSize⌝ ∗
    (□ ∀ (tid : NaInvPoolName) (vs : List Value), source.own tid vs -∗ target.own tid vs) ∗
    (□ ∀ (κ : Lft) (tid : NaInvPoolName) (l : Location), source.shared κ tid l -∗ target.shared κ tid l))

/-- Frozen contextual `subtype` (`type.v:530–532`) on those fields. -/
def PointeeSubtype (E : ExternalCtx) (L : LocalCtx) (source target : PointeeSharing GF)
    (sourceSize targetSize : Nat) : Prop :=
  ∀ q : Qp, ⊢ localCtxAt q L -∗ □ (externalCtx E -∗ pointeeTypeIncl source target sourceSize targetSize)

/-- The existing fractured Copy interpretation supplies the two fields of
the frozen simple-type embedding (`type.v:123–143`). -/
noncomputable def copyLayoutSharing (layout : FracturedCopyLayout GF) : PointeeSharing GF where
  own := layout.own
  shared := fracturedShared layout.own
  shared_persistent := fracturedShared_persistent layout
  share κ tid l q F hF := copy_layout_share layout κ tid l q F hF
  shorten κ κ' tid l := copy_layout_shr_mono layout κ κ' tid l

/-- The frozen shared reference is a size-one simple type
(`shr_bor.v:10–17`). Its ownership uses the pointee's shared predicate. -/
noncomputable def sharedReference (κ : Lft) (ty : PointeeSharing GF) : PointeeSharing GF :=
  copyLayoutSharing {
    size := 1
    own := shrOwnership (ty.shared κ)
    own_size := by
      intro tid vs
      unfold shrOwnership
      split
      · exact pure_intro rfl
      · exact false_elim
    own_copy := by
      intro tid vs
      letI (l : Location) := ty.shared_persistent κ tid l
      unfold shrOwnership
      split <;> infer_instance }

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared
