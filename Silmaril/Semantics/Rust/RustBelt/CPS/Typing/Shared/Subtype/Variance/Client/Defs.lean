module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Client.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Variance

open Iris Iris.BI Packed

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- One-cell integer ownership with a pure restriction on the value. -/
def refinedIntegerLayout (accepts : Int → Prop) : FracturedCopyLayout GF where
  size := 1
  own := fun _ vs => iprop(⌜∃ z : Int, vs = [.lit (.int z)] ∧ accepts z⌝)
  own_size := by
    intro tid vs
    iintro %shape
    obtain ⟨_, rfl, _⟩ := shape
    ipureintro
    rfl
  own_copy := by
    intro tid vs
    infer_instance

noncomputable def literalIntegerType (n : Int) : PackedType GF :=
  let layout := refinedIntegerLayout (GF := GF) (fun z => z = n)
  packPointee (copyLayoutSharing layout) 1 layout.own_size

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Variance
