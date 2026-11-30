module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Packed

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Frozen `unit` is the empty product, with empty value ownership and trivial sharing. -/
noncomputable def packedUnit : PackedType GF :=
  packPointee
    { own := unitOwnership
      shared := fun _ _ _ => iprop(True)
      shared_persistent := fun _ _ _ => inferInstance
      share := fun _ _ _ _ _ _ => by iintro _ _ Htok; imodintro; iframe Htok
      shorten := fun _ _ _ _ => by iintro _ _; itrivial }
    0 (by intro tid vs; iunfold unitOwnership; iintro %eq; ipureintro; simp [eq])

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Iris Iris.BI Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- The two adjacent owned vectors of frozen `product2`. -/
noncomputable def product2Ownership (left right : PackedType GF) : Ownership GF :=
  fun tid vs => iprop(∃ xs ys, ⌜vs = xs ++ ys⌝ ∗ left.own tid xs ∗ right.own tid ys)

/-- The two shared views of frozen `product2` at their layout offsets. -/
noncomputable def product2Shared (left right : PackedType GF)
    (κ : Lft) (tid : NaInvPoolName) (l : Location) : IProp GF :=
  iprop(left.shared κ tid l ∗ right.shared κ tid (l.shift left.size))

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed
