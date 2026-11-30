module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Thms

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Iris Iris.BI Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Frozen `Send` (`type.v:411–413`). Ownership of the same values
can move between any two thread indices. -/
def Send (ty : PackedType GF) : Prop :=
  ∀ (sender receiver : NaInvPoolName) (vs : List Value), ty.own sender vs ⊢ ty.own receiver vs

/-- Frozen `Sync` (`type.v:421–423`). The shared predicate can move
between thread indices at the same lifetime and location. -/
def Sync (ty : PackedType GF) : Prop :=
  ∀ (κ : Lft) (sender receiver : NaInvPoolName) (l : Location), ty.shared κ sender l ⊢ ty.shared κ receiver l

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed
