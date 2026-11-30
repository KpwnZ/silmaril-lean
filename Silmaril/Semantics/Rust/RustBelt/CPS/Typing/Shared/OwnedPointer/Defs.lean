module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer

open Iris Iris.BI Lifetime Packed
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Frozen [`own.v:63–66`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/own.v#L63-66).
A fractured loan covers the single pointer cell. The delayed sharing
contract uses the same lifetime and the location stored in that cell. -/
noncomputable def ownPtrShared (ty : PackedType GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) : IProp GF :=
  iprop(∃ inner : Location,
    fracturedBorrow κ (fun q => mapstoVec l q [.lit (.loc inner)]) ∗
    delayedSharing ty.toPointee κ tid inner)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer
