module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Nested.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.BI Lifetime Packed Shared
open Operational (Location)
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- The pointer vector is shared at the guard borrow's lifetime. Sharing the
pointee uses a step at the intersection with the lifetime of the guard's loan. -/
noncomputable def refmutShared (α : Lft) (ty : PackedType GF) (κ : Lft)
    (tid : NaInvPoolName) (l : Location) : IProp GF :=
  iprop(∃ value count : Location,
    fracturedBorrow κ (fun q => mapstoVec l q [.lit (.loc value), .lit (.loc count)]) ∗
    delayedSharing ty.toPointee (lft_intersect α κ) tid value)

instance (α : Lft) (ty : PackedType GF) (κ : Lft) (tid : NaInvPoolName) (l : Location) :
    Persistent (refmutShared α ty κ tid l) := by
  unfold refmutShared delayedSharing
  infer_instance

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
