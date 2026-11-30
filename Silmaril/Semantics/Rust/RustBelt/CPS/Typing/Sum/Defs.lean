module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Iris Iris.BI Iris.Std Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- A sum reserves the size of the largest payload, in addition to its tag. -/
def sumPayloadSize (types : List (PackedType GF)) : Nat :=
  types.foldr (fun ty size => max ty.size size) 0

/-- Frozen `sum.ty_own` (`sum.v:55–60`), treating out-of-range tags as false. -/
noncomputable def sumOwnership (types : List (PackedType GF)) : Ownership GF := fun tid vs =>
  iprop(∃ i : Nat, match types[i]? with
    | none => False
    | some ty => ∃ (payload padding : List Value),
      ⌜vs = .lit (.int i) :: payload ++ padding⌝ ∗
        ⌜vs.length = 1 + sumPayloadSize types⌝ ∗ ty.own tid payload)

/-- The fractional tag and padding in frozen `sum.ty_shr`.
The padding begins after the selected payload, and its values are hidden. -/
def sumHeader (l : Location) (i size maxSize : Nat) (q : Qp) : IProp GF :=
  iprop(mapsto l q (.lit (.int i)) ∗ ∃ padding : List Value,
    ⌜size + padding.length = maxSize⌝ ∗ mapstoVec (l.shift (1 + (size : Int))) q padding)

/-- Full tag, padding and selected payload ownership for the actual sum tag. -/
def sumSplitPayload (types : List (PackedType GF)) (tid : NaInvPoolName)
    (l : Location) (i : Nat) : IProp GF :=
  match types[i]? with
  | none => iprop(False)
  | some ty => iprop(sumHeader l i ty.size (sumPayloadSize types) 1 ∗
      ownedCells (l.shift 1) ty.own tid)

/-- Frozen `sum.ty_shr` (`sum.v:61–65`). The tag and padding are
fractured together, and the selected payload has its own shared interpretation. -/
noncomputable def sumShared (types : List (PackedType GF)) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) : IProp GF :=
  iprop(∃ i : Nat, match types[i]? with
    | none => False
    | some ty => fracturedBorrow κ (sumHeader l i ty.size (sumPayloadSize types)) ∗
      ty.shared κ tid (l.shift 1))

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed
