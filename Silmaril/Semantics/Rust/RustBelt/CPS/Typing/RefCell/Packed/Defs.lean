module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Traits.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.BI Iris.OFE Lifetime Packed
open Operational (Location)
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [G : TypeG GF] [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

/-- Frozen RefCell ownership. The count occupies the first cell of the vector. -/
def refcellOwnership (ty : PackedType GF) : Ownership GF
  | tid, .lit (.int z) :: payload => iprop(⌜-1 ≤ z⌝ ∗ ty.own tid payload)
  | _, _ => iprop(False)

/-- The count cell and the owning bound, ready to split from the payload borrow. -/
def refcellCountAt (l : Location) : IProp GF :=
  iprop(∃ z : Int, mapsto l 1 (.lit (.int z)) ∗ ⌜-1 ≤ z⌝)

/-- The frozen shared view retains the backing lifetime and ghost name and uses
the original thread's non-atomic invariant pool. -/
noncomputable def refcellShared (ty : PackedType GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) : IProp GF :=
  iprop(∃ (β : Lft) (γ : GName), lft_incl G.atomicName κ β ∗
    naBorrow β tid refcellInvN (refcellInvariant tid l γ β ty))
instance (ty : PackedType GF) (κ : Lft) (tid : NaInvPoolName) (l : Location) :
    Persistent (refcellShared ty κ tid l) := by
  unfold refcellShared
  infer_instance


/-- Run the frozen count acquisition path, then the frozen count release
path if acquisition returned a guard. The result distinguishes the two branches. -/
def refcellAcquireRelease (l : Location) : Expr :=
  acquireCountThen l (releaseCountThen l (.lit (.int 1))) (.lit (.int 0))

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
