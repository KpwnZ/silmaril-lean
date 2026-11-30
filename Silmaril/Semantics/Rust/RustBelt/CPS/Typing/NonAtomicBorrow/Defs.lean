module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.Std Lifetime

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

/-- Frozen `na_bor` (`lifetime/na_borrow.v:6–8`). The persistent slice
descriptor is separate from its exclusive index, which lives in the
non-atomic invariant of the specified thread and namespace. -/
noncomputable def naBorrow (κ : Lft) (tid : NaInvPoolName) (N : Namespace) (P : IProp GF) : IProp GF :=
  iprop(∃ (backing : Lft) (i : SliceName),
    idx_bor G.atomicName κ backing i P ∗
      NonAtomicInvariant.inv tid N (indexed_borrow_own G.intersectionName backing i 1 .stored))

instance (κ : Lft) (tid : NaInvPoolName) (N : Namespace) (P : IProp GF) :
    Persistent (naBorrow κ tid N P) := by
  unfold naBorrow
  infer_instance

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
