module

public import Silmaril.Semantics.Rust.RustBelt.Lifetime.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.Lifetime

open Iris Iris.Std Iris.Algebra Auth Iris.BI

variable {GF : BundledGFunctors} [ElemG GF (constOF (Auth AtomicMap))]
  [ElemG GF (constOF (Auth IntersectionGhostMap))] [ElemG GF (constOF (Auth BorrowGhostMap))]
  [BoxG GF] {hlc : HasLC} [InvGS_gen hlc GF]

local bi (IProp GF)

/-- Frozen `at_bor` (`at_borrow.v:8–11`). The disjoint namespace stores the
full index. The lifetime namespace stores a positive fraction of that index. -/
noncomputable def at_bor (γa γ : GName) (κ : Lft) (N : Namespace) (P : IProp GF) : IProp GF :=
  iprop(∃ (backing : Lft) (i : SliceName), idx_bor γa κ backing i P ∗
    ((⌜(↑N : CoPset) ## ↑lftN⌝ ∗ inv N (indexed_borrow_own γ backing i 1 .stored)) ∨
     (⌜N = lftN⌝ ∗ inv N (∃ r : Qp, indexed_borrow_own γ backing i r .stored))))

end Silmaril.Semantics.Rust.RustBelt.Lifetime
