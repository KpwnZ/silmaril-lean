module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Borrow.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Construction.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.ProductLoanClient

open Iris Packed Shared

variable {GF : BundledGFunctors} [TypeG GF]

noncomputable def integerField : PackedType GF :=
  let layout : FracturedCopyLayout GF :=
    ⟨1, integerOwnership, integer_ownership_has_size, integerOwnership_persistent⟩
  packPointee (copyLayoutSharing layout) 1 layout.own_size

noncomputable def prefixField : PackedType GF :=
  packedSum [packedSum [packedUnit]]

/-- The empty field and the integer start at the same offset, two. -/
noncomputable def fields : List (PackedType GF) :=
  [prefixField, packedUnit, integerField]

def splitWriteMergeEnd (p : Expr) (n : Int) (k : Value) : Expr :=
  .letIn .anon (.write .na1 (productOffsetPath p 2) (.lit (.int n)))
    (.letIn .anon endLifetimeExpr (.app k.toExpr []))

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.ProductLoanClient
