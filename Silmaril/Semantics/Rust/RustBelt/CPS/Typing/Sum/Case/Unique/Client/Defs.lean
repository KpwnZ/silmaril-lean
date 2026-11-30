module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Packed Shared

variable {GF : BundledGFunctors} [TypeG GF]

/-- One-cell integer with the primitive fractional sharing interpretation. -/
noncomputable def uniqueCaseInteger : PackedType GF :=
  let layout : FracturedCopyLayout GF :=
    ⟨1, integerOwnership, integer_ownership_has_size, integerOwnership_persistent⟩
  packPointee (copyLayoutSharing layout) 1 layout.own_size

/-- The integer arm has one cell of padding. The nested sum arm fills the payload. -/
noncomputable def uniqueCaseVariants : List (PackedType GF) :=
  [uniqueCaseInteger, packedSum [uniqueCaseInteger]]

def uniqueSumCaseEnd (k : Value) : Expr :=
  .letIn .anon endLifetimeExpr (.app k.toExpr [])

def uniqueSumCaseWrite (p : Expr) (n : Int) (k : Value) : Expr :=
  .letIn .anon (.write .na1 (sumPayloadPath p) (.lit (.int n))) (uniqueSumCaseEnd k)

def uniqueSumCaseClient (p : Expr) (n : Int) (k : Value) : Expr :=
  .case (.read .na1 p) [uniqueSumCaseWrite p n k, uniqueSumCaseEnd k]

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
