module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Subtype.Variance.Client.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Packed Shared.Variance

variable {GF : BundledGFunctors} [TypeG GF]

noncomputable def literalPairSum : PackedType GF :=
  packedSum [literalIntegerType 7, literalIntegerType 11]

/-- Read the selected payload and jump to its corresponding continuation. -/
def taggedLiteralBranch (p : Expr) (k : Value) : Expr :=
  .letIn (.named "payload") (.read .na1 (sumPayloadPath p)) (.app k.toExpr [.var "payload"])

def taggedLiteralCase (p : Expr) (k₀ k₁ : Value) : Expr :=
  .case (.read .na1 p) [taggedLiteralBranch p k₀, taggedLiteralBranch p k₁]

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
