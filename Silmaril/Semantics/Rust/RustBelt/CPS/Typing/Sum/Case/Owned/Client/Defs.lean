module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Subtype.Variance.Client.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Packed Shared.Variance

variable {GF : BundledGFunctors} [TypeG GF]

/-- A one-cell literal and a two-cell tagged literal. Their enclosing sum has three cells. -/
noncomputable def unevenOwnedVariants : List (PackedType GF) :=
  [literalIntegerType 7, packedSum [literalIntegerType 11]]

/-- The short branch hands off the split allocation. The wide branch deletes the whole sum. -/
def ownedSumCaseClient (p : Expr) (split done : Value) : Expr :=
  .case (.read .na1 p) [.app split.toExpr [],
    .letIn .anon (deleteExpr 3 p) (.app done.toExpr [])]

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
