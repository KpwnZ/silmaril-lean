module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Construction.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Packed

variable {GF : BundledGFunctors} [TypeG GF]

/-- A two-cell payload whose packed ownership includes two nested tags. -/
noncomputable def sumCopyPayload : PackedType GF :=
  packedSum [packedSum [packedUnit]]

/-- The selected two-cell payload has one cell of padding in this layout. -/
noncomputable def sumCopyVariants : List (PackedType GF) :=
  [packedUnit, sumCopyPayload, packedSum [sumCopyPayload]]

def sumCopyBranches (split whole : Value) : List Expr :=
  [.app whole.toExpr [], .app split.toExpr [], .app whole.toExpr []]

def sumCopyThenCase (dst src split whole : Value) : Expr :=
  .letIn .anon (sumMemcpyExpr 1 2 dst.toExpr src.toExpr)
    (.case (.read .na1 dst.toExpr) (sumCopyBranches split whole))

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
