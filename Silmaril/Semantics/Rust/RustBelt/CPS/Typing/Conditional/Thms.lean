module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Conditional

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Packed

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- The frozen case step for a known tag and successful branch lookup. -/
theorem wp_case_literal {tag : Int} {branches : List Expr} {result : Expr}
    (nonnegative : 0 ≤ tag) (lookup : branches[tag.toNat]? = some result)
    (post : Value → IProp GF) :
    (▷ WP result {{ post }}) ⊢ WP (Expr.case (.lit (.int tag)) branches) {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.wp_case_literal nonnegative lookup post

/-- Frozen [`type_if`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/bool.v#L40-51).
Read the Boolean from its hasty entry while retaining the context for the
selected branch. The case table puts the zero branch first. -/
theorem type_if (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF) (T : TypeCtx GF)
    (p yes no : Expr) (mem : .hasty p boolOwnership ∈ T) :
    typedBody E L C T yes ⊢ typedBody E L C T no -∗ typedBody E L C T (.case p [no, yes]) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_if E L C T p yes no mem

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
