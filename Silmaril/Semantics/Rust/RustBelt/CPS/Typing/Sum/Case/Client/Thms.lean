module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Client.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.SumCaseClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Lifetime Packed Shared.Variance

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Share a registered sum borrow, then read the selected payload. The two
continuations require different literal types and the same original shared
sum, lifetime context, and frame. -/
theorem share_and_case_tagged_literals (κ : Lft) (p : Expr) (k₀ k₁ : Value)
    (frame : TypeCtxEntry GF) :
    let sum := literalPairSum (GF := GF)
    let retained := TypeCtxEntry.hasty p (sharedRef κ sum).own
    let ret₀ : ContCtxEntry GF := ⟨k₀, [(κ, [])], 1, fun args =>
      [.hasty args[0].toExpr (literalIntegerType 7).own, frame, retained]⟩
    let ret₁ : ContCtxEntry GF := ⟨k₁, [(κ, [])], 1, fun args =>
      [.hasty args[0].toExpr (literalIntegerType 11).own, frame, retained]⟩
    (⊢ typedBody [] [(κ, [])] [ret₀, ret₁]
      [frame, .hasty p (uniqOwnership κ sum.own)] (taggedLiteralCase p k₀ k₁)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.share_and_case_tagged_literals κ p k₀ k₁ frame

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
