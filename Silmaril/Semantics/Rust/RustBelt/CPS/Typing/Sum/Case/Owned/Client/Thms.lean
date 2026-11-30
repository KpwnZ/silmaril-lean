module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Owned.Client.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.SumCaseOwnedClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Packed Borrow Shared.Variance

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- The short branch transfers its tag, literal and nonempty padding to the first
continuation. The wide branch reconstructs and frees all three cells before jumping.
Both continuations receive the unchanged frame and local lifetime context. -/
theorem case_owned_uneven (L : LocalCtx) (p : Expr) (split done : Value)
    (frame : TypeCtxEntry GF) :
    let types := unevenOwnedVariants (GF := GF)
    let onSplit : ContCtxEntry GF :=
      ⟨split, L, 0, fun _ => ownedSumParts p 3 types (literalIntegerType 7) [frame]⟩
    let onDone : ContCtxEntry GF := ⟨done, L, 0, fun _ => [frame]⟩
    (⊢ typedBody [] L [onSplit, onDone]
      [frame, .hasty p (ownPtrOwnership 3 3 (packedSum types).own)]
      (ownedSumCaseClient p split done)) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.case_owned_uneven L p split done frame

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
