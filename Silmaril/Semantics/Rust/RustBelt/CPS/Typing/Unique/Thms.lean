module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Unique.LocalContext
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Unique.Write

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Fraction one recovers the local context used by the program judgments. -/
theorem local_ctx_at_one (L : LocalCtx) : localCtxAt (GF := GF) 1 L = localCtx L :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.local_ctx_at_one L

/-- Source [`lctx_lft_alive_local`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lft_contexts.v#L226-252).
Split the caller's context between the fresh component and the parents, then
recombine both parts on recovery. -/
theorem lctx_lft_alive_local (E : ExternalCtx) (L : LocalCtx) (κ : Lft) (parents : List Lft)
    (mem : (κ, parents) ∈ L) (alive : ∀ parent ∈ parents, LocalLifetimeAlive (GF := GF) E L parent) :
    LocalLifetimeAlive (GF := GF) E L κ :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.lctx_lft_alive_local E L κ parents mem alive

/-- Source [`uniq_bor.v:write_uniq`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/uniq_bor.v#L146-158)
for the ownership projection at any pointee size. The close wand stores the
replacement payload in the ordinary borrow and restores the local context. -/
theorem write_uniq (E : ExternalCtx) (L : LocalCtx) (κ : Lft) (size : Nat)
    (own : Ownership GF) (sized : OwnershipHasSize own size)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) :
    ⊢ typedWrite E L (uniqOwnership κ own) size own (uniqOwnership κ own) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.write_uniq E L κ size own sized alive

/-- The evaluated-path, unique-reference instance of
[`programs.v:type_assign_instr`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L192-208).
The assignment consumes one pointee value, executes both NA write phases and
returns the reference in the type context. -/
theorem type_assign_uniq_instr (E : ExternalCtx) (L : LocalCtx) (κ : Lft)
    (own : Ownership GF) (sized : OwnershipHasSize own 1)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) (p rhs : Value) :
    ⊢ typedInstruction E L [.hasty p.toExpr (uniqOwnership κ own), .hasty rhs.toExpr own]
      (.write .na1 p.toExpr rhs.toExpr) (fun _ => [.hasty p.toExpr (uniqOwnership κ own)]) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_assign_uniq_instr E L κ own sized alive p rhs

/-- The evaluated-path instance of
[`programs.v:type_assign`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L210-216)
with the two extracted entries at the head of the input context. -/
theorem type_assign_uniq (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T : TypeCtx GF) (κ : Lft) (own : Ownership GF) (sized : OwnershipHasSize own 1)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) (p rhs : Value) (e : Expr)
    (closed : e.Closed []) :
    typedBody E L C (.hasty p.toExpr (uniqOwnership κ own) :: T) e ⊢
      typedBody E L C (.hasty p.toExpr (uniqOwnership κ own) :: .hasty rhs.toExpr own :: T)
        (Expr.letIn .anon (.write .na1 p.toExpr rhs.toExpr) e) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_assign_uniq E L C T κ own sized alive p rhs e closed

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
