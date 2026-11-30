module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Unique.LocalContext
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Unique.Read
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Unique.Write

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Split and rejoin the source local lifetime context at an exact fraction. -/
theorem local_ctx_half (q : Qp) (L : LocalCtx) :
    localCtxAt (GF := GF) q L ⊣⊢ localCtxAt q.half L ∗ localCtxAt q.half L :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.local_ctx_half q L

/-- Frozen [`lctx_lft_incl_local`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lft_contexts.v#L126-135).
The local entry's witness gives inclusion in each listed parent. -/
theorem lctx_lft_incl_local (E : ExternalCtx) (L : LocalCtx) (κ parent : Lft) (parents : List Lft)
    (entry : (κ, parents) ∈ L) (mem : parent ∈ parents) :
    Borrow.LocalLifetimeIncl (GF := GF) E L κ parent :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.lctx_lft_incl_local E L κ parent parents entry mem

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

/-- The one-cell unique-reference instance of source `type_assign_instr`.
Both hasty operands are evaluated before opening the write accessor. -/
theorem type_assign_uniq_path_instr (E : ExternalCtx) (L : LocalCtx) (κ : Lft)
    (own : Ownership GF) (sized : OwnershipHasSize own 1)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) (p rhs : Expr) :
    ⊢ typedInstruction E L [.hasty p (uniqOwnership κ own), .hasty rhs own]
      (.write .na1 p rhs) (fun _ => [.hasty p (uniqOwnership κ own)]) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_assign_uniq_path_instr E L κ own sized alive p rhs

/-- The one-cell unique-reference instance of source `type_assign`.
The continuation gets the original reference path and all residual entries. -/
theorem type_assign_uniq_extract (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF) (κ : Lft) (own : Ownership GF) (sized : OwnershipHasSize own 1)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) (p rhs e : Expr) (closed : e.Closed [])
    (extract : TypeCtxExtractCtx E L [.hasty p (uniqOwnership κ own), .hasty rhs own] T rest) :
    typedBody E L C (.hasty p (uniqOwnership κ own) :: rest) e ⊢
      typedBody E L C T (Expr.letIn .anon (.write .na1 p rhs) e) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_assign_uniq_extract E L C T rest κ own sized
    alive p rhs e closed extract

/-- The evaluated-path, unique-reference instance of
[`programs.v:type_assign_instr`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L192-208).
The assignment consumes one pointee value, executes both NA write phases and
returns the reference in the type context. -/
theorem type_assign_uniq_instr (E : ExternalCtx) (L : LocalCtx) (κ : Lft)
    (own : Ownership GF) (sized : OwnershipHasSize own 1)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) (p rhs : Value) :
    ⊢ typedInstruction E L [.hasty p.toExpr (uniqOwnership κ own), .hasty rhs.toExpr own]
      (.write .na1 p.toExpr rhs.toExpr) (fun _ => [.hasty p.toExpr (uniqOwnership κ own)]) :=
  type_assign_uniq_path_instr E L κ own sized alive p.toExpr rhs.toExpr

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
  type_assign_uniq_extract E L C _ T κ own sized alive p.toExpr rhs.toExpr e closed
    (tctx_extract_ctx_perm E L (List.Perm.refl _))

/-- Source [`uniq_bor.v:read_uniq`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/uniq_bor.v#L132-144)
for the ownership projection at any pointee size. The accessor copies delayed
ownership and requires the same heap vector to close the registered borrow. -/
theorem read_uniq (E : ExternalCtx) (L : LocalCtx) (κ : Lft)
    (own : Ownership GF) (copy : OwnershipCopy own)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) :
    ⊢ typedRead E L (uniqOwnership κ own) own (uniqOwnership κ own) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.read_uniq E L κ own copy alive

/-- The one-cell unique-reference instance of source `type_deref_instr`.
It returns ownership at the original hasty path along with the copied value. -/
theorem type_deref_uniq_path_instr (E : ExternalCtx) (L : LocalCtx) (κ : Lft)
    (own : Ownership GF) (copy : OwnershipCopy own) (sized : OwnershipHasSize own 1)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) (p : Expr) :
    ⊢ typedInstruction E L [.hasty p (uniqOwnership κ own)]
      (.read .na1 p) (fun v => [.hasty p (uniqOwnership κ own), .hasty v.toExpr own]) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_deref_uniq_path_instr E L κ own copy sized alive p

/-- The one-cell unique-reference instance of source `type_deref`, with a
hasty extraction premise and one result binder. -/
theorem type_deref_uniq_extract (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF) (κ : Lft) (own : Ownership GF) (copy : OwnershipCopy own)
    (sized : OwnershipHasSize own 1) (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (p : Expr) (x : Binder) (e : Expr) (closed : e.Closed (Binder.names [x]))
    (extract : TypeCtxExtractHasty E L p (uniqOwnership κ own) T rest) :
    (∀ v : Value, typedBody E L C (.hasty p (uniqOwnership κ own) :: .hasty v.toExpr own :: rest)
      (Expr.substBinder x v.toExpr e)) ⊢ typedBody E L C T (Expr.letIn x (.read .na1 p) e) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_deref_uniq_extract E L C T rest κ own copy sized
    alive p x e closed extract

/-- The evaluated-path, one-cell instance of
[`programs.v:type_deref_instr`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L218-233).
Both non-atomic read phases run before the reference and the copied value
return to the type context. -/
theorem type_deref_uniq_instr (E : ExternalCtx) (L : LocalCtx) (κ : Lft)
    (own : Ownership GF) (copy : OwnershipCopy own) (sized : OwnershipHasSize own 1)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) (p : Value) :
    ⊢ typedInstruction E L [.hasty p.toExpr (uniqOwnership κ own)]
      (.read .na1 p.toExpr) (fun v => [.hasty p.toExpr (uniqOwnership κ own), .hasty v.toExpr own]) :=
  type_deref_uniq_path_instr E L κ own copy sized alive p.toExpr

/-- The evaluated-path instance of
[`programs.v:type_deref`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L235-242)
with the reference at the head of the input context and a single result binder. -/
theorem type_deref_uniq (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T : TypeCtx GF) (κ : Lft) (own : Ownership GF) (copy : OwnershipCopy own)
    (sized : OwnershipHasSize own 1) (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (p : Value) (x : Binder) (e : Expr) (closed : e.Closed (Binder.names [x])) :
    (∀ v : Value, typedBody E L C (.hasty p.toExpr (uniqOwnership κ own) :: .hasty v.toExpr own :: T)
      (Expr.substBinder x v.toExpr e)) ⊢
    typedBody E L C (.hasty p.toExpr (uniqOwnership κ own) :: T)
      (Expr.letIn x (.read .na1 p.toExpr) e) :=
  type_deref_uniq_extract E L C _ T κ own copy sized alive p.toExpr x e closed
    (tctx_extract_hasty_here_eq E L p.toExpr p.toExpr (uniqOwnership κ own) T rfl)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
