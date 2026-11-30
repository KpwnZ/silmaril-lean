module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Unique.Client.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Unique.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.Borrow CPS.Typing.Shared
open Iris Iris.BI Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem case_client (κ : Lft) (L : LocalCtx) (p : Expr) (n : Int)
    (k : Value) (frame : TypeCtxEntry GF) (T : TypeCtx GF)
    (take : let sum := packedSum (uniqueCaseVariants (GF := GF))
      TypeCtxExtractHasty [] ((κ, []) :: L) p (uniqOwnership κ sum.own) T
        [frame, .blocked p κ (ownPtrOwnership 3 sum.size sum.own)]) :
    let sum := packedSum (uniqueCaseVariants (GF := GF))
    let owner := ownPtrOwnership 3 sum.size sum.own
    let ret : ContCtxEntry GF := ⟨k, L, 0, fun _ => [frame, .hasty p owner]⟩
    (⊢ typedBody [] ((κ, []) :: L) [ret] T (uniqueSumCaseClient p n k)) := by
  let types := uniqueCaseVariants (GF := GF)
  let sum := packedSum types
  let owner := ownPtrOwnership 3 sum.size sum.own
  let rest : TypeCtx GF := [frame, .blocked p κ owner]
  let ret : ContCtxEntry GF := ⟨k, L, 0, fun _ => [frame, .hasty p owner]⟩
  let live : LocalCtx := (κ, []) :: L
  let jump := Expr.app k.toExpr []
  have closedJump : jump.Closed [] := by
    simpa [jump, Expr.Closed, Expr.isClosed, Expr.areClosed] using k.closed
  have closedEnd : (uniqueSumCaseEnd k).Closed [] := by
    simpa [uniqueSumCaseEnd, endLifetimeExpr, Expr.letIn, Expr.Closed, Expr.isClosed, Expr.areClosed,
      Binder.names, Binder.name?, List.filterMap] using k.closed
  have unblock : UnblockTctx κ rest [frame, .hasty p owner] := by
    dsimp [rest]
    infer_instance
  have ended : ⊢ typedBody [] live [ret] rest (uniqueSumCaseEnd k) :=
    (typed_body_jump [] [ret] ret #v[] List.mem_cons_self).trans
      (type_endlft [] L [ret] rest [frame, .hasty p owner] κ [] jump closedJump unblock)
  -- Release the temporary reference handle. The blocked owner still holds the
  -- registry inheritance wand, which the lifetime end uses to recover the cells.
  have finish (entry : TypeCtxEntry GF) :
      ⊢ typedBody [] live [ret] (entry :: rest) (uniqueSumCaseEnd k) := by
    have forget : TypeCtxIncl [] live (entry :: rest) rest := by
      intro tid q
      isimp only [typeCtx]
      iintro _ _ HL ⟨_, Hrest⟩
      imodintro
      iframe HL Hrest
    exact ended.trans (typed_body_tctx_incl [] live [ret] forget (uniqueSumCaseEnd k))
  have alive : LocalLifetimeAlive (GF := GF) [] live κ :=
    lctx_lft_alive_local [] live κ [] List.mem_cons_self (by simp)
  let payload := TypeCtxEntry.hasty (sumPayloadPath p) (uniqOwnership κ (integerOwnership (GF := GF)))
  let rhs := Expr.lit (.int n)
  let rhsEntry := TypeCtxEntry.hasty rhs (integerOwnership (GF := GF))
  have assign : TypeCtxExtractCtx [] live [payload, rhsEntry] (payload :: rest) rest := by
    intro tid q
    isimp only [List.cons_append, List.nil_append, typeCtx]
    iintro _ _ HL ⟨Hp, Hrest⟩
    imodintro
    iframe HL Hp Hrest
    iapply (tctx_hasty_val' tid rhs (.lit (.int n)) integerOwnership rfl).mpr
    iunfold integerOwnership
    ipureintro
    exact ⟨n, rfl⟩
  have short : ⊢ typedBody [] live [ret] (payload :: rest) (uniqueSumCaseWrite p n k) :=
    (finish payload).trans (type_assign_uniq_extract [] live [ret] _ rest κ integerOwnership
      integer_ownership_has_size alive (sumPayloadPath p) rhs (uniqueSumCaseEnd k) closedEnd assign)
  have branches : List.Forall₂ (fun ty e =>
      (⊢ typedBody [] live [ret] (.hasty (sumPayloadPath p) (uniqOwnership κ ty.own) :: rest) e) ∨
      (⊢ typedBody [] live [ret] (.hasty p (uniqOwnership κ sum.own) :: rest) e))
      types [uniqueSumCaseWrite p n k, uniqueSumCaseEnd k] :=
    .cons (Or.inl short) (.cons (Or.inr (finish (.hasty p (uniqOwnership κ sum.own)))) .nil)
  exact type_case_uniq [] live [ret] T rest p κ types _ take alive branches

theorem case_unique_write_end (κ : Lft) (L : LocalCtx) (p : Expr)
    (n : Int) (k : Value) (frame : TypeCtxEntry GF) :
    let sum := packedSum (uniqueCaseVariants (GF := GF))
    let owner := ownPtrOwnership 3 sum.size sum.own
    let ret : ContCtxEntry GF := ⟨k, L, 0, fun _ => [frame, .hasty p owner]⟩
    (⊢ typedBody [] ((κ, []) :: L) [ret]
      [frame, .hasty p (uniqOwnership κ sum.own), .blocked p κ owner]
      (uniqueSumCaseClient p n k)) := by
  apply case_client
  exact tctx_extract_hasty_further [] _ p _ frame (tctx_extract_hasty_here_eq [] _ p p _ _ rfl)

theorem borrow_case_unique_write_end (κ : Lft) (L : LocalCtx) (p : Expr)
    (n : Int) (k : Value) (frame : TypeCtxEntry GF) :
    let sum := packedSum (uniqueCaseVariants (GF := GF))
    let owner := ownPtrOwnership 3 sum.size sum.own
    let ret : ContCtxEntry GF := ⟨k, L, 0, fun _ => [frame, .hasty p owner]⟩
    (⊢ typedBody [] ((κ, []) :: L) [ret]
      [frame, .hasty p owner]
      (uniqueSumCaseClient p n k)) := by
  apply case_client
  exact tctx_extract_hasty_further [] _ p _ frame (tctx_borrow [] _ p 3 _ _ κ)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
