module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Borrow.Client.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Borrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.ProductLoanClient

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.ProductLoanClient CPS.Typing.Shared
open Iris Iris.BI Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem write_end (κ : Lft) (L : LocalCtx) (p : Expr) (n : Int) (k : Value)
    (frame : TypeCtxEntry GF) (T : TypeCtx GF)
    (take : let product := packedProduct (fields (GF := GF))
      TypeCtxExtractHasty [] ((κ, []) :: L) p (uniqueProductPointer κ product) T
        [frame, .blocked p κ (ownProductPointer 3 product)]) :
    let product := packedProduct (fields (GF := GF))
    let owner := ownProductPointer 3 product
    let ret : ContCtxEntry GF := ⟨k, L, 0, fun _ => [frame, .hasty p owner]⟩
    (⊢ typedBody [] ((κ, []) :: L) [ret] T (splitWriteMergeEnd p n k)) := by
  let live : LocalCtx := (κ, []) :: L
  let types := fields (GF := GF)
  let product := packedProduct types
  let owner := ownProductPointer 3 product
  let ret : ContCtxEntry GF := ⟨k, L, 0, fun _ => [frame, .hasty p owner]⟩
  let whole : TypeCtxEntry GF := .hasty p (uniqueProductPointer κ product)
  let blocked : TypeCtxEntry GF := .blocked p κ owner
  let recovered : TypeCtxEntry GF := .hasty p owner
  let field := productOffsetPath p 2
  let ptr := uniqueProductPointer (GF := GF) κ
  let first : TypeCtxEntry GF := .hasty (productOffsetPath p 0) (ptr prefixField)
  let unit : TypeCtxEntry GF := .hasty field (ptr packedUnit)
  let target : TypeCtxEntry GF := .hasty field (ptr integerField)
  let rest := [first, unit, frame, blocked]
  let jump := Expr.app k.toExpr []
  let tail := Expr.letIn .anon endLifetimeExpr jump
  have closedJump : jump.Closed [] := by
    simpa [jump, Expr.Closed, Expr.isClosed, Expr.areClosed] using k.closed
  have closedTail : tail.Closed [] := by
    simp [tail, jump, endLifetimeExpr, Expr.letIn, Expr.Closed, Expr.isClosed, Expr.areClosed,
      Binder.names, Binder.name?, List.filterMap, k.closed]
  have dropDead : TypeCtxIncl [] L [whole, frame, recovered] [frame, recovered] := by
    intro tid q
    simp only [typeCtx]
    iintro _ _ HL ⟨_, Hframe, Howner, _⟩
    imodintro
    iframe HL Hframe Howner
  have finish : ⊢ typedBody [] L [ret] [whole, frame, recovered] jump :=
    (typed_body_jump [] [ret] ret #v[] List.mem_cons_self).trans
      (typed_body_tctx_incl [] L [ret] dropDead jump)
  have ended : ⊢ typedBody [] live [ret] [whole, frame, blocked] tail :=
    finish.trans (type_endlft [] L [ret] [whole, frame, blocked] [whole, frame, recovered]
      κ [] jump closedJump (by dsimp [whole, blocked, recovered]; infer_instance))
  have merge : TypeCtxExtractHasty [] live p (ptr product) (target :: rest) [frame, blocked] := by
    apply tctx_extract_merge_uniq_prod [] live p κ types _ [frame, blocked] (by simp [types, fields])
    refine ⟨[target, unit, frame, blocked], ?_, [target, frame, blocked], ?_, [frame, blocked], ?_, rfl⟩
    · exact tctx_extract_hasty_further [] live _ _ target
        (tctx_extract_hasty_here_eq [] live _ _ _ _ rfl)
    · exact tctx_extract_hasty_further [] live _ _ target
        (tctx_extract_hasty_here_eq [] live _ _ _ _ rfl)
    · exact tctx_extract_hasty_here_eq [] live _ _ _ _ rfl
  have merged : ⊢ typedBody [] live [ret] (target :: rest) tail :=
    ended.trans (typed_body_tctx_incl [] live [ret] merge tail)
  have choose : TypeCtxExtractHasty [] live field (ptr integerField)
      (hastyPtrOffsets p ptr types 0) [first, unit] :=
    tctx_extract_hasty_further [] live _ _ first (tctx_extract_hasty_further [] live _ _ unit
      (tctx_extract_hasty_here_eq [] live _ _ _ _ rfl))
  have split : TypeCtxExtractHasty [] live field (ptr integerField) [whole, frame, blocked] rest :=
    tctx_extract_split_uniq_prod [] live p field κ types (ptr integerField)
      [frame, blocked] [first, unit] choose
  let rhs := Expr.lit (.int n)
  have literal : TypeCtxExtractCtx [] live [.hasty rhs integerOwnership] rest rest := by
    intro tid q
    iintro _ _ HL Hrest
    imodintro
    have shape : typeCtx tid ([.hasty rhs integerOwnership] ++ rest) =
        iprop(typeCtxEntry tid (.hasty rhs integerOwnership) ∗ typeCtx tid rest) := rfl
    isimp only [shape]
    iframe HL Hrest
    iapply (tctx_hasty_val' tid rhs (.lit (.int n)) integerOwnership rfl).mpr
    iunfold integerOwnership
    ipureintro
    exact ⟨n, rfl⟩
  have extract := tctx_extract_ctx_hasty [] live field (ptr integerField) split literal
  have alive : LocalLifetimeAlive (GF := GF) [] live κ :=
    lctx_lft_alive_local [] live κ [] List.mem_cons_self (by simp)
  have written : ⊢ typedBody [] live [ret] [whole, frame, blocked] (splitWriteMergeEnd p n k) :=
    merged.trans (type_assign_uniq_extract [] live [ret] [whole, frame, blocked] rest κ
      integerOwnership integer_ownership_has_size alive field rhs tail closedTail extract)
  exact written.trans (typed_body_tctx_incl [] live [ret] take (splitWriteMergeEnd p n k))

theorem registered_product_write_end (κ : Lft) (L : LocalCtx) (p : Expr) (n : Int) (k : Value)
    (frame : TypeCtxEntry GF) :
    let product := packedProduct (fields (GF := GF))
    let owner := ownProductPointer 3 product
    let ret : ContCtxEntry GF := ⟨k, L, 0, fun _ => [frame, .hasty p owner]⟩
    (⊢ typedBody [] ((κ, []) :: L) [ret]
      [frame, .hasty p (uniqueProductPointer κ product), .blocked p κ owner] (splitWriteMergeEnd p n k)) := by
  apply write_end
  exact tctx_extract_hasty_further [] _ p _ frame (tctx_extract_hasty_here_eq [] _ p p _ _ rfl)

theorem borrow_product_write_end (κ : Lft) (L : LocalCtx) (p : Expr) (n : Int) (k : Value)
    (frame : TypeCtxEntry GF) :
    let product := packedProduct (fields (GF := GF))
    let owner := ownProductPointer 3 product
    let ret : ContCtxEntry GF := ⟨k, L, 0, fun _ => [frame, .hasty p owner]⟩
    (⊢ typedBody [] ((κ, []) :: L) [ret]
      [frame, .hasty p owner] (splitWriteMergeEnd p n k)) := by
  apply write_end
  exact tctx_extract_hasty_further [] _ p _ frame (Borrow.tctx_borrow [] _ p 3 _ _ κ)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.ProductLoanClient
