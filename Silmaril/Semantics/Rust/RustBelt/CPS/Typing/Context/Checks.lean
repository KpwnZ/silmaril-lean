module

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

-- A continuation receives the result entry and the exact residual context.
private theorem letpath_jump (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (own : Ownership GF) (T rest : TypeCtx GF) (k : Value)
    (extract : TypeCtxExtractHasty E L p own T rest) :
    let ret : ContCtxEntry GF := ⟨k, L, 1, fun args => .hasty args[0].toExpr own :: rest⟩
    (⊢ typedBody E L [ret] T (Expr.letIn (.named "bound") p (.app k.toExpr [.var "bound"]))) := by
  let ret : ContCtxEntry GF := ⟨k, L, 1, fun args => .hasty args[0].toExpr own :: rest⟩
  let jump := Expr.app k.toExpr [.var "bound"]
  change ⊢ typedBody E L [ret] T (Expr.letIn (.named "bound") p jump)
  have kClosed := closed_weaken _ k.closed (larger := ["bound"]) (by simp)
  have closed : jump.Closed ["bound"] := by
    simpa [jump, Expr.Closed, Expr.isClosed, Expr.areClosed] using kClosed
  iapply type_letpath E L [ret] T rest p own (.named "bound") jump closed extract
  iintro %v
  have bindValue : Expr.substBinder (.named "bound") v.toExpr jump = .app k.toExpr [v.toExpr] := by
    have fixed := subst_eq_self_of_closed _ "bound" v.toExpr k.closed (by simp)
    simp [jump, Expr.substBinder, Expr.subst, Expr.substEach, fixed]
  isimp only [bindValue]
  exact typed_body_jump E [ret] ret (Vector.singleton v) List.mem_cons_self

-- The jump requires the evaluated copy, the untouched frame, and the
-- original path entry, all under the original local context.
private theorem letpath_retains_copy (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (own : Ownership GF) (copy : OwnershipCopy own) (frame : TypeCtxEntry GF) (k : Value) :
    let T := [frame, TypeCtxEntry.hasty p own]
    let ret : ContCtxEntry GF := ⟨k, L, 1, fun args => .hasty args[0].toExpr own :: T⟩
    (⊢ typedBody E L [ret] T (Expr.letIn (.named "bound") p (.app k.toExpr [.var "bound"]))) :=
  letpath_jump E L p own _ _ k
    (copy_elem_of_tctx_incl E L _ p own copy (List.mem_cons_of_mem frame List.mem_cons_self))

private def literalOwn (n : Int) : Ownership GF := fun _ vs =>
  iprop(⌜vs = [.lit (.int n)]⌝)

-- Ownership projection of the frozen integer type.
private def intOwn : Ownership GF := fun _ vs =>
  iprop(⌜∃ n : Int, vs = [.lit (.int n)]⌝)

omit [TypeG GF] in
private theorem int_does_not_entail_literal (tid : NaInvPoolName) :
    ¬ (intOwn (GF := GF) tid [.lit (.int 38)] ⊢ literalOwn 37 tid [.lit (.int 38)]) := by
  intro reverse
  have ownsInt : ⊢ intOwn (GF := GF) tid [.lit (.int 38)] := by
    iunfold intOwn
    ipureintro
    exact ⟨38, rfl⟩
  have impossible : ([Value.lit (.int 38)] : List Value) = [.lit (.int 37)] :=
    UPred.pure_soundness (ownsInt.trans reverse)
  cases impossible

omit [TypeG GF] in
private theorem literal_copy (n : Int) : OwnershipCopy (literalOwn (GF := GF) n) := by
  intro tid vs
  unfold literalOwn
  infer_instance

private theorem literal_subtype_int (E : ExternalCtx) (L : LocalCtx) (n : Int) :
    OwnershipSubtype E L (literalOwn (GF := GF) n) intOwn 1 1 := by
  intro q
  iintro _ !> _
  isplitl []
  · ipureintro
    rfl
  simp only [literalOwn, intOwn]
  iintro !> %tid %vs %eq
  ipureintro
  exact ⟨n, eq⟩

-- The source entry is behind the supplied frame, and the continuation only
-- receives the converted ownership and residual entries.
private theorem letpath_consumes_subtype (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (n : Int) (front : TypeCtx GF) (k : Value) :
    let T := front ++ [.hasty p (literalOwn n)]
    let ret : ContCtxEntry GF := ⟨k, L, 1, fun args => .hasty args[0].toExpr intOwn :: front⟩
    (⊢ typedBody E L [ret] T (Expr.letIn (.named "bound") p (.app k.toExpr [.var "bound"]))) := by
  have extract := tctx_extract_hasty_frame E L p intOwn front
    (tctx_extract_hasty_here E L p p (literalOwn n) intOwn [] rfl (literal_subtype_int E L n))
  simpa only [List.append_nil] using letpath_jump E L p intOwn _ _ k extract

-- The continuation needs the converted value as well as the original path
-- at its stronger literal ownership, behind the untouched frame.
private theorem letpath_retains_subtype (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (n : Int) (front : TypeCtx GF) (k : Value) :
    let T := front ++ [.hasty p (literalOwn n)]
    let ret : ContCtxEntry GF := ⟨k, L, 1, fun args => .hasty args[0].toExpr intOwn :: T⟩
    (⊢ typedBody E L [ret] T (Expr.letIn (.named "bound") p (.app k.toExpr [.var "bound"]))) :=
  letpath_jump E L p intOwn _ _ k (tctx_extract_hasty_frame E L p intOwn front
    (tctx_extract_hasty_here_copy_subtype E L p p (literalOwn n) intOwn [] rfl
      (literal_copy n) (literal_subtype_int E L n)))

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
