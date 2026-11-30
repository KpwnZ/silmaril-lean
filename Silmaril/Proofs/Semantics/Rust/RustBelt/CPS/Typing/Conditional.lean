module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Iris.ProgramLogic.Lifting

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed
open Iris Iris.BI Iris.Std Iris.ProgramLogic

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem wp_case_literal {tag : Int} {branches : List Expr} {result : Expr}
    (nonnegative : 0 ≤ tag) (lookup : branches[tag.toNat]? = some result)
    (post : Value → IProp GF) :
    (▷ WP result {{ post }}) ⊢ WP (Expr.case (.lit (.int tag)) branches) {{ post }} := by
  letI : Inhabited Heap := ⟨Heap.empty⟩
  have base (heap : Heap) : BaseStep.Reducible (Expr.case (.lit (.int tag)) branches, heap) :=
    ⟨[], result, heap, [], rfl, .control (.case nonnegative lookup)⟩
  refine .trans ?_ (wp_lift_pure_det_step_no_fork (E := ⊤) (s := .NotStuck) ⊤
    (e₂ := result) (fun heap => EctxLanguage.primStep_reducible_of_baseStep_reducible (base heap)) ?_)
  · iintro H
    iapply step_fupd_intro LawfulSet.subset_refl
    inext
    iintro _
    iexact H
  · intro heap obs e next children prim
    obtain ⟨hobs, head⟩ := EctxLanguage.baseStep_of_primStep_of_baseStep_reducible (base heap) prim
    cases head with
    | control step =>
      cases step with
      | case _ found => exact ⟨hobs, rfl, Option.some.inj (found.symm.trans lookup), rfl⟩

theorem type_if (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF) (T : TypeCtx GF)
    (p yes no : Expr) (mem : .hasty p boolOwnership ∈ T) :
    typedBody E L C T yes ⊢ typedBody E L C T no -∗ typedBody E L C T (.case p [no, yes]) := by
  have bind (post : Value → IProp GF) :
      WP p {{ v, WP (Expr.case v.toExpr [no, yes]) {{ post }} }} ⊢
        WP (Expr.case p [no, yes]) {{ post }} :=
    wp_bind (EvContext.fill ([.case [no, yes]] : Context))
  iunfold typedBody
  iintro Hyes Hno %tid #HLft #HE Hpool HL HC HT
  iapply fupd_wp
  isimp only [← local_ctx_at_one L] at HL
  imod copy_elem_of_tctx_incl E L T p boolOwnership boolLayout.own_copy mem tid 1 $$
    HLft HE HL HT with ⟨HL, Hcontents⟩
  isimp only [local_ctx_at_one L] at HL
  isimp only [typeCtx] at Hcontents
  icases Hcontents with ⟨Hcond, HT⟩
  imodintro
  iapply bind
  iapply wp_hasty ⊤ tid p boolOwnership _ $$ Hcond
  iintro %v _
  iunfold boolOwnership
  iintro %shape
  rcases shape with hz | ho
  · have eq := (List.cons.inj hz).1
    subst v
    isimp only [Value.toExpr]
    iapply wp_case_literal (tag := 0) (branches := [no, yes]) (result := no) (by decide) rfl
    inext
    iapply Hno $$ %tid HLft HE Hpool HL HC HT
  · have eq := (List.cons.inj ho).1
    subst v
    isimp only [Value.toExpr]
    iapply wp_case_literal (tag := 1) (branches := [no, yes]) (result := yes) (by decide) rfl
    inext
    iapply Hyes $$ %tid HLft HE Hpool HL HC HT

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
