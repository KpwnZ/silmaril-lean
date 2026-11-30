module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Iris.ProgramLogic.Lifting

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing
open Iris Iris.BI Iris.Std Iris.ProgramLogic Lifetime

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

theorem unblock_tctx_nil (κ : Lft) : UnblockTctx (GF := GF) κ [] [] := ⟨by
  intro tid
  iintro _ HT
  imodintro
  iexact HT⟩

theorem unblock_tctx_cons (κ : Lft) (x : TypeCtxEntry GF) {T U : TypeCtx GF}
    (tail : UnblockTctx κ T U) : UnblockTctx κ (x :: T) (x :: U) := ⟨by
  intro tid
  simp only [typeCtx]
  iintro Hd ⟨Hx, HT⟩
  imod tail.unblock_tctx tid $$ Hd HT with HU
  imodintro
  iframe Hx HU⟩

theorem unblock_tctx_cons_unblock (κ : Lft) (p : Expr) (own : Ownership GF) {T U : TypeCtx GF}
    (tail : UnblockTctx κ T U) : UnblockTctx κ (.blocked p κ own :: T) (.hasty p own :: U) := ⟨by
  intro tid
  have head := Borrow.unblock_tctx_head tid p κ own U
  simp only [typeCtx] at head ⊢
  iintro #Hd ⟨Hx, HT⟩
  imod tail.unblock_tctx tid $$ Hd HT with HU
  iapply head $$ Hd [$Hx $HU]⟩

theorem unblock_tctx_entries (κ : Lft) (T : TypeCtx GF) : UnblockTctx κ T (unblockEntries κ T) := by
  induction T with
  | nil => exact unblock_tctx_nil κ
  | cons x T tail =>
    cases x with
    | hasty p own => exact unblock_tctx_cons κ (.hasty p own) tail
    | blocked p κ' own =>
      by_cases h : intersectionKey κ' = intersectionKey κ
      · have eq : κ' = κ := by
          simpa only [intersectionKey_spec] using congrArg ListPerm.ofList h
        subst κ'
        simp only [unblockEntries]
        exact unblock_tctx_cons_unblock κ p own tail
      · simp only [unblockEntries, ite_eq_right h]
        exact unblock_tctx_cons κ (.blocked p κ' own) tail

private theorem wp_end_lifetime (post : Value → IProp GF) :
    (▷ post (.lit .poison)) ⊢ WP endLifetimeExpr @ (∅ : CoPset) {{ post }} := by
  letI : Inhabited Heap := ⟨Heap.empty⟩
  have base (heap : Heap) : BaseStep.Reducible (endLifetimeExpr, heap) :=
    ⟨[], .lit .poison, heap, [], rfl, .control (.beta (by simp [Expr.toValue]) rfl rfl)⟩
  refine Entails.trans ?_ (wp_lift_pure_det_step_no_fork (E := (∅ : CoPset)) (s := .NotStuck) ∅
    (e₂ := Expr.lit .poison) (fun heap => EctxLanguage.primStep_reducible_of_baseStep_reducible (base heap)) ?_)
  · iintro H
    iapply step_fupd_intro LawfulSet.subset_refl
    inext
    iintro _
    iapply wp_value (show Language.IntoVal (Expr.lit .poison) (Value.lit .poison) from ⟨rfl⟩)
    iexact H
  · intro heap obs result next children prim
    obtain ⟨hobs, step⟩ := EctxLanguage.baseStep_of_primStep_of_baseStep_reducible (base heap) prim
    unfold endLifetimeExpr Expr.letIn at step
    cases step with
    | control step =>
      cases step with
      | beta _ _ eq => exact ⟨hobs, rfl, (Option.some.inj eq).symm, rfl⟩

theorem type_endlft (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF) (T U : TypeCtx GF)
    (κ : Lft) (parents : List Lft) (e : Expr) (closed : e.Closed []) (unblock : UnblockTctx κ T U) :
    typedBody E L C U e ⊢ typedBody E ((κ, parents) :: L) C T (.letIn .anon endLifetimeExpr e) := by
  let next := Value.recursive .anon [.anon] e closed
  have bind (post : Value → IProp GF) :
      WP endLifetimeExpr {{ w, WP (Expr.app next.toExpr [w.toExpr]) {{ post }} }} ⊢
        WP (Expr.letIn .anon endLifetimeExpr e) {{ post }} :=
    wp_bind (EvContext.fill ([.appR next [] []] : Context))
  iunfold typedBody
  isimp only [localCtx, localLifetime]
  iintro Hbody %tid HLft HE Hpool ⟨⟨%fresh, %shape, Htok, #Hend⟩, HL⟩ HC HT
  ihave Hdeath : (|={⊤}[∅]▷=> lft_dead G.atomicName fresh) $$ [Htok]
  · iapply step_fupd_mask_mono LawfulSet.subset_refl CoPset.subseteq_top
    iapply Hend $$ Htok
  iapply bind
  iapply wp_step_fupd (E₁ := ⊤) (E₂ := ∅) (e := endLifetimeExpr) rfl LawfulSet.empty_subset $$ Hdeath
  iapply wp_end_lifetime
  inext
  iintro Hdead
  ihave HdeadScope : lft_dead G.atomicName κ $$ [Hdead]
  · rw [shape]
    iapply (lft_dead_or G.atomicName (List.foldr lft_intersect static parents) fresh).mp
    iright
    iexact Hdead
  imod unblock.unblock_tctx tid $$ HdeadScope HT with HU
  imodintro
  isimp only [next]
  iapply wp_rec_one .anon .anon e closed (.lit .poison)
  inext
  have reduce : unaryBody .anon .anon e (.lit .poison) = e := rfl
  isimp only [reduce]
  iapply Hbody $$ %tid HLft HE Hpool HL HC HU

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
