module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Exclusive
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Conditional.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Boxed.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms
import Iris.ProgramLogic.Lifting

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.RefCell
open Iris Iris.BI Iris.ProgramLogic Iris.Std Lifetime
open Operational (Location)
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [G : TypeG GF] [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

omit [ElemG GF (constOF RefCellGhost)] in
private theorem wp_count_test (z : Int) (post : Value → IProp GF) :
    (▷ post (.lit (.int (if z = 0 then 1 else 0)))) ⊢
      WP (Expr.binOp .eq (.lit (.int z)) (.lit (.int 0))) {{ post }} := by
  let r := if z = 0 then (1 : Int) else 0
  letI : Inhabited Heap := ⟨Heap.empty⟩
  have step (heap : Heap) : BinOpEval heap .eq (.int z) (.int 0) (.int r) := by
    by_cases zero : z = 0
    · subst z
      exact .eqTrue (.intRefl 0)
    · simpa [r, zero] using (BinOpEval.eqFalse (heap := heap) (.intNe zero))
  have det {heap : Heap} {val : Operational.Literal}
      (evaluation : BinOpEval heap .eq (.int z) (.int 0) val) : val = .int r := by
    cases evaluation with
    | eqTrue equal =>
      cases equal
      rfl
    | eqFalse unequal =>
      cases unequal with
      | intNe hn => simp [r, hn]
  have base (heap : Heap) : BaseStep.Reducible (Expr.binOp .eq (.lit (.int z)) (.lit (.int 0)), heap) :=
    ⟨[], .lit (.int r), heap, [], rfl, .binOp (step heap)⟩
  refine .trans ?_ (wp_lift_pure_det_step_no_fork (E := ⊤) (s := .NotStuck) ⊤
    (e₂ := .lit (.int r)) (fun heap => EctxLanguage.primStep_reducible_of_baseStep_reducible (base heap)) ?_)
  · iintro H
    iapply step_fupd_intro LawfulSet.subset_refl
    inext
    iintro _
    iapply wp_value (show Language.IntoVal (Expr.lit (.int r)) (Value.lit (.int r)) from ⟨rfl⟩)
    iexact H
  · intro heap obs result next children h
    obtain ⟨hobs, head⟩ := EctxLanguage.baseStep_of_primStep_of_baseStep_reducible (base heap) h
    cases head with
    | control step => cases step
    | binOp evaluation => exact ⟨hobs, rfl, congrArg Expr.lit (det evaluation), rfl⟩

omit [ElemG GF (constOF RefCellGhost)] in
private theorem wp_count_case (z : Int) (success busy : Expr) (post : Value → IProp GF) :
    (▷ ▷ WP (if z = 0 then success else busy) {{ post }}) ⊢
      WP (Expr.case (.binOp .eq (.lit (.int z)) (.lit (.int 0))) [busy, success]) {{ post }} := by
  iintro H
  have bind : WP (Expr.binOp .eq (.lit (.int z)) (.lit (.int 0))) {{ v,
      WP (Expr.case v.toExpr [busy, success]) {{ post }} }} ⊢
      WP (Expr.case (.binOp .eq (.lit (.int z)) (.lit (.int 0))) [busy, success]) {{ post }} :=
    wp_bind (EvContext.fill ([.case [busy, success]] : Context))
  iapply bind
  iapply wp_count_test
  inext
  by_cases zero : z = 0
  · have tag : (if z = 0 then (1 : Int) else 0) = 1 := by simp [zero]
    have branch : (if z = 0 then success else busy) = success := by simp [zero]
    isimp only [branch] at H
    isimp only [tag, Value.toExpr]
    iapply wp_case_literal (result := success) (by decide : (0 : Int) ≤ 1) rfl post $$ H
  · have tag : (if z = 0 then (1 : Int) else 0) = 0 := by simp [zero]
    have branch : (if z = 0 then success else busy) = busy := by simp [zero]
    isimp only [branch] at H
    isimp only [tag, Value.toExpr]
    iapply wp_case_literal (result := busy) (by decide : (0 : Int) ≤ 0) rfl post $$ H

private theorem wp_refcell_acquire_count_state (tid : NaInvPoolName) (l : Location)
    (γ : GName) (α β : Lft) (ty : PackedType GF) (s : RefCellState) (q : Qp) (F : CoPset)
    (success busy : Expr) (successClosed : success.Closed []) (busyClosed : busy.Closed [])
    (post : Value → IProp GF) :
    ⊢ lftCtx -∗ ▷ mapsto l 1 (.lit (.int (stateCount s))) -∗ ▷ countAuthority γ s -∗
      ▷ refcellBranch tid l β ty s -∗
      NonAtomicInvariant.own tid (F \ ↑refcellInvN) -∗
      (▷ refcellInvariant tid l γ β ty -∗ NonAtomicInvariant.own tid (F \ ↑refcellInvN) ={⊤}=∗
        lft_tok G.atomicName q α ∗ NonAtomicInvariant.own tid F) -∗
      ((⌜stateCount s = 0⌝ -∗ ∀ ν, exclusiveLoan tid l γ β ν ty -∗ lft_tok G.atomicName q α -∗
        NonAtomicInvariant.own tid F -∗ WP success {{ post }}) ∧
      (lft_tok G.atomicName q α -∗ NonAtomicInvariant.own tid F -∗ WP busy {{ post }})) -∗
      WP (acquireCountThen l success busy) {{ post }} := by
  let yes := Expr.letIn .anon (acquireCountStore l) success
  let test := Expr.case (.binOp .eq (.var "n") (.lit (.int 0))) [busy, yes]
  have testClosed : test.Closed ["n"] := by
    have s := closed_weaken _ successClosed (larger := ["n"]) (by simp)
    have b := closed_weaken _ busyClosed (larger := ["n"]) (by simp)
    simp [test, yes, acquireCountStore, Expr.letIn, Expr.Closed, Expr.isClosed, Expr.areClosed,
      Binder.names, Binder.name?, List.filterMap] at s b ⊢
    exact ⟨b, s⟩
  iintro #HLft Hcount Hauth Hbranch Hpool Hclose Harms
  iunfold acquireCountThen
  iapply wp_spawn_let (.named "n") _ test testClosed
  ihave Hread := wp_read_na (GF := GF) ⊤ l 1 (.lit (.int (stateCount s))) $$ Hcount
  iapply wp_wand $$ Hread
  iintro %w ⟨%eq, Hcount⟩
  subst w
  inext
  have subst : Expr.substBinder (.named "n") (.lit (.int (stateCount s))) test =
      Expr.case (.binOp .eq (.lit (.int (stateCount s))) (.lit (.int 0))) [busy, yes] := by
    have y : yes.Closed [] := by
      simpa [yes, acquireCountStore, Expr.letIn, Expr.Closed, Expr.isClosed, Expr.areClosed,
        Binder.names, Binder.name?, List.filterMap] using successClosed
    have stable (body : Expr) (h : body.Closed []) :
        body.subst "n" (.lit (.int (stateCount s))) = body :=
      subst_eq_self_of_closed _ _ _ h (by simp)
    simp [test, Expr.substBinder, Expr.subst, Expr.substEach, stable _ y, stable _ busyClosed]
  isimp only [show (Value.lit (.int (stateCount s))).toExpr = .lit (.int (stateCount s)) from rfl, subst]
  iapply wp_count_case
  inext
  inext
  by_cases zero : stateCount s = 0
  · have idle := (state_count_eq_zero s).mp zero
    subst s
    have branch : (if stateCount none = 0 then yes else busy) = yes := rfl
    isimp only [branch, yes]
    iapply wp_spawn_let .anon _ success successClosed
    ihave Hwrite := wp_refcell_acquire_zero tid l γ β ty ⊤ CoPset.subseteq_top $$ HLft [Hcount Hauth Hbranch]
    · inext
      iunfold refcellIdle
      isimp only [refcellBranch] at Hbranch
      isimp only [stateCount] at Hcount
      iframe Hcount Hauth Hbranch
    iapply wp_wand $$ Hwrite
    iintro %_ ⟨_, %ν, Hinv, Hloan⟩
    inext
    iunfold Expr.substBinder
    iapply fupd_wp
    imod Hclose $$ [Hinv] Hpool with ⟨Htok, Hpool⟩
    · iapply later_intro $$ Hinv
    imodintro
    ihave Hyes := and_elim_l $$ Harms
    iapply Hyes $$ %(show stateCount none = 0 from rfl) %ν Hloan Htok Hpool
  · have branch : (if stateCount s = 0 then yes else busy) = busy := by simp [zero]
    isimp only [branch]
    iapply fupd_wp
    imod Hclose $$ [Hcount Hauth Hbranch] Hpool with ⟨Htok, Hpool⟩
    · inext
      iunfold refcellInvariant
      iexists s
      iframe Hcount Hauth Hbranch
    imodintro
    ihave Hno := and_elim_r $$ Harms
    iapply Hno $$ Htok Hpool

theorem wp_refcell_acquire_count_open (tid : NaInvPoolName) (l : Location)
    (γ : GName) (α β : Lft) (ty : PackedType GF) (q : Qp) (F : CoPset)
    (success busy : Expr) (successClosed : success.Closed []) (busyClosed : busy.Closed [])
    (post : Value → IProp GF) :
    ⊢ lftCtx -∗ ▷ refcellInvariant tid l γ β ty -∗
      NonAtomicInvariant.own tid (F \ ↑refcellInvN) -∗
      (▷ refcellInvariant tid l γ β ty -∗ NonAtomicInvariant.own tid (F \ ↑refcellInvN) ={⊤}=∗
        lft_tok G.atomicName q α ∗ NonAtomicInvariant.own tid F) -∗
      ((∀ ν, exclusiveLoan tid l γ β ν ty -∗ lft_tok G.atomicName q α -∗
        NonAtomicInvariant.own tid F -∗ WP success {{ post }}) ∧
      (lft_tok G.atomicName q α -∗ NonAtomicInvariant.own tid F -∗ WP busy {{ post }})) -∗
      WP (acquireCountThen l success busy) {{ post }} := by
  iintro #HLft Hinv Hpool Hclose Harms
  iunfold refcellInvariant at Hinv
  icases Hinv with ⟨%s, Hcount, Hauth, Hbranch⟩
  iapply wp_refcell_acquire_count_state tid l γ α β ty s q F success busy successClosed busyClosed post $$
    HLft Hcount Hauth Hbranch Hpool Hclose [Harms]
  isplit
  · iintro _
    iapply and_elim_l $$ Harms
  · iapply and_elim_r $$ Harms

theorem wp_refcell_acquire_count_busy_open (tid : NaInvPoolName) (l : Location)
    (γ : GName) (α β : Lft) (ty : PackedType GF) (s : RefCellState) (nonzero : stateCount s ≠ 0)
    (q : Qp) (F : CoPset) (success busy : Expr)
    (successClosed : success.Closed []) (busyClosed : busy.Closed []) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ ▷ mapsto l 1 (.lit (.int (stateCount s))) -∗ ▷ countAuthority γ s -∗
      ▷ refcellBranch tid l β ty s -∗ NonAtomicInvariant.own tid (F \ ↑refcellInvN) -∗
      (▷ refcellInvariant tid l γ β ty -∗ NonAtomicInvariant.own tid (F \ ↑refcellInvN) ={⊤}=∗
        lft_tok G.atomicName q α ∗ NonAtomicInvariant.own tid F) -∗
      (lft_tok G.atomicName q α -∗ NonAtomicInvariant.own tid F -∗ WP busy {{ post }}) -∗
      WP (acquireCountThen l success busy) {{ post }} := by
  iintro #HLft Hcount Hauth Hbranch Hpool Hclose Hno
  iapply wp_refcell_acquire_count_state tid l γ α β ty s q F success busy successClosed busyClosed post $$
    HLft Hcount Hauth Hbranch Hpool Hclose [Hno]
  isplit
  · iintro %zero
    exact (nonzero zero).elim
  · iexact Hno

theorem wp_refcell_acquire_count (tid : NaInvPoolName) (l : Location) (γ : GName) (β : Lft)
    (ty : PackedType GF) (q : Qp) (F : CoPset) (hF : ↑refcellInvN ⊆ F)
    (success busy : Expr) (successClosed : success.Closed []) (busyClosed : busy.Closed [])
    (post : Value → IProp GF) :
    ⊢ lftCtx -∗ naBorrow β tid refcellInvN (refcellInvariant tid l γ β ty) -∗
      lft_tok G.atomicName q β -∗ NonAtomicInvariant.own tid F -∗
      (∀ ν, exclusiveLoan tid l γ β ν ty -∗ lft_tok G.atomicName q β -∗
        NonAtomicInvariant.own tid F -∗ WP success {{ post }}) -∗
      (lft_tok G.atomicName q β -∗ NonAtomicInvariant.own tid F -∗ WP busy {{ post }}) -∗
      WP (acquireCountThen l success busy) {{ post }} := by
  iintro #HLft #Hview Htok Hpool Hyes Hno
  iapply fupd_wp
  imod na_bor_acc β tid refcellInvN (refcellInvariant tid l γ β ty) q ⊤ F
    CoPset.subseteq_top CoPset.subseteq_top hF $$ HLft Hview Htok Hpool with ⟨Hinv, Hpool, Hclose⟩
  imodintro
  iapply wp_refcell_acquire_count_open tid l γ β β ty q F success busy successClosed busyClosed post $$
    HLft Hinv Hpool Hclose [Hyes Hno]
  isplit
  · iexact Hyes
  · iexact Hno

theorem wp_refcell_release_count (tid : NaInvPoolName) (l : Location) (γ : GName) (β ν : Lft)
    (ty : PackedType GF) (q : Qp) (F : CoPset) (hF : ↑refcellInvN ⊆ F)
    (tail : Expr) (closed : tail.Closed []) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ naBorrow β tid refcellInvN (refcellInvariant tid l γ β ty) -∗
      lft_tok G.atomicName q β -∗ NonAtomicInvariant.own tid F -∗
      lft_tok G.atomicName 1 ν -∗ writerFragment γ ν -∗
      (lft_tok G.atomicName q β -∗ NonAtomicInvariant.own tid F -∗ WP tail {{ post }}) -∗
      WP (releaseCountThen l tail) {{ post }} := by
  iintro #HLft #Hview Htok Hpool Hν Hfrag Hnext
  iapply fupd_wp
  imod na_bor_acc β tid refcellInvN (refcellInvariant tid l γ β ty) q ⊤ F
    CoPset.subseteq_top CoPset.subseteq_top hF $$ HLft Hview Htok Hpool with ⟨Hinv, Hpool, Hclose⟩
  imodintro
  iapply wp_refcell_release_count_open tid l γ β ν ty tail closed post $$ Hinv Hν Hfrag [Hpool Hclose Hnext]
  iintro Hidle
  iapply fupd_wp
  imod Hclose $$ [Hidle] Hpool with ⟨Htok, Hpool⟩
  · inext
    iunfold refcellIdle at Hidle
    iunfold refcellInvariant
    iexists (none : RefCellState)
    isimp only [stateCount, refcellBranch]
    iexact Hidle
  imodintro
  iapply Hnext $$ Htok Hpool

theorem refmut_from_exclusive_loan (α β ν : Lft) (tid : NaInvPoolName) (l : Location) (γ : GName)
    (ty : PackedType GF) :
    ⊢ lft_incl G.atomicName α β -∗ naBorrow β tid refcellInvN (refcellInvariant tid l γ β ty) -∗
      exclusiveLoan tid l γ β ν ty -∗
      refmutOwnership α ty tid [.lit (.loc (l.shift 1)), .lit (.loc l)] := by
  iunfold exclusiveLoan, refcellPayload, refmutOwnership
  iintro #Hincl #Hview ⟨Hshort, Hν, Hfrag⟩
  iexists ν, γ, β, ty
  iframe Hincl Hview Hν Hfrag
  ihave #Hrefl := lft_incl_refl (GF := GF) G.atomicName ν
  ihave #Hshorter := lft_intersect_mono G.atomicName α β ν ν $$ Hincl Hrefl
  iapply bor_shorten G.atomicName G.intersectionName (lft_intersect α ν) (lft_intersect β ν)
    (ownedCells (l.shift 1) ty.own tid) $$ Hshorter Hshort

theorem wp_refmut_release_count (α : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (value l : Location) (q : Qp) (F : CoPset) (hF : ↑refcellInvN ⊆ F)
    (tail : Expr) (closed : tail.Closed []) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ lft_tok G.atomicName q α -∗ NonAtomicInvariant.own tid F -∗
      refmutOwnership α ty tid [.lit (.loc value), .lit (.loc l)] -∗
      (lft_tok G.atomicName q α -∗ NonAtomicInvariant.own tid F -∗ WP tail {{ post }}) -∗
      WP (releaseCountThen l tail) {{ post }} := by
  iintro #HLft Htok Hpool Hguard Hnext
  iunfold refmutOwnership at Hguard
  icases Hguard with ⟨%ν, %γ, %β, %original, _, #Hincl, #Hview, Hν, Hfrag⟩
  iapply fupd_wp
  imod lft_incl_acc G.atomicName α β q ⊤ CoPset.subseteq_top $$ Hincl Htok with
    ⟨%r, Htok, Hreturn⟩
  imodintro
  iapply wp_refcell_release_count tid l γ β ν original r F hF tail closed post $$
    HLft Hview Htok Hpool Hν Hfrag [Hreturn Hnext]
  iintro Htok Hpool
  iapply fupd_wp
  imod Hreturn $$ Htok with Htok
  imodintro
  iapply Hnext $$ Htok Hpool

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell
