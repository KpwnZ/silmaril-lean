module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Memcpy.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Heap.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms
import Iris.ProgramLogic.Lifting

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Memcpy

open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.Operational (Literal Location)
open Iris Iris.BI Iris.ProgramLogic Iris.Std

variable {GF : BundledGFunctors} [LRustG GF]
local bi (IProp GF)

private theorem wp_pure_head {E : CoPset} {e result : Expr} {post : Value → IProp GF}
    (step : ∀ heap, HeadStep e heap result heap [])
    (det : ∀ {heap r next children}, HeadStep e heap r next children →
      next = heap ∧ r = result ∧ children = []) :
    (▷ WP result @ E {{ post }}) ⊢ WP e @ E {{ post }} := by
  letI : Inhabited Heap := ⟨Heap.empty⟩
  have base (heap : Heap) : BaseStep.Reducible (e, heap) :=
    ⟨[], result, heap, [], rfl, step heap⟩
  refine .trans ?_ (wp_lift_pure_det_step_no_fork (E := E) (s := .NotStuck) E
    (e₂ := result) (fun heap => EctxLanguage.primStep_reducible_of_baseStep_reducible (base heap)) ?_)
  · iintro H
    iapply step_fupd_intro LawfulSet.subset_refl
    inext
    iintro _
    iexact H
  · intro heap obs r next children h
    obtain ⟨noObs, head⟩ := EctxLanguage.baseStep_of_primStep_of_baseStep_reducible (base heap) h
    exact ⟨noObs, det head⟩

private theorem wp_control {E : CoPset} {e result : Expr} {post : Value → IProp GF}
    (step : ControlStep e result) :
    (▷ WP result @ E {{ post }}) ⊢ WP e @ E {{ post }} := by
  apply wp_pure_head (fun _ => .control step)
  intro heap r next children h
  cases step with
  | beta _ _ subst =>
    cases h with
    | control h =>
      cases h with
      | beta _ _ actual => exact ⟨rfl, Option.some.inj (actual.symm.trans subst), rfl⟩
  | case _ index =>
    cases h with
    | control h =>
      cases h with
      | case _ actual => exact ⟨rfl, Option.some.inj (actual.symm.trans index), rfl⟩

private theorem wp_bin_value {E : CoPset} {op : BinOp} {a b r : Literal}
    {post : Value → IProp GF}
    (step : ∀ heap, BinOpEval heap op a b r)
    (det : ∀ {heap r'}, BinOpEval heap op a b r' → r' = r) :
    (▷ post (.lit r)) ⊢ WP (Expr.binOp op (.lit a) (.lit b)) @ E {{ post }} := by
  apply Entails.trans _ (wp_pure_head (result := .lit r) (fun heap => .binOp (step heap)) ?_)
  · exact later_mono (wp_value (show Language.IntoVal (Expr.lit r) (Value.lit r) from ⟨rfl⟩))
  · intro heap result next children h
    cases h with
    | control h => cases h
    | binOp actual => exact ⟨rfl, congrArg Expr.lit (det actual), rfl⟩

private theorem wp_bind_item {E : CoPset} (frame : ContextItem) {e whole : Expr}
    (fills : frame.fill e = whole) (post : Value → IProp GF) :
    WP e @ E {{ v, WP (frame.fill v.toExpr) @ E {{ post }} }} ⊢ WP whole @ E {{ post }} :=
  fills ▸ wp_bind (EvContext.fill ([frame] : Context))

private def advance (l : Location) : Expr :=
  .binOp .offset (.lit (.loc l)) (.lit (.int 1))

private def decrement (n : Int) : Expr :=
  .binOp .minus (.lit (.int n)) (.lit (.int 1))

private theorem wp_advance (E : CoPset) (l : Location) (post : Value → IProp GF) :
    (▷ post (.lit (.loc (l.shift 1)))) ⊢ WP (advance l) @ E {{ post }} :=
  wp_bin_value (fun _ => .offset l 1) (fun h => by cases h; rfl)

private theorem wp_decrement (E : CoPset) (n : Int) (post : Value → IProp GF) :
    (▷ post (.lit (.int (n - 1)))) ⊢ WP (decrement n) @ E {{ post }} :=
  wp_bin_value (fun _ => .minus n 1) (fun h => by cases h; rfl)

private theorem lit_to_expr (l : Literal) : (Value.lit l).toExpr = Expr.lit l := rfl

private def nextCall (dst src : Location) (n : Int) : Expr :=
  memcpyExpr (advance dst) (decrement n) (advance src)

private def loopStep (dst src : Location) (n : Int) : Expr :=
  .letIn .anon (.write .na1 (.lit (.loc dst)) (.read .na1 (.lit (.loc src))))
    (nextCall dst src n)

-- Beta, the comparison and the conditional each consume a step.
private theorem wp_unfold (E : CoPset) (dst src : Location) (n : Int)
    (post : Value → IProp GF) :
    (▷ ▷ ▷ WP (if n ≤ 0 then .lit .poison else loopStep dst src n) @ E {{ post }}) ⊢
      WP (memcpyExpr (.lit (.loc dst)) (.lit (.int n)) (.lit (.loc src))) @ E {{ post }} := by
  iintro H
  let cmp := Expr.binOp .le (.lit (.int n)) (.lit (.int 0))
  let branches := [loopStep dst src n, Expr.lit .poison]
  have beta : ControlStep (memcpyExpr (.lit (.loc dst)) (.lit (.int n)) (.lit (.loc src)))
      (.case cmp branches) := by
    apply ControlStep.beta (by simp [Expr.toValue]) rfl rfl
  iapply wp_control beta
  inext
  iapply wp_bind_item (.case branches) (e := cmp) (whole := .case cmp branches) rfl
  dsimp only [cmp]
  iapply wp_bin_value (fun _ => .le n 0) (fun h => by cases h; rfl)
  inext
  isimp only [ContextItem.fill, Value.toExpr]
  have branch : ControlStep (.case (.lit (.int (if n ≤ 0 then 1 else 0))) branches)
      (if n ≤ 0 then .lit .poison else loopStep dst src n) := by
    by_cases nonpositive : n ≤ 0
    · simp only [ite_eq_left nonpositive]
      exact .case (by decide) rfl
    · simp only [ite_eq_right nonpositive]
      exact .case (by decide) rfl
  iapply wp_control branch
  iexact H

-- Evaluate the three recursion arguments in the source's left-to-right order.
private theorem wp_next_call (E : CoPset) (dst src : Location) (n : Int)
    (post : Value → IProp GF) :
    (▷ ▷ ▷ WP (memcpyExpr (.lit (.loc (dst.shift 1))) (.lit (.int (n - 1)))
        (.lit (.loc (src.shift 1)))) @ E {{ post }}) ⊢
      WP (nextCall dst src n) @ E {{ post }} := by
  iintro H
  iapply wp_bind_item (.appR memcpyFn [] [decrement n, advance src])
    (e := advance dst) (whole := nextCall dst src n) rfl
  iapply wp_advance E dst
  inext
  isimp only [ContextItem.fill, List.map_nil, List.nil_append, lit_to_expr]
  iapply wp_bind_item (.appR memcpyFn [.lit (.loc (dst.shift 1))] [advance src])
    (e := decrement n)
    (whole := .app memcpyFn.toExpr [.lit (.loc (dst.shift 1)), decrement n, advance src]) rfl
  iapply wp_decrement E n
  inext
  isimp only [ContextItem.fill, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    lit_to_expr]
  iapply wp_bind_item (.appR memcpyFn [.lit (.loc (dst.shift 1)), .lit (.int (n - 1))] [])
    (e := advance src)
    (whole := .app memcpyFn.toExpr [.lit (.loc (dst.shift 1)), .lit (.int (n - 1)), advance src]) rfl
  iapply wp_advance E src
  inext
  isimp only [ContextItem.fill, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    lit_to_expr]
  iunfold memcpyExpr at H
  iexact H

private theorem wp_seq {E : CoPset} {first tail : Expr} (closed : tail.Closed [])
    (post : Value → IProp GF) :
    WP first @ E {{ _v, ▷ WP tail @ E {{ post }} }} ⊢
      WP (Expr.letIn .anon first tail) @ E {{ post }} := by
  iintro H
  let k := Value.recursive .anon [.anon] tail closed
  iapply wp_bind_item (.appR k [] []) (e := first) (whole := .letIn .anon first tail) rfl
  iapply wp_wand $$ H
  iintro %v H
  isimp only [ContextItem.fill, List.map_nil, List.nil_append]
  have beta : ControlStep (Expr.app k.toExpr [v.toExpr]) tail := by
    exact .beta (self := .anon) (params := [.anon]) (body := tail)
      (by simp [toValue_toExpr]) closed rfl
  iapply wp_control beta
  iexact H

private theorem wp_copy_cell (E : CoPset) (dst src : Location) (q : Qp) (old v : Value) :
    mapsto (GF := GF) dst 1 old ∗ mapsto src q v ⊢
      WP (Expr.write .na1 (.lit (.loc dst)) (.read .na1 (.lit (.loc src)))) @ E {{ w,
        ⌜w = .lit .poison⌝ ∗ mapsto dst 1 v ∗ mapsto src q v }} := by
  iintro ⟨Hdst, Hsrc⟩
  iapply wp_bind_item (.writeR .na1 (.lit (.loc dst))) (e := .read .na1 (.lit (.loc src)))
    (whole := .write .na1 (.lit (.loc dst)) (.read .na1 (.lit (.loc src)))) rfl
  ihave Hread := wp_read_na (GF := GF) E src q v $$ [Hsrc]
  · iapply later_intro $$ Hsrc
  iapply wp_wand $$ Hread
  iintro %w ⟨%eq, Hsrc⟩
  subst w
  isimp only [ContextItem.fill, lit_to_expr]
  ihave Hwrite := wp_write_na (GF := GF) E dst old (toValue_toExpr v) $$ [Hdst]
  · iapply later_intro $$ Hdst
  iapply wp_wand $$ Hwrite
  iintro %w ⟨%poison, Hdst⟩
  iframe %poison Hdst Hsrc

theorem wp_memcpy (E : CoPset) (dst src : Location) (old vs : List Value) (q : Qp) (n : Int)
    (dstSize : (old.length : Int) = n) (srcSize : (vs.length : Int) = n) :
    mapstoVec (GF := GF) dst 1 old ∗ mapstoVec src q vs ⊢
      WP (memcpyExpr (.lit (.loc dst)) (.lit (.int n)) (.lit (.loc src))) @ E {{ w,
        ⌜w = .lit .poison⌝ ∗ mapstoVec dst 1 vs ∗ mapstoVec src q vs }} := by
  have lengthEq : old.length = vs.length := by omega
  rw [← srcSize]
  clear dstSize srcSize n
  induction vs generalizing dst src old with
  | nil =>
    have empty : old = [] := List.length_eq_zero_iff.mp lengthEq
    subst old
    iintro ⟨Hdst, Hsrc⟩
    iapply wp_unfold
    inext
    inext
    inext
    isimp only [List.length_nil, Int.natCast_zero, ite_eq_left (Int.le_refl 0)]
    iapply wp_value (show Language.IntoVal (Expr.lit .poison) (Value.lit .poison) from ⟨rfl⟩)
    iframe Hdst Hsrc
    ipureintro
    rfl
  | cons v vs ih =>
    cases old with
    | nil => simp at lengthEq
    | cons old olds =>
      have tailLen : olds.length = vs.length := Nat.succ.inj lengthEq
      have positive : ¬ ((v :: vs).length : Int) ≤ 0 := by simp
      iintro ⟨Hdst, Hsrc⟩
      iapply wp_unfold
      inext
      inext
      inext
      isimp only [ite_eq_right positive, loopStep]
      iapply wp_seq (show (nextCall dst src ((v :: vs).length : Int)).Closed [] from rfl)
      iunfold mapstoVec at Hdst Hsrc
      icases Hdst with ⟨Hdst, HdstTail⟩
      icases Hsrc with ⟨Hsrc, HsrcTail⟩
      ihave Hwp := wp_copy_cell E dst src q old v $$ [$Hdst $Hsrc]
      iapply wp_wand $$ Hwp
      iintro %w ⟨_, Hdst, Hsrc⟩
      inext
      iapply wp_next_call
      inext
      inext
      inext
      have dec : ((v :: vs).length : Int) - 1 = (vs.length : Int) := by simp
      isimp only [dec]
      ihave Htail := ih (dst.shift 1) (src.shift 1) olds tailLen $$ [$HdstTail $HsrcTail]
      iapply wp_wand $$ Htail
      iintro %w ⟨%poison, HdstTail, HsrcTail⟩
      iunfold mapstoVec
      iframe %poison Hdst HdstTail Hsrc HsrcTail

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Memcpy
