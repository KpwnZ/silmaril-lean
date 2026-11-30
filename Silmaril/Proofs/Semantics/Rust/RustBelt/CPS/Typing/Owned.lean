module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Defs
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms
import Iris.ProgramLogic.Lifting

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Iris Iris.BI Iris.ProgramLogic Iris.Std
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem wp_pure_head {e result : Expr} {post : Value → IProp GF}
    (step : ∀ heap, HeadStep e heap result heap [])
    (det : ∀ {heap r next children}, HeadStep e heap r next children →
      next = heap ∧ r = result ∧ children = []) :
    (▷ WP result {{ post }}) ⊢ WP e {{ post }} := by
  letI : Inhabited Heap := ⟨Heap.empty⟩
  have base (heap : Heap) : BaseStep.Reducible (e, heap) :=
    ⟨[], result, heap, [], rfl, step heap⟩
  refine .trans ?_ (wp_lift_pure_det_step_no_fork (E := ⊤) (s := .NotStuck) ⊤
    (e₂ := result) (fun heap => EctxLanguage.primStep_reducible_of_baseStep_reducible (base heap)) ?_)
  · iintro H
    iapply step_fupd_intro LawfulSet.subset_refl
    inext
    iintro _
    iexact H
  · intro heap obs r next children h
    obtain ⟨noObs, head⟩ := EctxLanguage.baseStep_of_primStep_of_baseStep_reducible (base heap) h
    exact ⟨noObs, det head⟩

private theorem wp_beta (f : Value) (args : List Expr) {self params body result}
    (fn : f.toExpr = .recursive self params body)
    (closed : body.Closed (Binder.names (self :: params)))
    (values : ∀ arg ∈ args, arg.toValue.isSome = true)
    (subst : body.substList (self :: params) (f.toExpr :: args) = some result)
    (post : Value → IProp GF) :
    (▷ WP result {{ post }}) ⊢ WP (Expr.app f.toExpr args) {{ post }} := by
  rw [fn] at subst ⊢
  apply wp_pure_head
  · exact fun _ => .control (.beta values closed subst)
  · intro heap r next children h
    cases h with
    | control h =>
      cases h with
      | beta _ _ hsubst => exact ⟨rfl, Option.some.inj (hsubst.symm.trans subst), rfl⟩

private theorem wp_bind_item (frame : ContextItem) {e whole : Expr} (fills : frame.fill e = whole)
    (post : Value → IProp GF) :
    WP e {{ v, WP (frame.fill v.toExpr) {{ post }} }} ⊢ WP whole {{ post }} :=
  fills ▸ wp_bind (EvContext.fill ([frame] : Context))

private theorem wp_size_case (n : Int) (small large : Expr) (post : Value → IProp GF) :
    (▷ ▷ WP (if n ≤ 0 then small else large) {{ post }}) ⊢
      WP (Expr.case (.binOp .le (.lit (.int n)) (.lit (.int 0))) [large, small]) {{ post }} := by
  iintro H
  let cmp := Expr.binOp .le (.lit (.int n)) (.lit (.int 0))
  iapply wp_bind_item (.case [large, small]) (e := cmp)
    (whole := .case cmp [large, small]) rfl
  dsimp only [cmp]
  iapply wp_pure_head (result := .lit (.int (if n ≤ 0 then 1 else 0)))
  · exact fun _ => .binOp (.le n 0)
  · intro heap r next children h
    cases h with
    | control h => cases h
    | binOp h => cases h; exact ⟨rfl, rfl, rfl⟩
  inext
  iapply wp_value (show Language.IntoVal (.lit (.int (if n ≤ 0 then 1 else 0)))
    (Value.lit (.int (if n ≤ 0 then 1 else 0))) from ⟨rfl⟩)
  isimp only [ContextItem.fill, Value.toExpr]
  have step : ControlStep (.case (.lit (.int (if n ≤ 0 then 1 else 0))) [large, small])
      (if n ≤ 0 then small else large) := by
    by_cases h : n ≤ 0
    · simp only [ite_eq_left h]
      exact .case (by decide) rfl
    · simp only [ite_eq_right h]
      exact .case (by decide) rfl
  iapply wp_pure_head (fun _ => .control step)
  · intro heap r next children h
    cases h with
    | control h =>
      cases h with
      | case _ atIndex =>
        cases step with
        | case _ atResult => exact ⟨rfl, Option.some.inj (atIndex.symm.trans atResult), rfl⟩
  · iexact H

private theorem wp_offset (l : Location) (i : Int) (post : Value → IProp GF) :
    (▷ post (.lit (.loc (l.shift i)))) ⊢
      WP (Expr.binOp .offset (.lit (.loc l)) (.lit (.int i))) {{ post }} := by
  iintro H
  iapply wp_pure_head (result := .lit (.loc (l.shift i)))
  · exact fun _ => .binOp (.offset l i)
  · intro heap r next children h
    cases h with
    | control h => cases h
    | binOp h => cases h; exact ⟨rfl, rfl, rfl⟩
  inext
  iapply wp_value (show Language.IntoVal (.lit (.loc (l.shift i))) (Value.lit (.loc (l.shift i))) from ⟨rfl⟩)
  iexact H

private theorem wp_eval_path (p : Expr) (v : Value) (eval : evalPath p = some v) :
    ⊢ WP p {{ w, ⌜w = v⌝ }} := by
  unfold evalPath at eval
  split at eval
  next lhs i =>
    split at eval
    next l base =>
      obtain rfl := Option.some.inj eval
      iapply wp_bind_item (.binOpL .offset (.lit (.int i))) (e := lhs)
        (whole := .binOp .offset lhs (.lit (.int i))) rfl
      have path := wp_eval_path lhs (.lit (.loc l)) base
      ihave Hpath := path
      iapply wp_wand $$ Hpath
      iintro %w %eq
      subst w
      isimp only [ContextItem.fill, Value.toExpr]
      iapply wp_offset
      inext
      ipureintro
      rfl
    next => cases eval
  next =>
    iapply wp_value (show Language.IntoVal p v from ⟨toExpr_of_toValue eval⟩)
    ipureintro
    rfl
termination_by sizeOf p

private theorem type_ctx_append (tid : NaInvPoolName) (T U : TypeCtx GF) :
    typeCtx tid (T ++ U) ⊣⊢ typeCtx tid T ∗ typeCtx tid U := by
  induction T with
  | nil =>
    change typeCtx tid U ⊣⊢ iprop(True ∗ typeCtx tid U)
    constructor <;> iintro H
    · isplitr [H]
      · itrivial
      · iexact H
    · icases H with ⟨_, H⟩
      iexact H
  | cons a T ih =>
    change iprop(typeCtxEntry tid a ∗ typeCtx tid (T ++ U)) ⊣⊢
      iprop((typeCtxEntry tid a ∗ typeCtx tid T) ∗ typeCtx tid U)
    exact (sep_congr .rfl ih).trans sep_assoc.symm

private theorem type_ctx_perm (tid : NaInvPoolName) {T U : TypeCtx GF} (perm : T.Perm U) :
    typeCtx tid T ⊣⊢ typeCtx tid U := by
  induction perm with
  | nil => exact .rfl
  | cons a _ ih => exact sep_congr .rfl ih
  | swap a b T =>
    change iprop(typeCtxEntry tid b ∗ typeCtxEntry tid a ∗ typeCtx tid T) ⊣⊢
      iprop(typeCtxEntry tid a ∗ typeCtxEntry tid b ∗ typeCtx tid T)
    constructor
    · iintro ⟨Hb, Ha, HT⟩
      iframe
    · iintro ⟨Ha, Hb, HT⟩
      iframe
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

-- The exact-split instance of programs.v:type_let'.
private theorem type_let_frame (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T input : TypeCtx GF) (output : Value → TypeCtx GF) (x : Binder) (rhs e : Expr)
    (closed : e.Closed (Binder.names [x])) (instr : ⊢ typedInstruction E L input rhs output) :
    (∀ v : Value, typedBody E L C (output v ++ T) (Expr.substBinder x v.toExpr e)) ⊢
      typedBody E L C (input ++ T) (Expr.letIn x rhs e) := by
  iunfold typedBody
  iintro Hbody %tid #HLft #HE Htid HL HC HT
  icases (type_ctx_append tid input T).mp $$ HT with ⟨Hin, HT⟩
  let f : Value := .recursive .anon [x] e closed
  iunfold Expr.letIn
  iapply wp_bind_item (.appR f [] []) (e := rhs)
    (whole := .app (.recursive .anon [x] e) [rhs]) rfl
  ihave Hinstr := instr
  iunfold typedInstruction at Hinstr
  iapply wp_wand $$ (Hinstr $$ %tid HLft HE Htid HL Hin)
  iintro %v ⟨Htid, HL, Hout⟩
  isimp only [ContextItem.fill, List.map_nil, List.nil_append]
  iapply wp_rec_one .anon x e closed v
  inext
  ihave Hbody := Hbody $$ %v
  have instantiate : unaryBody .anon x e v = Expr.substBinder x v.toExpr e := rfl
  isimp only [instantiate]
  iapply Hbody $$ %tid HLft HE Htid HL HC [Hout HT]
  iapply (type_ctx_append tid (output v) T).mpr
  iframe

theorem type_new_instr (E : ExternalCtx) (L : LocalCtx) (n : Int) (nonnegative : 0 ≤ n) :
    ⊢ typedInstruction (GF := GF) E L [] (newExpr n)
      (fun v => [.hasty v.toExpr (boxOwnership n.toNat (uninitOwnership n.toNat))]) := by
  iunfold typedInstruction
  iintro %tid _ _ Htid HL _
  iunfold newExpr
  iapply wp_beta newFn [.lit (.int n)]
    (result := .case (.binOp .le (.lit (.int n)) (.lit (.int 0)))
      [.alloc (.lit (.int n)), .lit (.loc ⟨41, 1337⟩)])
    rfl rfl (by simp [Expr.toValue]) rfl
  inext
  iapply wp_size_case n (.lit (.loc ⟨41, 1337⟩)) (.alloc (.lit (.int n)))
  inext
  inext
  by_cases h : n ≤ 0
  · have zero : n = 0 := by omega
    subst n
    isimp only [ite_eq_left (Int.le_refl 0)]
    let v : Value := .lit (.loc ⟨41, 1337⟩)
    iapply wp_value (show Language.IntoVal (.lit (.loc ⟨41, 1337⟩)) v from ⟨rfl⟩)
    iframe
    iapply (type_ctx_value tid v _).mpr
    isimp only [Int.toNat_zero]
    iunfold boxOwnership
    isplitl []
    · inext
      iexists []
      iunfold mapstoVec, uninitOwnership
      itrivial
    · inext
      itrivial
  · have positive : 0 < n := Int.lt_of_not_ge h
    isimp only [ite_eq_right h]
    ihave Halloc := wp_alloc (GF := GF) ⊤ positive
    iapply wp_wand $$ Halloc
    iintro %v ⟨%l, %eq, Hfree, Hcells⟩
    subst v
    iframe
    iapply (type_ctx_value tid (.lit (.loc l)) _).mpr
    isimp only [boxOwnership]
    have size : 0 < n.toNat := by omega
    obtain ⟨m, eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt size)
    isimp only [eq]
    isplitr [Hfree]
    · inext
      iexists List.replicate n.toNat (Value.lit .poison)
      iframe
      iunfold uninitOwnership
      ipureintro
      simpa using eq
    · inext
      isimp only [eq] at Hfree
      iexact Hfree

theorem type_new (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T : TypeCtx GF) (x : Binder) (n : Int) (e : Expr)
    (closed : e.Closed (Binder.names [x])) (nonnegative : 0 ≤ n) :
    (∀ v : Value, typedBody E L C
      (.hasty v.toExpr (boxOwnership n.toNat (uninitOwnership n.toNat)) :: T)
      (Expr.substBinder x v.toExpr e)) ⊢
    typedBody E L C T (Expr.letIn x (newExpr n) e) := by
  simpa only [List.nil_append, List.singleton_append] using
    type_let_frame E L C T []
      (fun v => [.hasty v.toExpr (boxOwnership n.toNat (uninitOwnership n.toNat))])
      x (newExpr n) e closed (type_new_instr E L n nonnegative)

theorem type_delete_instr (E : ExternalCtx) (L : LocalCtx)
    (size : Nat) (own : Ownership GF) (sized : OwnershipHasSize own size) (p : Expr) :
    ⊢ typedInstruction E L [.hasty p (boxOwnership size own)] (deleteExpr (size : Int) p)
      (fun _ => []) := by
  iunfold typedInstruction, typeCtx, typeCtxEntry
  iintro %tid _ _ Htid HL ⟨⟨%v, %eval, Hbox⟩, _⟩
  iunfold deleteExpr
  iapply wp_bind_item (.appR deleteFn [.lit (.int (size : Int))] []) (e := p)
    (whole := .app deleteFn.toExpr [.lit (.int (size : Int)), p]) rfl
  ihave Hpath := wp_eval_path p v eval
  iapply wp_wand $$ Hpath
  iintro %w %eq
  subst w
  cases v
  case' lit lit => cases lit
  case lit.loc l =>
    have litExpr (lit : Operational.Literal) : (Value.lit lit).toExpr = .lit lit := rfl
    isimp only [ContextItem.fill, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      litExpr]
    iapply wp_beta deleteFn [.lit (.int (size : Int)), .lit (.loc l)]
      (result := .case (.binOp .le (.lit (.int (size : Int))) (.lit (.int 0)))
        [.free (.lit (.int (size : Int))) (.lit (.loc l)), .lit .poison])
      rfl rfl (by simp [Expr.toValue]) rfl
    iunfold boxOwnership at Hbox
    -- The wrapper's beta step opens the two box laters.
    inext
    iapply wp_size_case (size : Int) (.lit .poison) (.free (.lit (.int (size : Int))) (.lit (.loc l)))
    inext
    inext
    cases size with
    | zero =>
      have nonpositive : ((0 : Nat) : Int) ≤ 0 := by decide
      isimp only [ite_eq_left nonpositive]
      iapply wp_value (show Language.IntoVal (.lit .poison) (Value.lit .poison) from ⟨rfl⟩)
      iframe
    | succ n =>
      have positive : ¬ ((n + 1 : Nat) : Int) ≤ 0 := by omega
      isimp only [ite_eq_right positive]
      icases Hbox with ⟨⟨%vs, Hcells, Hown⟩, Hfree⟩
      -- The contents law identifies the run-time size with the owned cells.
      icases sized tid vs $$ Hown with %len
      have code : Expr.free (.lit (.int (((n + 1 : Nat) : Int)))) (.lit (.loc l)) =
          .free (.lit (.int vs.length)) (.lit (.loc l)) := by rw [len]
      isimp only [code]
      ihave HfreeWP := wp_free_later (GF := GF) ⊤ l vs $$ [Hcells Hfree]
      · isplitr [Hfree]
        · inext
          iexact Hcells
        · inext
          isimp only [len]
          iexact Hfree
      iapply wp_wand $$ HfreeWP
      iintro %_ _
      iframe
  all_goals
    iunfold boxOwnership at Hbox
    icases Hbox with ⟨⟩

theorem type_delete (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF) (size : Nat) (own : Ownership GF) (sized : OwnershipHasSize own size)
    (p e : Expr) (closed : e.Closed [])
    (extract : T.Perm (.hasty p (boxOwnership size own) :: rest)) :
    typedBody E L C rest e ⊢
      typedBody E L C T (Expr.letIn .anon (deleteExpr (size : Int) p) e) := by
  have seq : (∀ _ : Value, typedBody E L C rest e) ⊢
      typedBody E L C (.hasty p (boxOwnership size own) :: rest)
        (Expr.letIn .anon (deleteExpr (size : Int) p) e) :=
    type_let_frame E L C rest [.hasty p (boxOwnership size own)] (fun _ => [])
      .anon (deleteExpr (size : Int) p) e closed (type_delete_instr E L size own sized p)
  iintro Hbody
  ihave Hcont : iprop(∀ _ : Value, typedBody E L C rest e) $$ [Hbody]
  · iintro %_
    iexact Hbody
  ihave Hseq := seq $$ Hcont
  iunfold typedBody at Hseq
  iunfold typedBody
  iintro %tid HLft HE Htid HL HC HT
  iapply Hseq $$ %tid HLft HE Htid HL HC [HT]
  iapply (type_ctx_perm tid extract).mp $$ HT

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
