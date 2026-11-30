module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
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

theorem wp_pure_head {E : CoPset} {e result : Expr} {post : Value → IProp GF}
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

theorem wp_bind_item {E : CoPset} (frame : ContextItem) {e whole : Expr} (fills : frame.fill e = whole)
    (post : Value → IProp GF) :
    WP e @ E {{ v, WP (frame.fill v.toExpr) @ E {{ post }} }} ⊢ WP whole @ E {{ post }} :=
  fills ▸ wp_bind (EvContext.fill ([frame] : Context))

private theorem wp_offset (E : CoPset) (l : Location) (i : Int) (post : Value → IProp GF) :
    (▷ post (.lit (.loc (l.shift i)))) ⊢
      WP (Expr.binOp .offset (.lit (.loc l)) (.lit (.int i))) @ E {{ post }} := by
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

theorem wp_eval_path (E : CoPset) (p : Expr) (v : Value) (eval : evalPath p = some v) :
    ⊢ WP p @ E {{ w, ⌜w = v⌝ }} := by
  unfold evalPath at eval
  split at eval
  next lhs i =>
    split at eval
    next l base =>
      obtain rfl := Option.some.inj eval
      iapply wp_bind_item (.binOpL .offset (.lit (.int i))) (e := lhs)
        (whole := .binOp .offset lhs (.lit (.int i))) rfl
      have path := wp_eval_path E lhs (.lit (.loc l)) base
      ihave Hpath := path
      iapply wp_wand $$ Hpath
      iintro %w %eq
      subst w
      isimp only [ContextItem.fill, Value.toExpr]
      iapply wp_offset E
      inext
      ipureintro
      rfl
    next => cases eval
  next =>
    iapply wp_value (show Language.IntoVal p v from ⟨toExpr_of_toValue eval⟩)
    ipureintro
    rfl
termination_by sizeOf p

theorem type_ctx_append (tid : NaInvPoolName) (T U : TypeCtx GF) :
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

theorem type_ctx_perm (tid : NaInvPoolName) {T U : TypeCtx GF} (perm : T.Perm U) :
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

theorem local_ctx_at_one (L : LocalCtx) : localCtxAt (GF := GF) 1 L = localCtx L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨κ, parents⟩ := a
    simp only [localCtxAt, localCtx, ih]
    rfl

theorem tctx_hasty_val' (tid : NaInvPoolName) (p : Expr) (v : Value) (own : Ownership GF)
    (eval : evalPath p = some v) :
    typeCtxEntry tid (.hasty p own) ⊣⊢ own tid [v] := by
  simp only [typeCtxEntry, eval]
  constructor
  · iintro ⟨%w, %eq, Hown⟩
    obtain rfl := Option.some.inj eq
    iexact Hown
  · iintro Hown
    iexists v
    iframe
    ipureintro
    rfl

theorem wp_hasty (E : CoPset) (tid : NaInvPoolName) (p : Expr) (own : Ownership GF)
    (post : Value → IProp GF) :
    ⊢ typeCtxEntry tid (.hasty p own) -∗
      (∀ v : Value, ⌜evalPath p = some v⌝ -∗ own tid [v] -∗ post v) -∗
      WP p @ E {{ post }} := by
  iunfold typeCtxEntry
  -- The hasty entry determines the evaluation result and its ownership.
  iintro ⟨%v, %eval, Hown⟩ Hpost
  ihave Hpath := wp_eval_path E p v eval
  iapply wp_wand $$ Hpath
  iintro %w %eq
  subst w
  iapply Hpost $$ %v %eval Hown

theorem tctx_incl_perm (E : ExternalCtx) (L : LocalCtx) {T U : TypeCtx GF}
    (perm : T.Perm U) : TypeCtxIncl E L T U := by
  intro tid q
  iintro _ _ HL HT
  imodintro
  iframe HL
  iapply (type_ctx_perm tid perm).mp $$ HT

theorem tctx_incl_trans (E : ExternalCtx) (L : LocalCtx) {T U V : TypeCtx GF}
    (first : TypeCtxIncl E L T U) (second : TypeCtxIncl E L U V) : TypeCtxIncl E L T V := by
  intro tid q
  iintro #HLft #HE HL HT
  imod first tid q $$ HLft HE HL HT with ⟨HL, HU⟩
  iapply second tid q $$ HLft HE HL HU

theorem tctx_incl_frame_r (E : ExternalCtx) (L : LocalCtx) (frame : TypeCtx GF) {T U : TypeCtx GF}
    (incl : TypeCtxIncl E L T U) : TypeCtxIncl E L (T ++ frame) (U ++ frame) := by
  intro tid q
  iintro #HLft #HE HL HT
  icases (type_ctx_append tid T frame).mp $$ HT with ⟨HT, Hframe⟩
  imod incl tid q $$ HLft HE HL HT with ⟨HL, HU⟩
  imodintro
  iframe HL
  iapply (type_ctx_append tid U frame).mpr
  iframe HU Hframe

theorem tctx_incl_cons (E : ExternalCtx) (L : LocalCtx) (x : TypeCtxEntry GF) {T U : TypeCtx GF}
    (incl : TypeCtxIncl E L T U) : TypeCtxIncl E L (x :: T) (x :: U) := by
  intro tid q
  simp only [typeCtx]
  iintro #HLft #HE HL ⟨Hx, HT⟩
  imod incl tid q $$ HLft HE HL HT with ⟨HL, HU⟩
  imodintro
  iframe

theorem tctx_extract_hasty_further (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (own : Ownership GF) {T rest : TypeCtx GF} (x : TypeCtxEntry GF)
    (extract : TypeCtxExtractHasty E L p own T rest) :
    TypeCtxExtractHasty E L p own (x :: T) (x :: rest) :=
  tctx_incl_trans E L (tctx_incl_cons E L x extract)
    (tctx_incl_perm E L (List.Perm.swap (.hasty p own) x rest))

-- Frame the entire tail while duplicating the selected hasty entry.
private theorem copy_tctx_incl_head (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (own : Ownership GF) (copy : OwnershipCopy own) (rest : TypeCtx GF) :
    TypeCtxIncl E L (.hasty p own :: rest) (.hasty p own :: .hasty p own :: rest) := by
  intro tid q
  simp only [typeCtx, typeCtxEntry]
  iintro _ _ HL ⟨⟨%v, %eval, Hown⟩, HT⟩
  letI : Persistent (own tid [v]) := copy tid [v]
  ihave #Hown := Hown
  imodintro
  iframe HL HT
  isplitl []
  all_goals
    iexists v
    iframe Hown
    ipureintro
    exact eval

theorem copy_tctx_incl (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (own : Ownership GF) (copy : OwnershipCopy own) :
    TypeCtxIncl E L [.hasty p own] [.hasty p own, .hasty p own] :=
  copy_tctx_incl_head E L p own copy []

theorem tctx_extract_hasty_here_copy (E : ExternalCtx) (L : LocalCtx) (p p' : Expr)
    (own : Ownership GF) (rest : TypeCtx GF) (eq : p = p') (copy : OwnershipCopy own) :
    TypeCtxExtractHasty E L p own (.hasty p' own :: rest) (.hasty p' own :: rest) :=
  eq ▸ copy_tctx_incl_head E L p own copy rest

theorem copy_elem_of_tctx_incl (E : ExternalCtx) (L : LocalCtx) (T : TypeCtx GF) (p : Expr)
    (own : Ownership GF) (copy : OwnershipCopy own) (mem : .hasty p own ∈ T) :
    TypeCtxIncl E L T (.hasty p own :: T) := by
  induction T with
  | nil => cases mem
  | cons x T ih =>
    rcases List.mem_cons.mp mem with eq | mem
    · subst x
      exact tctx_extract_hasty_here_copy E L p p own T rfl copy
    · exact tctx_extract_hasty_further E L p own x (ih mem)

-- The boxed subtype evidence can be derived from the local context while
-- keeping that context at the very same fraction.
private theorem subtype_tctx_incl_head (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (source target : Ownership GF) {sourceSize targetSize : Nat} (rest : TypeCtx GF)
    (sub : OwnershipSubtype E L source target sourceSize targetSize) :
    TypeCtxIncl E L (.hasty p source :: rest) (.hasty p target :: rest) := by
  intro tid q
  simp only [typeCtx, typeCtxEntry]
  iintro _ #HE HL ⟨⟨%v, %eval, Hown⟩, HT⟩
  have retain := persistent_entails_right (wand_entails (sub q))
  icases retain $$ HL with ⟨#Hsub, HL⟩
  icases Hsub $$ HE with ⟨_, #HownSub⟩
  imodintro
  iframe HL HT
  iexists v
  isplitl []
  · ipureintro
    exact eval
  iapply HownSub $$ %tid %([v]) Hown

theorem subtype_tctx_incl (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (source target : Ownership GF) {sourceSize targetSize : Nat}
    (sub : OwnershipSubtype E L source target sourceSize targetSize) :
    TypeCtxIncl E L [.hasty p source] [.hasty p target] :=
  subtype_tctx_incl_head E L p source target [] sub

theorem tctx_extract_hasty_here (E : ExternalCtx) (L : LocalCtx) (p p' : Expr)
    (source target : Ownership GF) {sourceSize targetSize : Nat} (rest : TypeCtx GF)
    (eq : p = p') (sub : OwnershipSubtype E L source target sourceSize targetSize) :
    TypeCtxExtractHasty E L p target (.hasty p' source :: rest) rest :=
  eq ▸ subtype_tctx_incl_head E L p source target rest sub

theorem tctx_extract_hasty_here_copy_subtype (E : ExternalCtx) (L : LocalCtx) (p p' : Expr)
    (source target : Ownership GF) {sourceSize targetSize : Nat} (rest : TypeCtx GF)
    (eq : p = p') (copy : OwnershipCopy source)
    (sub : OwnershipSubtype E L source target sourceSize targetSize) :
    TypeCtxExtractHasty E L p target (.hasty p' source :: rest) (.hasty p' source :: rest) :=
  eq ▸ tctx_incl_trans E L (copy_tctx_incl_head E L p source copy rest)
    (subtype_tctx_incl_head E L p source target (.hasty p source :: rest) sub)

theorem tctx_extract_hasty_frame (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (own : Ownership GF) (front : TypeCtx GF) {T rest : TypeCtx GF}
    (extract : TypeCtxExtractHasty E L p own T rest) :
    TypeCtxExtractHasty E L p own (front ++ T) (front ++ rest) := by
  induction front with
  | nil => exact extract
  | cons x front ih => exact tctx_extract_hasty_further E L p own x ih

theorem tctx_extract_ctx_hasty (E : ExternalCtx) (L : LocalCtx) (p : Expr) (own : Ownership GF)
    {input T middle rest : TypeCtx GF}
    (head : TypeCtxExtractHasty E L p own T middle)
    (tail : TypeCtxExtractCtx E L input middle rest) :
    TypeCtxExtractCtx E L (.hasty p own :: input) T rest :=
  tctx_incl_trans E L head (tctx_incl_cons E L (.hasty p own) tail)

theorem typed_body_tctx_incl (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    {T U : TypeCtx GF} (incl : TypeCtxIncl E L T U) (e : Expr) :
    typedBody E L C U e ⊢ typedBody E L C T e := by
  iunfold typedBody
  iintro Hbody %tid #HLft #HE Hpool HL HC HT
  iapply fupd_wp
  isimp only [← local_ctx_at_one L] at HL
  imod incl tid 1 $$ HLft HE HL HT with ⟨HL, HU⟩
  imodintro
  isimp only [local_ctx_at_one L] at HL
  iapply Hbody $$ %tid HLft HE Hpool HL HC HU

theorem type_let (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest input : TypeCtx GF) (output : Value → TypeCtx GF) (x : Binder) (rhs e : Expr)
    (closed : e.Closed (Binder.names [x])) (instr : ⊢ typedInstruction E L input rhs output)
    (extract : TypeCtxExtractCtx E L input T rest) :
    (∀ v : Value, typedBody E L C (output v ++ rest) (Expr.substBinder x v.toExpr e)) ⊢
      typedBody E L C T (Expr.letIn x rhs e) := by
  refine .trans ?_ (typed_body_tctx_incl E L C extract _)
  iunfold typedBody
  iintro Hbody %tid #HLft #HE Htid HL HC HT
  icases (type_ctx_append tid input rest).mp $$ HT with ⟨Hin, HT⟩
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
  iapply (type_ctx_append tid (output v) rest).mpr
  iframe

theorem type_seq (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest input output : TypeCtx GF) (rhs e : Expr) (closed : e.Closed [])
    (instr : ⊢ typedInstruction E L input rhs (fun _ => output))
    (extract : TypeCtxExtractCtx E L input T rest) :
    typedBody E L C (output ++ rest) e ⊢ typedBody E L C T (Expr.letIn .anon rhs e) := by
  refine .trans ?_ (type_let E L C T rest input (fun _ => output) .anon rhs e closed instr extract)
  iintro Hbody %_
  isimp only [Expr.substBinder]
  iexact Hbody

theorem type_path_instr (E : ExternalCtx) (L : LocalCtx) (p : Expr) (own : Ownership GF) :
    ⊢ typedInstruction E L [.hasty p own] p (fun v => [.hasty v.toExpr own]) := by
  iunfold typedInstruction
  isimp only [typeCtx]
  iintro %tid _ _ Hpool HL ⟨Hp, _⟩
  iapply wp_hasty ⊤ tid p own _ $$ Hp
  iintro %v _ Hown
  iframe
  -- Rebuild the hasty result entry for the value of the evaluated path.
  iunfold typeCtxEntry
  iexists v
  iframe
  ipureintro
  cases v <;> exact toValue_toExpr _

theorem type_letpath (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF) (p : Expr) (own : Ownership GF) (x : Binder) (e : Expr)
    (closed : e.Closed (Binder.names [x])) (extract : TypeCtxExtractHasty E L p own T rest) :
    (∀ v : Value, typedBody E L C (.hasty v.toExpr own :: rest) (Expr.substBinder x v.toExpr e)) ⊢
      typedBody E L C T (Expr.letIn x p e) :=
  type_let E L C T rest [.hasty p own] (fun v => [.hasty v.toExpr own])
    x p e closed (type_path_instr E L p own) extract

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
