module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Get.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Cell.Common
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Heap.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed Cell
open Operational (Location)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Lifetime

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private theorem closed_value_at (v : Value) (scope : List String) :
    v.toExpr.isClosed scope = true :=
  closed_weaken _ v.closed (larger := scope) (by simp)

private theorem fixed_value (v : Value) (x : String) (arg : Expr) :
    v.toExpr.subst x arg = v.toExpr :=
  subst_eq_self_of_closed _ _ _ v.closed (by simp)

attribute [local simp] closed_value_at fixed_value
  cellGetBody cellGetAfterRead cellGetCopy cellGetCleanup memcpyExpr deleteExpr newExpr
  Expr.letIn Expr.Closed Expr.isClosed Expr.areClosed Expr.substBinder Expr.subst Expr.substEach
  Binder.names Binder.name? List.filterMap

private theorem wp_get_at (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (α : Lft) (ty : PackedType GF) (copy : PackedCopy ty)
    (alive : LocalLifetimeAlive (GF := GF) E L α) (ptr r : Location)
    (tail : Expr) (closed : tail.Closed []) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      naBorrow α tid (shrCellN ptr) (ownedCells ptr ty.own tid) -∗
      boxOwnership ty.size (uninitOwnership ty.size) tid [.lit (.loc r)] -∗
      (NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox ty tid [.lit (.loc r)] -∗
        WP tail {{ post }}) -∗
      WP (Expr.letIn .anon
        (memcpyExpr (.lit (.loc r)) (.lit (.int ty.size)) (.lit (.loc ptr))) tail) {{ post }} := by
  iintro #HLft #HE Hpool HL #Href Hr Hnext
  iapply fupd_wp
  have full : (↑lftN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  isimp only [← local_ctx_at_one L] at HL
  imod alive ⊤ 1 full $$ HE HL with ⟨%q, Htok, Hctx⟩
  have openCopy : ⊢ lftCtx -∗ naBorrow α tid (shrCellN ptr) (ownedCells ptr ty.own tid) -∗
      NonAtomicInvariant.own tid ⊤ -∗ lft_tok G.atomicName q α ={⊤}=∗
        ∃ frac : Qp, NonAtomicInvariant.own tid (⊤ \ shrLocsE ptr ty.size) ∗
          (▷ copyCellsAt ty.own ptr frac tid) ∗
          (NonAtomicInvariant.own tid (⊤ \ shrLocsE ptr ty.size) -∗
            (▷ copyCellsAt ty.own ptr frac tid) ={⊤}=∗
              NonAtomicInvariant.own tid ⊤ ∗ lft_tok G.atomicName q α) :=
    (cell_copy ty copy).copy_shr_acc α tid ptr q ⊤ ⊤ CoPset.subseteq_top CoPset.subseteq_top
  imod openCopy $$ HLft Href Hpool Htok with ⟨%frac, Hpool, Hloan, Hclose⟩
  iunfold copyCellsAt at Hloan
  iunfold boxOwnership at Hr
  icases Hloan with ⟨%vs, Hcells, Hown⟩
  letI := copy.own_copy tid vs
  ihave #Hown := Hown
  icases Hr with ⟨⟨%empty, Hr, Hempty⟩, Hfree⟩
  have size := later_mono (owned_size ty tid vs)
  ihave Hsize := size $$ Hown
  iunfold uninitOwnership at Hempty
  imod Hempty with %lenEmpty
  imod Hsize with %len
  imod Hcells with Hcells
  imod Hr with Hr
  imodintro
  iapply wp_copy_then ty.size r ptr frac empty vs lenEmpty len tail closed post $$
    Hr Hcells [Hpool Hctx Hclose Hfree Hnext]
  iintro Hr Hcells
  iapply fupd_wp
  imod Hclose $$ Hpool [Hcells] with ⟨Hpool, Htok⟩
  · inext
    iunfold copyCellsAt
    iexists vs
    iframe Hcells Hown
  imod Hctx $$ Htok with HL
  isimp only [local_ctx_at_one L] at HL
  imodintro
  iapply Hnext $$ Hpool HL [Hr Hfree]
  iunfold packedBox, boxOwnership
  isplitr [Hfree]
  · inext
    iexists vs
    iframe Hr Hown
  · iexact Hfree

theorem wp_cell_get_body (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (α : Lft) (ty : PackedType GF) (copy : PackedCopy ty)
    (alive : LocalLifetimeAlive (GF := GF) E L α) (k x : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      packedBox (sharedRef α (cellType ty)) tid [x] -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
        packedBox ty tid [r] -∗ WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗
      WP (cellGetBody ty.size k.toExpr x.toExpr) {{ post }} := by
  let afterRead := cellGetAfterRead ty.size k.toExpr x.toExpr (.var "x'")
  have closed : afterRead.Closed ["x'"] := by simp [afterRead]
  iintro #HLft #HE Hpool HL Hx Hret
  iunfold cellGetBody
  iapply wp_load_shared_cell_box_then ty α tid x "x'" afterRead closed post $$
    Hx [Hpool HL Hret]
  iintro %ptr #Hshr Hspent
  let addr := Expr.lit (.loc ptr)
  let afterAlloc := cellGetCopy ty.size k.toExpr x.toExpr addr (.var "r")
  have afterAllocClosed : afterAlloc.Closed ["r"] := by simp [afterAlloc, addr]
  have reduce : afterRead.subst "x'" addr = .letIn (.named "r") (newExpr ty.size) afterAlloc := by
    simp [afterRead, afterAlloc, addr]
  isimp only [show Expr.lit (.loc ptr) = addr from rfl, reduce]
  iapply wp_new_then E L tid ty.size afterAlloc afterAllocClosed post $$
    HLft HE Hpool HL [Hspent Hret]
  iintro %r Hpool HL Hr
  cases r
  case' lit literal => cases literal
  case lit.loc r =>
    let rv : Value := .lit (.loc r)
    let addrR := Expr.lit (.loc r)
    let cleanup := cellGetCleanup k.toExpr x.toExpr addrR
    have cleanupClosed : cleanup.Closed [] := by simp [cleanup, addrR]
    have allocated : afterAlloc.subst "r" rv.toExpr =
        Expr.letIn .anon (memcpyExpr addrR (.lit (.int ty.size)) addr) cleanup := by
      simp [afterAlloc, cleanup, addr, addrR, rv]
      rfl
    isimp only [show (Value.lit (.loc r)).toExpr = rv.toExpr from rfl, allocated, addr, addrR]
    iapply wp_get_at E L tid α ty copy alive ptr r cleanup cleanupClosed post $$
      HLft HE Hpool HL Hshr Hr [Hspent Hret]
    iintro Hpool HL Hr
    let jump := Expr.app k.toExpr [rv.toExpr]
    have closed : jump.Closed [] := by simp [jump]
    have code : cleanup = .letIn .anon (deleteExpr 1 x.toExpr) jump := rfl
    isimp only [code]
    iapply wp_delete_then E L tid 1 (uninitOwnership 1) (uninit_ownership_has_size 1) x jump
      closed post $$ HLft HE Hpool HL Hspent [Hret Hr]
    iintro Hpool HL
    iapply Hret $$ %rv Hpool HL Hr
  all_goals
    iunfold boxOwnership at Hr
    icases Hr with ⟨⟩

private theorem get_body_subst (n : Nat) (k x : Value) :
    (cellGetBody n (.var "return") (.var "x")).substValues
      [.anon, .named "return", .named "x"] [cellGet n, k, x] =
        some (cellGetBody n k.toExpr x.toExpr) := by
  simp [Expr.substValues, Expr.substList]

theorem cell_get_type (ty : PackedType GF) (wf : TyWf ty) (copy : PackedCopy ty) :
    TypedVal (cellGet ty.size) (cellGetType ty wf).own := by
  let fp := cellGetParams ty wf
  let params := Vector.singleton (.named "x" : Binder)
  let body := cellGetBody ty.size (.var "return") (.var "x")
  have closed : body.Closed (Binder.names (.anon :: .named "return" :: params.toList)) :=
    (cellGet ty.size).closed
  have checked (α κ : Lft) (k : Value) (args : Vector Value 1) :
      ⊢ typedBody ((fp α).external κ) [(κ, [])] [returnCont κ k (packedBox (fp α).result)]
        (functionInputs (fp α) args) (functionBody .anon (.named "return") params body closed k args) := by
    let x := args[0]
    have single : args = Vector.singleton x := by
      apply Vector.ext
      intro i hi
      obtain rfl : i = 0 := by omega
      exact (Vector.getElem_singleton _).symm
    have values := congrArg Vector.toList single
    let ref := sharedRef α (cellType ty)
    have inputs : functionInputs (fp α) args = [.hasty x.toExpr (packedBox ref)] := by
      unfold functionInputs
      rw [values]
      rfl
    have reduced : functionBody .anon (.named "return") params body closed k args =
        cellGetBody ty.size k.toExpr x.toExpr := by
      unfold functionBody
      rw [values]
      exact congrArg (fun e : Option Expr => e.getD body) (get_body_subst ty.size k x)
    let E := (fp α).external κ
    let ret := returnCont κ k (packedBox ty)
    have mem : (κ, α) ∈ E := by
      simp [E, fp, cellGetParams, cellUnaryParams, sharedRefWf, ty_outlives_E]
    rw [reduced, inputs]
    change ⊢ typedBody E [(κ, [])] [ret] [.hasty x.toExpr (packedBox ref)]
      (cellGetBody ty.size k.toExpr x.toExpr)
    iunfold typedBody
    iintro %tid #HLft #HE Hpool HL HC Hx
    ihave Hx := (type_ctx_value tid x (packedBox ref)).mp $$ Hx
    iapply wp_cell_get_body E [(κ, [])] tid α ty copy (cell_alive_of_external E α κ mem)
      k x (fun _ => iprop(True)) $$ HLft HE Hpool HL Hx [HC]
    iintro %r Hpool HL Hbox
    have jump : ⊢ typedBody E [(κ, [])] [ret] [.hasty r.toExpr (packedBox ty)]
        (.app k.toExpr [r.toExpr]) :=
      typed_body_jump E [ret] ret (Vector.singleton r) List.mem_cons_self
    ihave Hjump := jump
    iunfold typedBody at Hjump
    iapply Hjump $$ %tid HLft HE Hpool HL HC [Hbox]
    iapply (type_ctx_value tid r (packedBox ty)).mpr $$ Hbox
  intro E L
  iunfold typedInstruction
  iintro %tid _ _ Hpool HL _
  let f := cellGet ty.size
  iapply wp_value (show Language.IntoVal f.toExpr f from ⟨rfl⟩)
  iframe Hpool HL
  iapply (type_ctx_value tid f (cellGetType ty wf).own).mpr
  have own : (cellGetType ty wf).own = functionOwnership fp := rfl
  isimp only [own]
  have typed := function_value_own fp .anon (.named "return") params body closed checked tid
  change ⊢ functionOwnership fp tid [f] at typed
  iapply typed

theorem wp_cell_get_registered (ty : PackedType GF) (copy : PackedCopy ty)
    (α : Lft) (tid : NaInvPoolName) (c ptr : Location) (k : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
      ▷ ownedCells ptr ty.own tid -∗
      ▷ mapstoVec c 1 [.lit (.loc ptr)] -∗ ▷ freeable c 1 1 -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
        packedBox ty tid [r] -∗
        (lft_dead G.atomicName α ={⊤}=∗ ▷ ownedCells ptr ty.own tid) -∗
        WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗
      WP (Expr.app (cellGet ty.size).toExpr [k.toExpr, .lit (.loc c)]) {{ post }} := by
  let P := ownedCells ptr ty.own tid
  let cBox : Value := .lit (.loc c)
  iintro #HLft Hpool HL Hpayload Href Hfree Hret
  iapply fupd_wp
  have hE : (↑lftN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  ihave #Hctx := HLft
  iunfold lftCtx at Hctx
  imod bor_create G.atomicName G.intersectionName α P ⊤ hE $$ Hctx Hpayload with ⟨Hbor, Hdead⟩
  imod bor_na α tid (shrCellN ptr) P ⊤ hE $$ Hbor with #Hshared
  imodintro
  let body := cellGetBody ty.size (.var "return") (.var "x")
  let args := [k, cBox]
  have closed : body.Closed (Binder.names [.anon, .named "return", .named "x"]) :=
    (cellGet ty.size).closed
  have subst : body.substValues [.anon, .named "return", .named "x"]
      (.recursive .anon [.named "return", .named "x"] body closed :: args) =
      some (cellGetBody ty.size k.toExpr cBox.toExpr) :=
    get_body_subst ty.size k cBox
  have beta := wp_rec_values (GF := GF) .anon [.named "return", .named "x"]
    body closed args subst post
  have enter : (▷ WP (cellGetBody ty.size k.toExpr cBox.toExpr) {{ post }}) ⊢
      WP (Expr.app (cellGet ty.size).toExpr [k.toExpr, .lit (.loc c)]) {{ post }} := beta
  iapply enter
  inext
  have alive : LocalLifetimeAlive (GF := GF) [] [(α, [])] α :=
    lctx_lft_alive_local [] _ α [] (by simp) (by simp)
  iapply wp_cell_get_body [] [(α, [])] tid α ty copy alive k cBox post $$
    HLft [] Hpool HL [Href Hfree] [Hret Hdead]
  · iunfold externalCtx
    itrivial
  · have shape : packedBox (sharedRef α (cellType ty)) tid [cBox] =
        boxOwnership 1 (sharedRef α (cellType ty)).own tid [.lit (.loc c)] := rfl
    isimp only [shape, boxOwnership]
    isplitr [Hfree]
    · inext
      iexists [.lit (.loc ptr)]
      iframe Href
      have share : (sharedRef α (cellType ty)).own tid [.lit (.loc ptr)] =
          naBorrow α tid (shrCellN ptr) P := rfl
      isimp only [share]
      iexact Hshared
    · iapply later_intro $$ Hfree
  · iintro %r Hpool HL Hresult
    iapply Hret $$ %r Hpool HL Hresult Hdead

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
