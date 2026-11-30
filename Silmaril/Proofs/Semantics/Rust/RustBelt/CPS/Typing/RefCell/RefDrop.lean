module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Drop.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefMutDrop
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.ReaderRelease

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Cell.Common
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.RefCell Packed Cell
open Iris Iris.BI Iris.OFE Iris.ProgramLogic Iris.Std Lifetime
open Operational (Location)
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [G : TypeG GF] [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

private theorem closed_value_at (v : Value) (scope : List String) :
    v.toExpr.isClosed scope = true :=
  closed_weaken _ v.closed (larger := scope) (by simp)

private theorem fixed_value (v : Value) (x : String) (arg : Expr) :
    v.toExpr.subst x arg = v.toExpr :=
  subst_eq_self_of_closed _ _ _ v.closed (by simp)

attribute [local simp] closed_value_at fixed_value
  refmutDropReturn refmutDropCleanup refDropCountThen refDropAfterCount refDropBody
  endLifetimeExpr productOffsetPath deleteExpr newExpr
  Expr.letIn Expr.Closed Expr.isClosed Expr.areClosed Expr.substBinder Expr.subst Expr.substEach
  Binder.names Binder.name? List.filterMap

private theorem guard_layout (α : Lft) (ty : PackedType GF) (tid : NaInvPoolName) (vs : List Value) :
    refOwnership α ty tid vs ⊢ ⌜∃ value count : Location, vs = [.lit (.loc value), .lit (.loc count)]⌝ := by
  unfold refOwnership
  split
  · exact pure_intro ⟨_, _, rfl⟩
  · exact false_elim

theorem wp_ref_drop_body (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (α : Lft) (ty : PackedType GF) (alive : LocalLifetimeAlive (GF := GF) E L α)
    (k x : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      packedBox (refType α ty) tid [x] -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
        packedBox packedUnit tid [r] -∗ WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗
      WP (refDropBody k.toExpr x.toExpr) {{ post }} := by
  let after := refDropCountThen (.var "rc") (refmutDropCleanup k.toExpr x.toExpr)
  let cleanup := refmutDropCleanup k.toExpr x.toExpr
  have closed : after.Closed ["rc"] := by simp [after]
  have cleanupClosed : cleanup.Closed [] := by simp [cleanup]
  iintro #HLft #HE Hpool HL Hbox Hret
  isimp only [show packedBox (refType α ty) =
    boxOwnership 2 (refOwnership α ty) from rfl] at Hbox
  iunfold refDropBody
  iapply wp_refcell_guard_read_count tid (refOwnership α ty) (guard_layout α ty tid)
    x after closed post $$ Hbox [Hpool HL Hret]
  iintro %value %count Hguard Hbox
  have reduced : after.subst "rc" (.lit (.loc count)) = refDropCountThen (.lit (.loc count)) cleanup := by
    simp [after, cleanup]
  isimp only [reduced]
  iapply fupd_wp
  isimp only [← local_ctx_at_one L] at HL
  imod alive ⊤ 1 CoPset.subseteq_top $$ HE HL with ⟨%q, Htok, Hrestore⟩
  imodintro
  iapply wp_ref_drop_count α ty tid value count q ⊤ CoPset.subseteq_top
    cleanup cleanupClosed post $$ HLft Htok Hpool Hguard [Hbox Hrestore Hret]
  iintro Htok Hpool
  iapply fupd_wp
  imod Hrestore $$ Htok with HL
  isimp only [local_ctx_at_one L] at HL
  imodintro
  iapply wp_refcell_guard_cleanup E L tid k x post $$ HLft HE Hpool HL Hbox Hret

private theorem drop_body_subst (k x : Value) :
    (refDropBody (.var "return") (.var "x")).substValues
      [.anon, .named "return", .named "x"] [refDrop, k, x] =
        some (refDropBody k.toExpr x.toExpr) := by
  simp [Expr.substValues, Expr.substList]

theorem wp_ref_drop_call (α : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (k x : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
      packedBox (refType α ty) tid [x] -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
        packedBox packedUnit tid [r] -∗ WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗
      WP (Expr.app refDrop.toExpr [k.toExpr, x.toExpr]) {{ post }} := by
  let body := refDropBody (.var "return") (.var "x")
  have closed : body.Closed (Binder.names [.anon, .named "return", .named "x"]) :=
    refDrop.closed
  have beta : (▷ WP (refDropBody k.toExpr x.toExpr) {{ post }}) ⊢
      WP (Expr.app refDrop.toExpr [k.toExpr, x.toExpr]) {{ post }} :=
    wp_rec_values .anon [.named "return", .named "x"] body closed [k, x] (drop_body_subst k x) post
  have alive : LocalLifetimeAlive (GF := GF) [] [(α, [])] α :=
    lctx_lft_alive_local [] _ α [] (by simp) (by simp)
  iintro #HLft Hpool HL Hbox Hnext
  iapply beta
  inext
  iapply wp_ref_drop_body [] [(α, [])] tid α ty alive k x post $$
    HLft [] Hpool HL Hbox Hnext
  iunfold externalCtx
  itrivial

theorem ref_drop_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal refDrop (refDropType ty wf).own := by
  let fp := refDropParams ty wf
  let params := Vector.singleton (.named "x" : Binder)
  let body := refDropBody (.var "return") (.var "x")
  have closed : body.Closed (Binder.names (.anon :: .named "return" :: params.toList)) :=
    refDrop.closed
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
    have inputs : functionInputs (fp α) args = [.hasty x.toExpr (packedBox (refType α ty))] := by
      unfold functionInputs
      rw [values]
      rfl
    have reduced : functionBody .anon (.named "return") params body closed k args =
        refDropBody k.toExpr x.toExpr := by
      unfold functionBody
      rw [values]
      exact congrArg (fun e : Option Expr => e.getD body) (drop_body_subst k x)
    let E := (fp α).external κ
    let ret := returnCont (GF := GF) κ k (packedBox packedUnit)
    have mem : (κ, α) ∈ E := by
      simp [E, fp, refDropParams, cellUnaryParams, refWf, ty_outlives_E]
    rw [reduced, inputs]
    change ⊢ typedBody E [(κ, [])] [ret] [.hasty x.toExpr (packedBox (refType α ty))]
      (refDropBody k.toExpr x.toExpr)
    iunfold typedBody
    iintro %tid #HLft #HE Hpool HL HK Hx
    ihave Hx := (type_ctx_value tid x (packedBox (refType α ty))).mp $$ Hx
    iapply wp_ref_drop_body E [(κ, [])] tid α ty (cell_alive_of_external E α κ mem)
      k x (fun _ => iprop(True)) $$ HLft HE Hpool HL Hx [HK]
    iintro %r Hpool HL Hr
    have jump : ⊢ typedBody E [(κ, [])] [ret] [.hasty r.toExpr (packedBox packedUnit)]
        (.app k.toExpr [r.toExpr]) :=
      typed_body_jump E [ret] ret (Vector.singleton r) List.mem_cons_self
    ihave Hjump := jump
    iunfold typedBody at Hjump
    iapply Hjump $$ %tid HLft HE Hpool HL HK [Hr]
    iapply (type_ctx_value tid r (packedBox packedUnit)).mpr $$ Hr
  intro E L
  iunfold typedInstruction
  iintro %tid _ _ Hpool HL _
  iapply wp_value (show Language.IntoVal refDrop.toExpr refDrop from ⟨rfl⟩)
  iframe Hpool HL
  iapply (type_ctx_value tid refDrop (refDropType ty wf).own).mpr
  have own : (refDropType ty wf).own = functionOwnership fp := rfl
  isimp only [own]
  have typed := function_value_own fp .anon (.named "return") params body closed checked tid
  change ⊢ functionOwnership fp tid [refDrop] at typed
  iapply typed

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell
