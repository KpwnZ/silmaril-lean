module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefMut.Drop.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Cell.Common
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Boxed.Thms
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
  refmutDropReturn refmutDropCleanup refmutDropAfterRead refmutDropBody
  endLifetimeExpr productOffsetPath deleteExpr newExpr
  Expr.letIn Expr.Closed Expr.isClosed Expr.areClosed Expr.substBinder Expr.subst Expr.substEach
  Binder.names Binder.name? List.filterMap

omit [ElemG GF (constOF RefCellGhost)] in
private theorem uninit_zero_to_unit (tid : NaInvPoolName) (v : Value) :
    boxOwnership (GF := GF) 0 (uninitOwnership 0) tid [v] ⊢ packedBox packedUnit tid [v] := by
  change boxOwnership 0 (uninitOwnership 0) tid [v] ⊢ boxOwnership 0 unitOwnership tid [v]
  unfold boxOwnership
  split
  · iintro ⟨Hcells, _⟩
    isplitr []
    · inext
      icases Hcells with ⟨%vs, Hcells, Hsize⟩
      iunfold uninitOwnership at Hsize
      icases Hsize with %size
      iexists vs
      iframe Hcells
      iunfold unitOwnership
      ipureintro
      exact List.length_eq_zero_iff.mp size
    · iapply later_intro
      itrivial
  · exact false_elim

private theorem guard_layout (α : Lft) (ty : PackedType GF) (tid : NaInvPoolName) (vs : List Value) :
    refmutOwnership α ty tid vs ⊢ ⌜∃ value count : Location, vs = [.lit (.loc value), .lit (.loc count)]⌝ := by
  unfold refmutOwnership
  split
  · exact pure_intro ⟨_, _, rfl⟩
  · exact false_elim

omit [ElemG GF (constOF RefCellGhost)] in
theorem wp_refcell_guard_read_count (tid : NaInvPoolName) (own : Ownership GF)
    (layout : ∀ vs, own tid vs ⊢ ⌜∃ value count : Location, vs = [.lit (.loc value), .lit (.loc count)]⌝)
    (x : Value) (after : Expr) (closed : after.Closed ["rc"]) (post : Value → IProp GF) :
    ⊢ boxOwnership 2 own tid [x] -∗
      (∀ (value : Location) (count : Location), own tid [.lit (.loc value), .lit (.loc count)] -∗
        boxOwnership 2 (uninitOwnership 2) tid [x] -∗
        WP (after.subst "rc" (.lit (.loc count))) {{ post }}) -∗
      WP (Expr.letIn (.named "rc") (.read .na1 (productOffsetPath x.toExpr 1)) after) {{ post }} := by
  iintro Hbox Hnext
  cases x
  case' lit literal => cases literal
  case lit.loc l =>
    let x : Value := .lit (.loc l)
    iunfold boxOwnership at Hbox
    icases Hbox with ⟨⟨%vs, Hcells, Hguard⟩, Hfree⟩
    iapply fupd_wp
    have keepGuard := (and_intro (layout vs) .rfl).trans persistent_and_sep_mp
    icases (later_mono keepGuard).trans later_sep.mp $$ Hguard with ⟨Hvalid, Hguard⟩
    imod Hvalid with %valid
    obtain ⟨value, count, rfl⟩ := valid
    have twoCells :
        mapstoVec (GF := GF) l 1 [.lit (.loc value), .lit (.loc count)] =
          iprop(mapsto l 1 (.lit (.loc value)) ∗ mapsto (l.shift 1) 1 (.lit (.loc count)) ∗ True) := rfl
    isimp only [twoCells] at Hcells
    icases Hcells with ⟨Hvalue, Hcount, _⟩
    imodintro
    iapply wp_spawn_let (.named "rc") _ after closed
    let offset := productOffsetPath x.toExpr 1
    have address : evalPath offset = some (.lit (.loc (l.shift 1))) :=
      product_offset_eval x.toExpr l 1 rfl
    let loaded : Value → IProp GF := fun v =>
      iprop(▷ WP (Expr.substBinder (.named "rc") v.toExpr after) {{ post }})
    have bind : WP offset {{ w, WP (Expr.read .na1 w.toExpr) {{ loaded }} }} ⊢
        WP (Expr.read .na1 offset) {{ loaded }} :=
      wp_bind (EvContext.fill ([.read .na1] : Context))
    iapply bind
    ihave Hpath := wp_eval_path (GF := GF) ⊤ offset (.lit (.loc (l.shift 1))) address
    iapply wp_wand $$ Hpath
    iintro %v %eq
    subst v
    isimp only [Value.toExpr]
    ihave Hread := wp_read_na (GF := GF) ⊤ (l.shift 1) 1 (.lit (.loc count)) $$ Hcount
    iapply wp_wand $$ Hread
    iintro %v ⟨%eq, Hcount⟩
    subst v
    iunfold loaded
    inext
    have reduce : Expr.substBinder (.named "rc") (Value.lit (.loc count)).toExpr after =
        after.subst "rc" (.lit (.loc count)) := rfl
    isimp only [reduce]
    iapply Hnext $$ %value %count Hguard [Hvalue Hcount Hfree]
    iunfold boxOwnership
    isplitr [Hfree]
    · inext
      iexists [.lit (.loc value), .lit (.loc count)]
      isimp only [twoCells]
      iframe Hvalue Hcount
      iunfold uninitOwnership
      itrivial
    · iexact Hfree
  all_goals
    iunfold boxOwnership at Hbox
    icases Hbox with ⟨⟩

omit [ElemG GF (constOF RefCellGhost)] in
theorem wp_refcell_guard_cleanup (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (k x : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      boxOwnership 2 (uninitOwnership 2) tid [x] -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
        packedBox packedUnit tid [r] -∗ WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗
      WP (refmutDropCleanup k.toExpr x.toExpr) {{ post }} := by
  iintro #HLft #HE Hpool HL Hbox Hret
  let returnCode := refmutDropReturn k.toExpr
  have returnClosed : returnCode.Closed [] := by simp [returnCode]
  isimp only [show refmutDropCleanup k.toExpr x.toExpr = .letIn .anon (deleteExpr 2 x.toExpr) returnCode from rfl]
  iapply wp_delete_then E L tid 2 (uninitOwnership 2) (uninit_ownership_has_size 2)
    x returnCode returnClosed post $$ HLft HE Hpool HL Hbox [Hret]
  iintro Hpool HL
  let jump := Expr.app k.toExpr [.var "r"]
  have jumpClosed : jump.Closed ["r"] := by simp [jump]
  isimp only [show returnCode = .letIn (.named "r") (newExpr 0) jump from rfl]
  iapply wp_new_then E L tid 0 jump jumpClosed post $$ HLft HE Hpool HL [Hret]
  iintro %r Hpool HL Hresult
  have target : jump.subst "r" r.toExpr = .app k.toExpr [r.toExpr] := by simp [jump]
  isimp only [target]
  iapply Hret $$ %r Hpool HL [Hresult]
  iapply uninit_zero_to_unit tid r $$ Hresult

theorem wp_refmut_drop_body (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (α : Lft) (ty : PackedType GF) (alive : LocalLifetimeAlive (GF := GF) E L α)
    (k x : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      packedBox (refmutType α ty) tid [x] -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
        packedBox packedUnit tid [r] -∗ WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗
      WP (refmutDropBody k.toExpr x.toExpr) {{ post }} := by
  let after := refmutDropAfterRead k.toExpr x.toExpr (.var "rc")
  let cleanup := refmutDropCleanup k.toExpr x.toExpr
  have closed : after.Closed ["rc"] := by simp [after]
  have cleanupClosed : cleanup.Closed [] := by simp [cleanup]
  iintro #HLft #HE Hpool HL Hbox Hret
  isimp only [show packedBox (refmutType α ty) =
    boxOwnership 2 (refmutOwnership α ty) from rfl] at Hbox
  iunfold refmutDropBody
  iapply wp_refcell_guard_read_count tid (refmutOwnership α ty) (guard_layout α ty tid)
    x after closed post $$ Hbox [Hpool HL Hret]
  iintro %value %count Hguard Hbox
  have reduced : after.subst "rc" (.lit (.loc count)) = releaseCountThen count cleanup := by
    simp [after, cleanup, releaseCountThen]
  isimp only [reduced]
  iapply fupd_wp
  isimp only [← local_ctx_at_one L] at HL
  imod alive ⊤ 1 CoPset.subseteq_top $$ HE HL with ⟨%q, Htok, Hrestore⟩
  imodintro
  iapply wp_refmut_release_count α ty tid value count q ⊤ CoPset.subseteq_top
    cleanup cleanupClosed post $$ HLft Htok Hpool Hguard [Hbox Hrestore Hret]
  iintro Htok Hpool
  iapply fupd_wp
  imod Hrestore $$ Htok with HL
  isimp only [local_ctx_at_one L] at HL
  imodintro
  iapply wp_refcell_guard_cleanup E L tid k x post $$ HLft HE Hpool HL Hbox Hret

private theorem drop_body_subst (k x : Value) :
    (refmutDropBody (.var "return") (.var "x")).substValues
      [.anon, .named "return", .named "x"] [refmutDrop, k, x] =
        some (refmutDropBody k.toExpr x.toExpr) := by
  simp [Expr.substValues, Expr.substList]

theorem wp_refmut_drop_call (α : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (k x : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
      packedBox (refmutType α ty) tid [x] -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
        packedBox packedUnit tid [r] -∗ WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗
      WP (Expr.app refmutDrop.toExpr [k.toExpr, x.toExpr]) {{ post }} := by
  let body := refmutDropBody (.var "return") (.var "x")
  have closed : body.Closed (Binder.names [.anon, .named "return", .named "x"]) :=
    refmutDrop.closed
  have beta : (▷ WP (refmutDropBody k.toExpr x.toExpr) {{ post }}) ⊢
      WP (Expr.app refmutDrop.toExpr [k.toExpr, x.toExpr]) {{ post }} :=
    wp_rec_values .anon [.named "return", .named "x"] body closed [k, x] (drop_body_subst k x) post
  have alive : LocalLifetimeAlive (GF := GF) [] [(α, [])] α :=
    lctx_lft_alive_local [] _ α [] (by simp) (by simp)
  iintro #HLft Hpool HL Hbox Hnext
  iapply beta
  inext
  iapply wp_refmut_drop_body [] [(α, [])] tid α ty alive k x post $$
    HLft [] Hpool HL Hbox Hnext
  iunfold externalCtx
  itrivial

theorem refmut_drop_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal refmutDrop (refmutDropType ty wf).own := by
  let fp := refmutDropParams ty wf
  let params := Vector.singleton (.named "x" : Binder)
  let body := refmutDropBody (.var "return") (.var "x")
  have closed : body.Closed (Binder.names (.anon :: .named "return" :: params.toList)) :=
    refmutDrop.closed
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
    have inputs : functionInputs (fp α) args = [.hasty x.toExpr (packedBox (refmutType α ty))] := by
      unfold functionInputs
      rw [values]
      rfl
    have reduced : functionBody .anon (.named "return") params body closed k args =
        refmutDropBody k.toExpr x.toExpr := by
      unfold functionBody
      rw [values]
      exact congrArg (fun e : Option Expr => e.getD body) (drop_body_subst k x)
    let E := (fp α).external κ
    let ret := returnCont (GF := GF) κ k (packedBox packedUnit)
    have mem : (κ, α) ∈ E := by
      simp [E, fp, refmutDropParams, cellUnaryParams, refmutWf, ty_outlives_E]
    rw [reduced, inputs]
    change ⊢ typedBody E [(κ, [])] [ret] [.hasty x.toExpr (packedBox (refmutType α ty))]
      (refmutDropBody k.toExpr x.toExpr)
    iunfold typedBody
    iintro %tid #HLft #HE Hpool HL HK Hx
    ihave Hx := (type_ctx_value tid x (packedBox (refmutType α ty))).mp $$ Hx
    iapply wp_refmut_drop_body E [(κ, [])] tid α ty (cell_alive_of_external E α κ mem)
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
  iapply wp_value (show Language.IntoVal refmutDrop.toExpr refmutDrop from ⟨rfl⟩)
  iframe Hpool HL
  iapply (type_ctx_value tid refmutDrop (refmutDropType ty wf).own).mpr
  have own : (refmutDropType ty wf).own = functionOwnership fp := rfl
  isimp only [own]
  have typed := function_value_own fp .anon (.named "return") params body closed checked tid
  change ⊢ functionOwnership fp tid [refmutDrop] at typed
  iapply typed

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell
