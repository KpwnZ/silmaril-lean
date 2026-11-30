module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Acquire.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Cell.Common
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Access
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.AcquireOption
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Packed
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.RefCell Packed Shared Cell
open Iris Iris.BI Iris.OFE Iris.ProgramLogic Iris.Std Lifetime
open Operational (Location)
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [G : TypeG GF] [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

omit [ElemG GF (constOF RefCellGhost)] in
private theorem closed_value_at (v : Value) (scope : List String) :
    v.toExpr.isClosed scope = true :=
  closed_weaken _ v.closed (larger := scope) (by simp)

omit [ElemG GF (constOF RefCellGhost)] in
private theorem fixed_value (v : Value) (name : String) (arg : Expr) :
    v.toExpr.subst name arg = v.toExpr :=
  subst_eq_self_of_closed _ _ _ v.closed (by simp)

attribute [local simp] closed_value_at fixed_value
  refcellAcquireCleanup refcellAcquireSome refcellAcquireNone refcellAcquireSuccess refmutInitialize
  refcellAcquireDispatch refcellAcquireRead refcellAcquireWithCont refcellAcquireBody
  productOffsetPath sumMemcpyExpr sumUnitExpr sumPayloadPath memcpyExpr deleteExpr newExpr
  Expr.letIn Expr.letCont Expr.Closed Expr.isClosed Expr.areClosed Expr.substBinder Expr.subst Expr.substEach
  Binder.names Binder.name? List.filterMap

private noncomputable def cleanupInputs (α : Lft) (ty : PackedType GF) (x r : Value) : TypeCtx GF :=
  [.hasty r.toExpr (packedBox (refmutOption α ty)), .hasty x.toExpr (boxOwnership 1 (uninitOwnership 1))]

private theorem acquire_read (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (α : Lft) (ty : PackedType GF) (alive : LocalLifetimeAlive (GF := GF) E L α)
    (k x r : Value) (mem : (⟨k, L, 0, fun _ => cleanupInputs α ty x r⟩ : ContCtxEntry GF) ∈ C) :
    ⊢ typedBody E L C
      [.hasty r.toExpr (boxOwnership 3 (uninitOwnership 3)),
        .hasty x.toExpr (packedBox (sharedRef α (refcellType ty)))]
      (refcellAcquireRead k.toExpr r.toExpr x.toExpr) := by
  let ref := sharedRef α (refcellType ty)
  let empty3 := boxOwnership 3 (uninitOwnership (GF := GF) 3)
  let empty1 := boxOwnership 1 (uninitOwnership (GF := GF) 1)
  let opt := packedBox (refmutOption α ty)
  let dispatch := refcellAcquireDispatch k.toExpr r.toExpr (.var "x'")
  let post : Value → IProp GF := fun _ => iprop(⌜True⌝)
  have closed : dispatch.Closed ["x'"] := by simp [dispatch]
  iunfold typedBody
  iintro %tid #HLft #HE Hpool HL HC HT
  have inputs : typeCtx tid [.hasty r.toExpr empty3, .hasty x.toExpr (packedBox ref)] ⊣⊢
      iprop(typeCtx tid [.hasty r.toExpr empty3] ∗ typeCtx tid [.hasty x.toExpr (packedBox ref)]) :=
    type_ctx_append tid [.hasty r.toExpr empty3] [.hasty x.toExpr (packedBox ref)]
  icases inputs.mp $$ HT with ⟨Hr, Hx⟩
  ihave Hr := (type_ctx_value tid r empty3).mp $$ Hr
  ihave Hx := (type_ctx_value tid x (packedBox ref)).mp $$ Hx
  have box : packedBox ref = boxOwnership 1 ref.own := rfl
  isimp only [box] at Hx
  iunfold refcellAcquireRead
  iapply wp_load_single_box_then ref.own (owned_size ref) tid x "x'" dispatch closed post $$
    Hx [Hpool HL HC Hr]
  iintro %v Hview Hspent
  have own : ref.own tid [v] = shrOwnership ((refcellType ty).shared α) tid [v] := rfl
  isimp only [own] at Hview
  cases v
  case' lit literal => cases literal
  case lit.loc base =>
    let addr := Expr.lit (.loc base)
    let yes := refcellAcquireSuccess k.toExpr r.toExpr addr
    let no := refcellAcquireNone k.toExpr r.toExpr
    have yesClosed : yes.Closed [] := by simp [yes, addr]
    have noClosed : no.Closed [] := by simp [no]
    have reduced : dispatch.subst "x'" (Value.lit (.loc base)).toExpr =
        acquireCountThen base yes no := by
      have vaddr : (Value.lit (.loc base)).toExpr = addr := rfl
      simp [vaddr, dispatch, yes, no, addr, acquireCountThen, acquireCountStore]
    isimp only [reduced]
    have view : shrOwnership ((refcellType ty).shared α) tid [.lit (.loc base)] =
        refcellShared ty α tid base := rfl
    isimp only [view] at Hview
    ihave Hnext : (NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ opt tid [r] -∗
        WP (Expr.app k.toExpr []) {{ post }}) $$ [HC Hspent]
    · iintro Hpool HL Hopt
      let entry : ContCtxEntry GF := ⟨k, L, 0, fun _ => cleanupInputs α ty x r⟩
      have jump : ⊢ typedBody E L C (cleanupInputs α ty x r) (.app k.toExpr []) :=
        typed_body_jump E C entry #v[] mem
      ihave Hjump := jump
      iunfold typedBody at Hjump
      iapply Hjump $$ %tid HLft HE Hpool HL HC [Hopt Hspent]
      iunfold cleanupInputs
      iapply value_ctx_cons tid r opt _ $$ Hopt
      iapply (type_ctx_value tid x empty1).mpr $$ Hspent
    iapply fupd_wp
    isimp only [← local_ctx_at_one L] at HL
    imod alive ⊤ 1 CoPset.subseteq_top $$ HE HL with ⟨%q, Htok, Hrestore⟩
    imodintro
    iapply wp_refcell_acquire_shared_cases ty α tid base q ⊤ CoPset.subseteq_top
      yes no yesClosed noClosed post $$ HLft Hview Htok Hpool [Hr Hrestore Hnext]
    isplit
    · iintro Hloan Htok Hpool
      iapply fupd_wp
      imod Hrestore $$ Htok with HL
      isimp only [local_ctx_at_one L] at HL
      imodintro
      iapply wp_refcell_success E L α ty tid k r base post $$ HLft HE Hpool HL Hr Hloan Hnext
    · iintro Htok Hpool
      iapply fupd_wp
      imod Hrestore $$ Htok with HL
      isimp only [local_ctx_at_one L] at HL
      imodintro
      iapply wp_refcell_none E L α ty tid k r post $$ HLft HE Hpool HL Hr Hnext
  all_goals
    iunfold shrOwnership at Hview
    icases Hview with ⟨⟩

private theorem acquire_with_cont (E : ExternalCtx) (κ α : Lft) (ty : PackedType GF)
    (alive : LocalLifetimeAlive (GF := GF) E [(κ, [])] α) (ret x r : Value) :
    ⊢ typedBody E [(κ, [])] [returnCont κ ret (packedBox (refmutOption α ty))]
      [.hasty r.toExpr (boxOwnership 3 (uninitOwnership 3)),
        .hasty x.toExpr (packedBox (sharedRef α (refcellType ty)))]
      (refcellAcquireWithCont ret.toExpr x.toExpr r.toExpr) := by
  let L : LocalCtx := [(κ, [])]
  let optionOwn := packedBox (refmutOption α ty)
  let retEntry := returnCont κ ret optionOwn
  let inputs : Vector Value 0 → TypeCtx GF := fun _ => cleanupInputs α ty x r
  let T : TypeCtx GF := [.hasty r.toExpr (boxOwnership 3 (uninitOwnership 3)),
    .hasty x.toExpr (packedBox (sharedRef α (refcellType ty)))]
  let scope := refcellAcquireRead (.var "k") r.toExpr x.toExpr
  let cleanup := refcellAcquireCleanup ret.toExpr x.toExpr r.toExpr
  have closedScope : scope.Closed ["k"] := by simp [scope]
  have closedCleanup : cleanup.Closed ["k"] := by simp [cleanup]
  change ⊢ typedBody E L [retEntry] T (Expr.letCont (.named "k") #v[].toList cleanup scope)
  iapply type_cont_norec E L L [retEntry] T inputs (.named "k") #v[] cleanup scope
    closedCleanup closedScope $$ [] []
  · iintro %k
    have subst : Expr.substBinder (.named "k") k.toExpr scope =
        refcellAcquireRead k.toExpr r.toExpr x.toExpr := by simp [scope]
    isimp only [subst]
    iapply acquire_read E L _ α ty alive k x r List.mem_cons_self
  · iintro %k %args
    have empty : args = #v[] := by
      apply Vector.ext
      intro i hi
      omega
    subst args
    have body : continuationBody (.named "k") #v[] cleanup k #v[] = cleanup := by
      simp [continuationBody, Expr.substValues, Expr.substList, cleanup]
    isimp only [body, inputs]
    let jump := Expr.app ret.toExpr [r.toExpr]
    have closedJump : jump.Closed [] := by simp [jump]
    have deleted : typedBody E L [retEntry] [.hasty r.toExpr optionOwn] jump ⊢
        typedBody E L [retEntry] (cleanupInputs α ty x r) cleanup :=
      type_delete E L [retEntry] _ [.hasty r.toExpr optionOwn] 1 (uninitOwnership 1)
        (uninit_ownership_has_size 1) x.toExpr jump closedJump (List.Perm.swap _ _ [])
    iapply deleted
    have returned : ⊢ typedBody E L [retEntry] [.hasty r.toExpr optionOwn] jump :=
      typed_body_jump E [retEntry] retEntry (Vector.singleton r) List.mem_cons_self
    iapply returned

private theorem acquire_body (E : ExternalCtx) (κ α : Lft) (ty : PackedType GF)
    (alive : LocalLifetimeAlive (GF := GF) E [(κ, [])] α) (ret x : Value) :
    ⊢ typedBody E [(κ, [])] [returnCont κ ret (packedBox (refmutOption α ty))]
      [.hasty x.toExpr (packedBox (sharedRef α (refcellType ty)))]
      (refcellAcquireBody ret.toExpr x.toExpr) := by
  let input := packedBox (sharedRef α (refcellType ty))
  let C := [returnCont (GF := GF) κ ret (packedBox (refmutOption α ty))]
  let after := refcellAcquireWithCont ret.toExpr x.toExpr (.var "r")
  have afterClosed : after.Closed ["r"] := by simp [after]
  iunfold refcellAcquireBody
  iapply type_new E [(κ, [])] C [.hasty x.toExpr input] (.named "r") 3 after afterClosed (by decide)
  iintro %r
  have subst : Expr.substBinder (.named "r") r.toExpr after =
      refcellAcquireWithCont ret.toExpr x.toExpr r.toExpr := by simp [after]
  isimp only [subst, show (3 : Int).toNat = 3 from rfl]
  iapply acquire_with_cont E κ α ty alive ret x r

private theorem acquire_body_subst (k x : Value) :
    (refcellAcquireBody (.var "return") (.var "x")).substValues
      [.anon, .named "return", .named "x"] [refcellTryBorrowMut, k, x] =
        some (refcellAcquireBody k.toExpr x.toExpr) := by
  simp [Expr.substValues, Expr.substList]

theorem wp_refcell_acquire_call (α : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (ret x : Value) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
      packedBox (sharedRef α (refcellType ty)) tid [x] -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
        packedBox (refmutOption α ty) tid [r] -∗ WP (Expr.app ret.toExpr [r.toExpr]) {{ _v, ⌜True⌝ }}) -∗
      WP (Expr.app refcellTryBorrowMut.toExpr [ret.toExpr, x.toExpr]) {{ _v, ⌜True⌝ }} := by
  let body := refcellAcquireBody (.var "return") (.var "x")
  have closed : body.Closed (Binder.names [.anon, .named "return", .named "x"]) :=
    refcellTryBorrowMut.closed
  let post : Value → IProp GF := fun _ => iprop(⌜True⌝)
  have beta : (▷ WP (refcellAcquireBody ret.toExpr x.toExpr) {{ post }}) ⊢
      WP (Expr.app refcellTryBorrowMut.toExpr [ret.toExpr, x.toExpr]) {{ post }} :=
    wp_rec_values .anon [.named "return", .named "x"] body closed [ret, x] (acquire_body_subst ret x) post
  let L : LocalCtx := [(α, [])]
  let opt := packedBox (refmutOption α ty)
  let entry := returnCont α ret opt
  have alive : LocalLifetimeAlive (GF := GF) [] L α :=
    lctx_lft_alive_local [] _ α [] (by simp [L]) (by simp)
  iintro #HLft Hpool HL Hbox Hnext
  iapply beta
  inext
  ihave Hbody := acquire_body [] α α ty alive ret x
  iunfold typedBody at Hbody
  iapply Hbody $$ %tid HLft [] Hpool HL [Hnext] [Hbox]
  · iunfold externalCtx
    itrivial
  · iunfold contCtx
    iintro %e %mem
    have same : e = entry := List.mem_singleton.mp mem
    subst e
    iunfold contCtxEntry
    isimp only [entry, returnCont]
    iintro %args Hpool HL Hres
    let r := args[0]
    have single : args = Vector.singleton r := by
      apply Vector.ext
      intro i hi
      obtain rfl : i = 0 := by omega
      exact (Vector.getElem_singleton _).symm
    have result : args.toList.map Value.toExpr = [r.toExpr] := by rw [single]; rfl
    isimp only [result]
    iapply Hnext $$ %r Hpool HL
    iapply (type_ctx_value tid r opt).mp $$ Hres
  · iapply (type_ctx_value tid x (packedBox (sharedRef α (refcellType ty)))).mpr $$ Hbox

theorem wp_refcell_busy_option_open (E : ExternalCtx) (L : LocalCtx) (α β : Lft)
    (ty : PackedType GF) (tid : NaInvPoolName) (base : Location) (γ : GName)
    (s : RefCellState) (nonzero : stateCount s ≠ 0) (q : Qp)
    (k r : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ ▷ mapsto base 1 (.lit (.int (stateCount s))) -∗
      ▷ countAuthority γ s -∗ ▷ refcellBranch tid base β ty s -∗
      NonAtomicInvariant.own tid (⊤ \ ↑refcellInvN) -∗
      (▷ refcellInvariant tid base γ β ty -∗ NonAtomicInvariant.own tid (⊤ \ ↑refcellInvN) ={⊤}=∗
        lft_tok G.atomicName q α ∗ NonAtomicInvariant.own tid ⊤) -∗
      (lft_tok G.atomicName q α ={⊤}=∗ localCtx L) -∗
      boxOwnership 3 (uninitOwnership 3) tid [r] -∗
      (NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox (refmutOption α ty) tid [r] -∗
        WP (Expr.app k.toExpr []) {{ post }}) -∗
      WP (refcellAcquireDispatch k.toExpr r.toExpr (.lit (.loc base))) {{ post }} := by
  let yes := refcellAcquireSuccess k.toExpr r.toExpr (.lit (.loc base))
  let no := refcellAcquireNone k.toExpr r.toExpr
  have yesClosed : yes.Closed [] := by simp [yes]
  have noClosed : no.Closed [] := by simp [no]
  have dispatch : refcellAcquireDispatch k.toExpr r.toExpr (.lit (.loc base)) =
      acquireCountThen base yes no := rfl
  iintro #HLft #HE Hcount Hauth Hbranch Hpool Hclose Hrestore Hr Hnext
  isimp only [dispatch]
  iapply wp_refcell_acquire_count_busy_open tid base γ α β ty s nonzero q ⊤
    yes no yesClosed noClosed post $$ HLft Hcount Hauth Hbranch Hpool Hclose [Hrestore Hr Hnext]
  iintro Htok Hpool
  iapply fupd_wp
  imod Hrestore $$ Htok with HL
  imodintro
  iapply wp_refcell_none E L α ty tid k r post $$ HLft HE Hpool HL Hr Hnext

theorem refcell_try_borrow_mut_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal refcellTryBorrowMut (refcellAcquireType ty wf).own := by
  let fp := refcellAcquireParams ty wf
  let params := Vector.singleton (.named "x" : Binder)
  let body := refcellAcquireBody (.var "return") (.var "x")
  have closed : body.Closed (Binder.names (.anon :: .named "return" :: params.toList)) :=
    refcellTryBorrowMut.closed
  have checked (α κ : Lft) (ret : Value) (args : Vector Value 1) :
      ⊢ typedBody ((fp α).external κ) [(κ, [])] [returnCont κ ret (packedBox (fp α).result)]
        (functionInputs (fp α) args) (functionBody .anon (.named "return") params body closed ret args) := by
    let x := args[0]
    have single : args = Vector.singleton x := by
      apply Vector.ext
      intro i hi
      obtain rfl : i = 0 := by omega
      exact (Vector.getElem_singleton _).symm
    have values := congrArg Vector.toList single
    let input := packedBox (sharedRef α (refcellType ty))
    have inputs : functionInputs (fp α) args = [.hasty x.toExpr input] := by
      unfold functionInputs
      rw [values]
      rfl
    have reduced : functionBody .anon (.named "return") params body closed ret args =
        refcellAcquireBody ret.toExpr x.toExpr := by
      unfold functionBody
      rw [values]
      exact congrArg (fun e : Option Expr => e.getD body) (acquire_body_subst ret x)
    let E := (fp α).external κ
    have mem : (κ, α) ∈ E := by
      simp [E, fp, refcellAcquireParams, cellUnaryParams, sharedRefWf, refmutOptionWf, refmutWf, ty_outlives_E]
    have alive := cell_alive_of_external (GF := GF) E α κ mem
    rw [reduced, inputs]
    exact acquire_body E κ α ty alive ret x
  intro E L
  iunfold typedInstruction
  iintro %tid _ _ Hpool HL _
  iapply wp_value (show Language.IntoVal refcellTryBorrowMut.toExpr refcellTryBorrowMut from ⟨rfl⟩)
  iframe Hpool HL
  iapply (type_ctx_value tid refcellTryBorrowMut (refcellAcquireType ty wf).own).mpr
  have own : (refcellAcquireType ty wf).own = functionOwnership fp := rfl
  isimp only [own]
  have typed := function_value_own fp .anon (.named "return") params body closed checked tid
  change ⊢ functionOwnership fp tid [refcellTryBorrowMut] at typed
  iapply typed

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell
