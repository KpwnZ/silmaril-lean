module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.AllocMoveDelete.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Memcpy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.AllocMoveDelete
open Iris Iris.BI Iris.ProgramLogic Lifetime
open Operational (Location)

section
variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private noncomputable abbrev intBox : Ownership GF := boxOwnership 1 integerOwnership

-- Binary product ownership for the two known size-one components.
private noncomputable def pairAt (left right : Location) : Ownership GF := fun tid vs =>
  iprop(⌜vs = [.lit (.loc left), .lit (.loc right)]⌝ ∗
    intBox tid [.lit (.loc left)] ∗ intBox tid [.lit (.loc right)])

private theorem pair_size (left right : Location) :
    OwnershipHasSize (pairAt (GF := GF) left right) 2 := by
  intro tid vs
  iunfold pairAt
  iintro ⟨%eq, _, _⟩
  subst vs
  ipureintro
  rfl

private noncomputable abbrev retCtx (κ : Lft) (k : Value) : List (ContCtxEntry GF) :=
  [returnCont κ k (boxOwnership 0 unitOwnership)]

private theorem return_unit (κ : Lft) (k : Value) :
    ⊢ typedBody [] [(κ, [])] (retCtx (GF := GF) κ k) [] (.app k.toExpr [unitAddress.toExpr]) := by
  let ret := returnCont κ k (boxOwnership (GF := GF) 0 unitOwnership)
  let args : Vector Value ret.arity := Vector.singleton unitAddress
  have jump := typed_body_jump [] [ret] ret args List.mem_cons_self
  iunfold typedBody
  iintro %tid HLft HE Hpool HL HC _
  ihave Hjump := jump
  iunfold typedBody at Hjump
  have lifetimes : ret.lifetimes = [(κ, [])] := rfl
  have inputs : ret.inputs args = [.hasty unitAddress.toExpr (boxOwnership 0 unitOwnership)] := rfl
  have call : Expr.app ret.continuation.toExpr (args.toList.map Value.toExpr) =
      .app k.toExpr [unitAddress.toExpr] := rfl
  isimp only [lifetimes, inputs, call] at Hjump
  iapply Hjump $$ %tid HLft HE Hpool HL HC []
  iapply (type_ctx_value tid unitAddress _).mpr
  iapply (box_unit_ownership tid unitAddress).mpr
  iunfold boxUnitOwn
  ipureintro
  exact ⟨⟨0, 0⟩, rfl⟩

private theorem wp_let_value (binder : Binder) (rhs body : Expr)
    (closed : body.Closed (Binder.names [.anon, binder])) (post : Value → IProp GF) :
    WP rhs {{ v, ▷ WP (Expr.substBinder binder v.toExpr body) {{ post }} }} ⊢
      WP (Expr.letIn binder rhs body) {{ post }} := by
  let fn := Value.recursive .anon [binder] body closed
  have bind :
      WP rhs {{ v, WP (Expr.app fn.toExpr [v.toExpr]) {{ post }} }} ⊢
        WP (Expr.letIn binder rhs body) {{ post }} :=
    wp_bind (EvContext.fill ([.appR fn [] []] : Context))
  iintro H
  iapply bind
  iapply wp_wand $$ H
  iintro %v H
  iapply wp_rec_one .anon binder body closed v
  have step : unaryBody .anon binder body v = Expr.substBinder binder v.toExpr body := rfl
  isimp only [step]
  iexact H

private theorem type_delete_children (κ : Lft) (k : Value) (left right : Location) :
    ⊢ typedBody [] [(κ, [])] (retCtx (GF := GF) κ k)
      [.hasty (.lit (.loc left)) intBox, .hasty (.lit (.loc right)) intBox]
      (deleteChildren (.lit (.loc left)) (.lit (.loc right)) k.toExpr) := by
  let jump := Expr.app k.toExpr [unitAddress.toExpr]
  let tail := Expr.letIn .anon (deleteExpr 1 (.lit (.loc right))) jump
  have closedJump : jump.Closed [] := by
    change (k.toExpr.isClosed [] && true) = true
    simpa using k.closed
  have closedTail : tail.Closed [] := by
    change ((k.toExpr.isClosed [] && true) && true) = true
    simpa using k.closed
  iunfold deleteChildren
  iapply type_delete [] [(κ, [])] (retCtx κ k) _ [.hasty (.lit (.loc right)) intBox]
    1 integerOwnership integer_ownership_has_size (.lit (.loc left)) tail closedTail
    (List.Perm.refl _)
  iapply type_delete [] [(κ, [])] (retCtx κ k) _ []
    1 integerOwnership integer_ownership_has_size (.lit (.loc right)) jump closedJump
    (List.Perm.refl _)
  exact return_unit κ k

private theorem type_delete_destination (κ : Lft) (k dst : Value) (left right : Location) :
    ⊢ typedBody [] [(κ, [])] (retCtx (GF := GF) κ k)
      [.hasty dst.toExpr (boxOwnership 2 (pairAt left right))]
      (deleteDestination dst.toExpr (.lit (.loc left)) (.lit (.loc right)) k.toExpr) := by
  iunfold typedBody
  iintro %tid HLft HE Hpool HL HC Hdst
  ihave Hbox := (type_ctx_value tid dst _).mp $$ Hdst
  cases dst
  case' lit lit => cases lit
  case lit.loc l =>
    -- Keep the nested owners when freeing the backing storage of the pair.
    iunfold boxOwnership at Hbox
    icases Hbox with ⟨⟨%vs, Hcells, Hown⟩, Hfree⟩
    iunfold pairAt at Hown
    icases Hown with ⟨Heq, Hleft, Hright⟩
    iunfold deleteDestination
    iapply fupd_wp
    imod Heq with %eq
    subst vs
    imodintro
    let tail := deleteChildren (.lit (.loc left)) (.lit (.loc right)) k.toExpr
    have closedTail : tail.Closed [] := by
      change (((k.toExpr.isClosed [] && true) && true) && true) = true
      simpa using k.closed
    have locExpr : (Value.lit (.loc l)).toExpr = .lit (.loc l) := rfl
    isimp only [locExpr]
    iapply wp_let_value .anon _ tail closedTail
    ihave Hfreed := wp_free_later (GF := GF) ⊤ l [.lit (.loc left), .lit (.loc right)] $$
      [$Hcells $Hfree]
    iapply wp_wand $$ Hfreed
    iintro %_ _
    inext
    iunfold Expr.substBinder
    ihave Htail := type_delete_children κ k left right
    iunfold typedBody at Htail
    iapply Htail $$ %tid HLft HE Hpool HL HC [Hleft Hright]
    isimp only [typeCtx]
    isplitl [Hleft]
    · iapply (tctx_hasty_val' tid (.lit (.loc left)) (.lit (.loc left)) intBox rfl).mpr $$ Hleft
    · isplitl [Hright]
      · iapply (tctx_hasty_val' tid (.lit (.loc right)) (.lit (.loc right)) intBox rfl).mpr $$ Hright
      · itrivial
  all_goals
    iunfold boxOwnership at Hbox
    icases Hbox with ⟨⟩

private theorem type_allocate_destination (κ : Lft) (k : Value) (src left right : Location) :
    ⊢ typedBody [] [(κ, [])] (retCtx (GF := GF) κ k)
      [.hasty (.lit (.loc src)) (boxOwnership 2 (pairAt left right))]
      (allocateDestination (.lit (.loc src)) (.lit (.loc left)) (.lit (.loc right)) k.toExpr) := by
  let L : LocalCtx := [(κ, [])]
  let C := retCtx (GF := GF) κ k
  let pSrc := Expr.lit (.loc src)
  let own := pairAt (GF := GF) left right
  let full := boxOwnership 2 own
  let empty := boxOwnership 2 (uninitOwnership (GF := GF) 2)
  let source := TypeCtxEntry.hasty pSrc full
  let body := moveAndDelete (.var "destination") pSrc (.lit (.loc left)) (.lit (.loc right)) k.toExpr
  have closedBody : body.Closed ["destination"] := by
    have kClosed := closed_weaken _ k.closed (larger := ["destination"]) (by simp)
    simpa [body, pSrc, moveAndDelete, deleteDestination, deleteChildren, memcpyExpr, memcpyFn,
      deleteExpr, deleteFn, Value.toExpr, unitAddress, Expr.letIn, Expr.Closed, Expr.isClosed,
      Expr.areClosed, Binder.names, Binder.name?, List.filterMap] using kClosed
  iunfold allocateDestination
  iapply type_new [] L C [source] (.named "destination") 2 body closedBody (by decide)
  iintro %v
  have fixed (w : Value) : w.toExpr.subst "destination" v.toExpr = w.toExpr :=
    subst_eq_self_of_closed _ "destination" v.toExpr w.closed (by simp)
  have bindDst : Expr.substBinder (.named "destination") v.toExpr body =
      moveAndDelete v.toExpr pSrc (.lit (.loc left)) (.lit (.loc right)) k.toExpr := by
    simp [body, pSrc, moveAndDelete, deleteDestination, deleteChildren, memcpyExpr, deleteExpr,
      Expr.letIn, Expr.substBinder, Expr.subst, Expr.substEach, Binder.names, Binder.name?, fixed]
  have allocatedSize : (2 : Int).toNat = 2 := rfl
  isimp only [bindDst, allocatedSize, moveAndDelete]
  let cleanup := deleteDestination v.toExpr (.lit (.loc left)) (.lit (.loc right)) k.toExpr
  let tail := Expr.letIn .anon (deleteExpr 2 pSrc) cleanup
  have closedCleanup : cleanup.Closed [] := by
    simp [cleanup, deleteDestination, deleteChildren, deleteExpr,
      Expr.letIn, Expr.Closed, Expr.isClosed, Expr.areClosed, Binder.names, Binder.name?, List.filterMap,
      v.closed, k.closed, deleteFn.closed, unitAddress.closed]
  have closedTail : tail.Closed [] := by
    simpa [tail, pSrc, deleteExpr, deleteFn, Value.toExpr, Expr.letIn, Expr.Closed, Expr.isClosed,
      Expr.areClosed, Binder.names, Binder.name?, List.filterMap] using closedCleanup
  let destination := TypeCtxEntry.hasty v.toExpr empty
  let updated := TypeCtxEntry.hasty v.toExpr full
  let moved := TypeCtxEntry.hasty pSrc empty
  have sized := uninit_ownership_has_size (GF := GF) 2
  iapply type_memcpy_extract [] L C [destination, source] []
    2 own empty full full empty (pair_size left right)
    (write_box [] L 2 (uninitOwnership 2) own sized (pair_size left right))
    (read_box_move [] L 2 own (pair_size left right)) 2 rfl v.toExpr pSrc tail closedTail
    (tctx_extract_ctx_perm [] L (List.Perm.refl _))
  iapply type_delete [] L C [updated, moved] [updated]
    2 (uninitOwnership 2) sized pSrc cleanup closedCleanup (List.Perm.swap moved updated [])
  exact type_delete_destination κ k v left right

-- These positive allocations and writes establish the concrete box resources.
private theorem wp_allocate_then (x : String) (n : Int) (positive : 0 < n) (body : Expr)
    (closed : body.Closed [x]) :
    (∀ l : Location, freeable (GF := GF) l 1 n.toNat -∗
      mapstoVec l 1 (List.replicate n.toNat (.lit .poison)) -∗
      WP (body.subst x (.lit (.loc l))) {{ _v, ⌜True⌝ }}) ⊢
    WP (Expr.letIn (.named x) (.alloc (.lit (.int n))) body) {{ _v, ⌜True⌝ }} := by
  iintro Hnext
  iapply wp_let_value (.named x) _ body closed
  ihave Halloc := wp_alloc (GF := GF) ⊤ positive
  iapply wp_wand $$ Halloc
  iintro %v ⟨%l, %eq, Hfree, Hcells⟩
  subst v
  inext
  isimp only [Expr.substBinder, Value.toExpr]
  iapply Hnext $$ %l Hfree Hcells

private theorem wp_initialize_then (p : Expr) (l : Location) (v : Operational.Literal) (body : Expr)
    (eval : evalPath p = some (.lit (.loc l))) (closed : body.Closed []) :
    mapsto (GF := GF) l 1 (.lit .poison) -∗
      (mapsto l 1 (.lit v) -∗ WP body {{ _v, ⌜True⌝ }}) -∗
      WP (Expr.letIn .anon (.write .na1 p (.lit v)) body) {{ _v, ⌜True⌝ }} := by
  iintro Hcell Hnext
  iapply wp_let_value .anon _ body closed
  have bind (post : Value → IProp GF) :
      WP p {{ w, WP (Expr.write .na1 w.toExpr (.lit v)) {{ post }} }} ⊢
        WP (Expr.write .na1 p (.lit v)) {{ post }} :=
    wp_bind (EvContext.fill ([.writeL .na1 (.lit v)] : Context))
  iapply bind
  ihave Hpath := wp_eval_path ⊤ p (.lit (.loc l)) eval
  iapply wp_wand $$ Hpath
  iintro %w %same
  subst w
  have value : (Expr.lit v).toValue = some (.lit v) := rfl
  ihave Hwrite := wp_write_na (GF := GF) ⊤ l (.lit .poison) value $$ [Hcell]
  · inext
    iexact Hcell
  isimp only [Value.toExpr, Expr.substBinder]
  iapply wp_wand $$ Hwrite
  iintro %_ ⟨_, Hcell⟩
  inext
  iapply Hnext $$ Hcell

private theorem int_box_initialized (tid : NaInvPoolName) (l : Location) (n : Int) :
    freeable (GF := GF) l 1 1 ∗ mapsto l 1 (.lit (.int n)) ⊢
      intBox tid [.lit (.loc l)] := by
  iintro ⟨Hfree, Hcell⟩
  isimp only [intBox, boxOwnership]
  isplitl [Hcell]
  · inext
    iexists [.lit (.int n)]
    isimp only [mapstoVec, integerOwnership]
    iframe Hcell
    ipureintro
    exact ⟨n, rfl⟩
  · inext
    iexact Hfree

section

attribute [local simp] allocateRight allocateSource initializeSource allocateDestination
  moveAndDelete deleteDestination deleteChildren newExpr deleteExpr memcpyExpr Expr.letIn
  Expr.isClosed Expr.areClosed Expr.subst Expr.substEach Expr.substBinder
  Binder.names Binder.name? List.filterMap

private theorem type_initialize (κ : Lft) (k : Value) :
    ⊢ typedBody [] [(κ, [])] (retCtx (GF := GF) κ k) [] (allocMoveDeleteBody k.toExpr) := by
  iunfold typedBody
  iintro %tid HLft HE Hpool HL HC _
  have fixed (v : Value) (x : String) (l : Location) :
      v.toExpr.subst x (.lit (.loc l)) = v.toExpr :=
    subst_eq_self_of_closed _ x _ v.closed (by simp)
  have valueClosed (v : Value) (scope : List String) : v.toExpr.isClosed scope = true :=
    closed_weaken _ v.closed (by simp)
  iunfold allocMoveDeleteBody
  iapply wp_allocate_then "left" 1 (by decide) _ ?_
  · simp [Expr.Closed, valueClosed]
  iintro %left HleftFree HleftCells
  have bindLeft : (allocateRight (.var "left") k.toExpr).subst "left" (.lit (.loc left)) =
      allocateRight (.lit (.loc left)) k.toExpr := by simp [fixed]
  isimp only [bindLeft]
  iunfold allocateRight
  iapply wp_allocate_then "right" 1 (by decide) _ ?_
  · simp [Expr.Closed, valueClosed]
  iintro %right HrightFree HrightCells
  have bindRight : (allocateSource (.lit (.loc left)) (.var "right") k.toExpr).subst
      "right" (.lit (.loc right)) = allocateSource (.lit (.loc left)) (.lit (.loc right)) k.toExpr := by
    simp [fixed]
  isimp only [bindRight]
  iunfold allocateSource
  iapply wp_allocate_then "source" 2 (by decide) _ ?_
  · simp [Expr.Closed, valueClosed]
  iintro %src HsrcFree HsrcCells
  have bindSrc : (initializeSource (.var "source") (.lit (.loc left)) (.lit (.loc right))
      k.toExpr).subst "source" (.lit (.loc src)) =
      initializeSource (.lit (.loc src)) (.lit (.loc left)) (.lit (.loc right)) k.toExpr := by
    simp [fixed]
  isimp only [bindSrc]
  iunfold initializeSource
  have one : (1 : Int).toNat = 1 := rfl
  have two : (2 : Int).toNat = 2 := rfl
  isimp only [one, two] at HleftFree HrightFree HsrcFree
  isimp only [one, two, List.replicate_succ, List.replicate_zero, mapstoVec] at HleftCells HrightCells HsrcCells
  icases HleftCells with ⟨Hleft, _⟩
  icases HrightCells with ⟨Hright, _⟩
  icases HsrcCells with ⟨Hsrc, HsrcNext, _⟩
  iapply wp_initialize_then (.lit (.loc left)) left (.int 17) _ rfl ?_ $$ Hleft
  · simp [Expr.Closed, valueClosed]
  iintro Hleft
  iapply wp_initialize_then (.lit (.loc right)) right (.int (-9)) _ rfl ?_ $$ Hright
  · simp [Expr.Closed, valueClosed]
  iintro Hright
  iapply wp_initialize_then (.lit (.loc src)) src (.loc left) _ rfl ?_ $$ Hsrc
  · simp [Expr.Closed, valueClosed]
  iintro Hsrc
  iapply wp_initialize_then (.binOp .offset (.lit (.loc src)) (.lit (.int 1)))
    (src.shift 1) (.loc right) _ rfl ?_ $$ HsrcNext
  · simp [Expr.Closed, valueClosed]
  iintro HsrcNext
  ihave Htail := type_allocate_destination κ k src left right
  iunfold typedBody at Htail
  iapply Htail $$ %tid HLft HE Hpool HL HC [HleftFree Hleft HrightFree Hright HsrcFree Hsrc HsrcNext]
  isimp only [typeCtx]
  isplitl
  · iapply (tctx_hasty_val' tid (.lit (.loc src)) (.lit (.loc src)) _ rfl).mpr
    isimp only [boxOwnership]
    isplitr [HsrcFree]
    · inext
      iexists [.lit (.loc left), .lit (.loc right)]
      isimp only [mapstoVec, pairAt]
      isplitl [Hsrc HsrcNext]
      · iframe Hsrc HsrcNext
      · isplitl []
        · ipureintro
          trivial
        · isplitl [HleftFree Hleft]
          · iapply int_box_initialized tid left 17 $$ [$HleftFree $Hleft]
          · iapply int_box_initialized tid right (-9) $$ [$HrightFree $Hright]
    · inext
      iexact HsrcFree
  · itrivial

end

theorem alloc_move_delete_main_typed :
    TypedVal (GF := GF) allocMoveDeleteMain mainType := by
  apply typed_val_nullary
  intro _ κ k
  have bindReturn : unaryBody .anon (.named "return") (allocMoveDeleteBody (.var "return")) k =
      allocMoveDeleteBody k.toExpr := rfl
  rw [bindReturn]
  exact type_initialize κ k

end

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
