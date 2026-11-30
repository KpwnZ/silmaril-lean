module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.Client.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Conditional.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed
open Iris Iris.BI Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private def flag (again : Bool) : Value := .lit (.int (if again then 1 else 0))

private noncomputable def deleteInputs (frame : TypeCtxEntry GF) (args : Vector Value 2) :
    TypeCtx GF :=
  [frame, .hasty args[0].toExpr (boxOwnership 1 integerOwnership),
    .hasty args[1].toExpr boolOwnership]

private theorem delete_inputs_flag (L : LocalCtx) (frame : TypeCtxEntry GF) (p : Value)
    (extra : TypeCtx GF) (again : Bool) :
    TypeCtxIncl [] L (frame :: .hasty p.toExpr (boxOwnership 1 integerOwnership) :: extra)
      (deleteInputs frame #v[p, flag again]) := by
  intro tid q
  have inputShape : deleteInputs frame #v[p, flag again] =
      [frame, .hasty p.toExpr (boxOwnership 1 integerOwnership),
        .hasty (flag again).toExpr boolOwnership] := rfl
  simp only [inputShape, typeCtx]
  iintro _ _ HL ⟨Hframe, Hbox, _⟩
  imodintro
  iframe HL Hframe Hbox
  isplitl []
  · iapply (tctx_hasty_val' tid (flag again).toExpr (flag again) boolOwnership
      (toValue_toExpr _)).mpr
    iunfold boolOwnership
    ipureintro
    cases again
    · exact Or.inl rfl
    · exact Or.inr rfl
  · itrivial

private theorem recursive_delete_branches (L : LocalCtx) (loop k p test : Value)
    (frame : TypeCtxEntry GF) :
    let inputs := deleteInputs frame
    let self : ContCtxEntry GF := ⟨loop, L, 2, inputs⟩
    let ret : ContCtxEntry GF := ⟨k, L, 0, fun _ => [frame]⟩
    let no := Expr.letIn .anon (deleteExpr 1 p.toExpr) (.app k.toExpr [])
    let yes := Expr.app loop.toExpr [p.toExpr, .lit (.int 0)]
    (⊢ typedBody [] L [self, ret] (inputs #v[p, test]) (.case test.toExpr [no, yes])) := by
  let inputs := deleteInputs frame
  let self : ContCtxEntry GF := ⟨loop, L, 2, inputs⟩
  let ret : ContCtxEntry GF := ⟨k, L, 0, fun _ => [frame]⟩
  let C := [self, ret]
  let owned : TypeCtxEntry GF := .hasty p.toExpr (boxOwnership 1 integerOwnership)
  let condition : TypeCtxEntry GF := .hasty test.toExpr boolOwnership
  let jump := Expr.app k.toExpr []
  let no := Expr.letIn .anon (deleteExpr 1 p.toExpr) jump
  let yes := Expr.app loop.toExpr [p.toExpr, .lit (.int 0)]
  change ⊢ typedBody [] L C [frame, owned, condition] (.case test.toExpr [no, yes])
  iapply type_if [] L C [frame, owned, condition] test.toExpr yes no (by simp [condition]) $$ [] []
  · iapply typed_body_tctx_incl [] L C (delete_inputs_flag L frame p [condition] false) yes
    exact typed_body_jump [] C self #v[p, flag false] List.mem_cons_self
  · have closed : jump.Closed [] := by
      simpa [jump, Expr.Closed, Expr.isClosed, Expr.areClosed] using k.closed
    have take := tctx_extract_hasty_further [] L p.toExpr (boxOwnership 1 integerOwnership) frame
      (tctx_extract_hasty_here_eq [] L p.toExpr p.toExpr (boxOwnership 1 integerOwnership)
        [condition] rfl)
    have extract : TypeCtxExtractCtx [] L [owned] [frame, owned, condition] [frame, condition] :=
      take
    iapply type_seq [] L C [frame, owned, condition] [frame, condition] [owned] []
      (deleteExpr 1 p.toExpr) jump closed
      (type_delete_instr [] L 1 integerOwnership integer_ownership_has_size p.toExpr) extract
    isimp only [List.nil_append]
    have keep : TypeCtxIncl [] L [frame, condition] [frame] := by
      intro tid q
      simp only [typeCtx]
      iintro _ _ HL ⟨Hframe, _, _⟩
      imodintro
      iframe HL Hframe
    iapply typed_body_tctx_incl [] L C keep jump
    exact typed_body_jump [] C ret #v[] (by simp [C])

theorem recursive_continuation_delete (child parent : Lft) (p k : Value) (frame : TypeCtxEntry GF) :
    let ret : ContCtxEntry GF := ⟨k, [(parent, [])], 0, fun _ => [frame]⟩
    (⊢ typedBody [] [(child, [parent]), (parent, [])] [ret]
      [frame, .blocked p.toExpr child (boxOwnership 1 integerOwnership)] (recursiveDeleteExpr p k)) := by
  let L : LocalCtx := [(parent, [])]
  let Lbody := (child, [parent]) :: L
  let ret : ContCtxEntry GF := ⟨k, L, 0, fun _ => [frame]⟩
  let blocked : TypeCtxEntry GF := .blocked p.toExpr child (boxOwnership 1 integerOwnership)
  let owned : TypeCtxEntry GF := .hasty p.toExpr (boxOwnership 1 integerOwnership)
  let name := Binder.named "loop"
  let params : Vector Binder 2 := #v[.named "box", .named "again"]
  let cont := deleteContinuationBody k
  let outer := Expr.letIn .anon endLifetimeExpr (.app (.var "loop") [p.toExpr, .lit (.int 1)])
  have closedValue (w : Value) (scope : List String) : w.toExpr.isClosed scope = true :=
    closed_weaken _ w.closed (by simp)
  have closedCont : cont.Closed (Binder.names (name :: params.toList)) := by
    simp [cont, deleteContinuationBody, deleteExpr, name, params, Expr.letIn, Expr.Closed,
      Expr.isClosed, Expr.areClosed, Binder.names, Binder.name?, closedValue]
  have closedBody : outer.Closed (Binder.names [name]) := by
    simp [outer, endLifetimeExpr, name, Expr.letIn, Expr.Closed, Expr.isClosed, Expr.areClosed,
      Binder.names, Binder.name?, closedValue]
  change ⊢ typedBody [] Lbody [ret] [frame, blocked] (.letCont name params.toList cont outer)
  iapply type_cont [] L Lbody [ret] [frame, blocked] (deleteInputs frame)
    name params cont outer closedCont closedBody $$ [] []
  · iintro %loop
    let self : ContCtxEntry GF := ⟨loop, L, 2, deleteInputs frame⟩
    let jump := Expr.app loop.toExpr [p.toExpr, .lit (.int 1)]
    have fixed (w arg : Value) : w.toExpr.subst "loop" arg.toExpr = w.toExpr :=
      subst_eq_self_of_closed _ "loop" arg.toExpr w.closed (by simp)
    have instantiate : Expr.substBinder name loop.toExpr outer = .letIn .anon endLifetimeExpr jump := by
      simp [outer, jump, name, Expr.substBinder, Expr.letIn, Expr.subst, Expr.substEach,
        Binder.names, Binder.name?, fixed, endLifetimeExpr]
    isimp only [instantiate]
    have closedJump : jump.Closed [] := by
      simp [jump, Expr.Closed, Expr.isClosed, Expr.areClosed, closedValue]
    have unblock : UnblockTctx child [frame, blocked] [frame, owned] := by
      dsimp only [blocked, owned]
      infer_instance
    iapply type_endlft [] L [self, ret] [frame, blocked] [frame, owned] child [parent]
      jump closedJump unblock
    iapply typed_body_tctx_incl [] L [self, ret] (delete_inputs_flag L frame p [] true) jump
    exact typed_body_jump [] [self, ret] self #v[p, flag true] List.mem_cons_self
  · iintro !> %loop %args
    have pair : args = #v[args[0], args[1]] := by
      apply Vector.ext
      intro i hi
      have casesI : i = 0 ∨ i = 1 := by omega
      rcases casesI with rfl | rfl <;> rfl
    have fixed (w arg : Value) (x : String) : w.toExpr.subst x arg.toExpr = w.toExpr :=
      subst_eq_self_of_closed _ x arg.toExpr w.closed (by simp)
    have instantiateArgs (box test : Value) :
        continuationBody name params cont loop #v[box, test] =
          .case test.toExpr [.letIn .anon (deleteExpr 1 box.toExpr) (.app k.toExpr []),
            .app loop.toExpr [box.toExpr, .lit (.int 0)]] := by
      simp [continuationBody, name, params, cont, deleteContinuationBody, deleteExpr, Expr.letIn,
        Expr.substValues, Expr.substList, Expr.substBinder, Expr.subst, Expr.substEach,
        Binder.names, Binder.name?, fixed]
    have instantiate := instantiateArgs args[0] args[1]
    rw [← pair] at instantiate
    have inputShape := congrArg (deleteInputs frame) pair
    isimp only [instantiate, inputShape]
    exact recursive_delete_branches L loop k args[0] args[1] frame

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
