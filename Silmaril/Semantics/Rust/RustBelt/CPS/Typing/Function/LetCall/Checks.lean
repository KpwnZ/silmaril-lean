module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.LetCall.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Borrowed.Checks
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Thms

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.Std Lifetime Packed
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private def deleteResultTail (done : Value) : Expr :=
  .letIn .anon endLifetimeExpr (.letIn .anon endLifetimeExpr (.app done.toExpr []))

private def deleteResultBody (done : Value) : Expr :=
  .letIn .anon (deleteExpr 1 (.var "result")) (deleteResultTail done)

/-- Call with an offset path, consume the returned box, end the two caller
lifetimes, and jump to the original continuation. -/
def letCallDeleteExpr (base : Location) (offset : Int) (done : Value) : Expr :=
  letCall borrowedCallId.toExpr [.binOp .offset (.lit (.loc base)) (.lit (.int offset))]
    (.named "result") (deleteResultBody done)

private theorem delete_result_typed (left right : Lft) (done r : Value)
    (frame : TypeCtxEntry GF) (fn : TypeCtxEntry GF) :
    let L : LocalCtx := [(left, []), (right, [])]
    let rest : TypeCtx GF := [fn, frame]
    let C : ContCtx GF := [⟨done, [], 0, fun _ => rest⟩]
    (⊢ typedBody [] L C (.hasty r.toExpr (packedBox boolPacked) :: rest)
      (Expr.substBinder (.named "result") r.toExpr (deleteResultBody done))) := by
  dsimp only
  let jump := Expr.app done.toExpr []
  let second := Expr.letIn .anon endLifetimeExpr jump
  let rest : TypeCtx GF := [fn, frame]
  let entry : ContCtxEntry GF := ⟨done, [], 0, fun _ => rest⟩
  have jumpClosed : jump.Closed [] := by
    simpa [jump, Expr.Closed, Expr.isClosed, Expr.areClosed] using done.closed
  have secondClosed : second.Closed [] := by
    simpa [second, endLifetimeExpr, Expr.letIn, Expr.Closed, Expr.isClosed, Expr.areClosed,
      Binder.names, Binder.name?, List.filterMap] using jumpClosed
  have tailClosed : (deleteResultTail done).Closed [] := by
    simpa [deleteResultTail, endLifetimeExpr, Expr.letIn, Expr.Closed, Expr.isClosed, Expr.areClosed,
      Binder.names, Binder.name?, List.filterMap] using done.closed
  have fixed := subst_eq_self_of_closed _ "result" r.toExpr tailClosed (by simp)
  have d := subst_eq_self_of_closed _ "result" r.toExpr deleteFn.closed (by simp)
  have code : Expr.substBinder (.named "result") r.toExpr (deleteResultBody done) =
      .letIn .anon (deleteExpr 1 r.toExpr) (deleteResultTail done) := by
    simp [deleteResultBody, deleteExpr, Expr.letIn, Expr.substBinder, Expr.subst, Expr.substEach,
      Binder.names, Binder.name?, fixed, d]
  rw [code]
  have deleteRule := type_delete [] [(left, []), (right, [])] [entry]
    (.hasty r.toExpr (packedBox boolPacked) :: rest) rest 1 (boolPacked (GF := GF)).own
    (owned_size boolPacked) r.toExpr (deleteResultTail done) tailClosed (.refl _)
  have same (κ : Lft) : UnblockTctx κ rest rest := unblock_tctx_cons κ fn
  have endLeft := type_endlft [] [(right, [])] [entry] rest rest left [] second secondClosed (same left)
  have endRight := type_endlft [] [] [entry] rest rest right [] jump jumpClosed (same right)
  have run : ⊢ typedBody [] [] [entry] rest jump :=
    typed_body_jump [] [entry] entry #v[] List.mem_cons_self
  exact run.trans (endRight.trans (endLeft.trans deleteRule))

/-- A source-shaped borrowed `letcall:` client. The function and offset
argument are drawn from the input context. The body uses the substituted
box to free its cell and uses the restored context to end both lifetimes. -/
theorem type_letcall_delete_and_end (left right : Lft) (base : Location) (offset : Int)
    (done : Value) (frame : TypeCtxEntry GF) :
    let L : LocalCtx := [(left, []), (right, [])]
    let fp := fun _ : Unit => twoLifetimeParams (GF := GF) left right
    let fn := TypeCtxEntry.hasty borrowedCallId.toExpr (functionOwnership fp)
    let arg := TypeCtxEntry.hasty (.binOp .offset (.lit (.loc base)) (.lit (.int offset)))
      (packedBox boolPacked)
    (⊢ typedBody [] L [⟨done, [], 0, fun _ => [fn, frame]⟩] [fn, arg, frame]
      (letCallDeleteExpr base offset done)) := by
  let L : LocalCtx := [(left, []), (right, [])]
  let p := borrowedCallId.toExpr
  let arg := Expr.binOp .offset (.lit (.loc base)) (.lit (.int offset))
  let fp := fun _ : Unit => twoLifetimeParams (GF := GF) left right
  let fn := TypeCtxEntry.hasty p (functionOwnership fp)
  let input := TypeCtxEntry.hasty arg (packedBox (boolPacked (GF := GF)))
  let rest := [fn, frame]
  let C : ContCtx GF := [⟨done, [], 0, fun _ => rest⟩]
  have closed : (deleteResultBody done).Closed (Binder.names [.named "result"]) := by
    have h := closed_weaken _ done.closed (larger := ["result"]) (by simp)
    simpa [deleteResultBody, deleteResultTail, deleteExpr, deleteFn, Value.toExpr, endLifetimeExpr,
      Expr.letIn, Expr.Closed, Expr.isClosed, Expr.areClosed, Binder.names, Binder.name?,
      List.filterMap] using h
  have closedArgs : ∀ a ∈ [arg], a.Closed [] := by
    intro a mem
    rw [List.mem_singleton.mp mem]
    rfl
  have extract : TypeCtxExtractCtx [] L (callPathInputs (fp ()) [arg]) [fn, input, frame] rest :=
    tctx_extract_ctx_perm [] L (List.Perm.swap input fn [frame])
  have rule := type_letcall () [] L C [fn, input, frame] rest p [arg] fp (.named "result")
    (deleteResultBody done) closed borrowedCallId.closed closedArgs List.mem_cons_self
    (two_lifetime_params_alive left right) (two_lifetime_params_external_sat left right) extract
  change ⊢ typedBody [] L C [fn, input, frame] (letCall p [arg] (.named "result") (deleteResultBody done))
  iapply rule
  iintro %r
  exact delete_result_typed left right done r frame fn

/-- Run the client from an actual boxed Boolean and caller frame. The
final continuation receives the frame and the same thread pool. -/
theorem wp_letcall_delete_and_end (left right : Lft) (tid : NaInvPoolName)
    (base : Location) (offset : Int) (done : Value) (frame : TypeCtxEntry GF) :
    ⊢ lftCtx -∗ localCtx [(left, []), (right, [])] -∗ NonAtomicInvariant.own tid ⊤ -∗
      packedBox (boolPacked (GF := GF)) tid [.lit (.loc (base.shift offset))] -∗
      typeCtxEntry tid frame -∗
      (NonAtomicInvariant.own tid ⊤ -∗ typeCtxEntry tid frame -∗
        WP (Expr.app done.toExpr []) {{ _v, True }}) -∗
      WP (letCallDeleteExpr base offset done) {{ _v, True }} := by
  let fp := fun _ : Unit => twoLifetimeParams (GF := GF) left right
  let fn := TypeCtxEntry.hasty borrowedCallId.toExpr (functionOwnership fp)
  let arg := Expr.binOp .offset (.lit (.loc base)) (.lit (.int offset))
  let input := TypeCtxEntry.hasty arg (packedBox (boolPacked (GF := GF)))
  let ret : ContCtxEntry GF := ⟨done, [], 0, fun _ => [fn, frame]⟩
  iintro #HLft HL Hpool Harg Hframe Hdone
  ihave Hrun := type_letcall_delete_and_end left right base offset done frame
  iunfold typedBody at Hrun
  iapply Hrun $$ %tid HLft [] Hpool HL [Hdone] [Harg Hframe]
  · iunfold externalCtx
    itrivial
  · iunfold contCtx
    iintro %entry %mem
    have same : entry = ret := List.mem_singleton.mp mem
    subst entry
    iunfold contCtxEntry
    isimp only [ret]
    iintro %args Hpool _ HT
    have empty : args.toList.map Value.toExpr = [] := by
      have nil : args.toList = [] := List.length_eq_zero_iff.mp (by simp)
      rw [nil]
      rfl
    isimp only [empty]
    have shape : typeCtx tid [fn, frame] =
        iprop(typeCtxEntry tid fn ∗ typeCtxEntry tid frame ∗ typeCtx tid []) := rfl
    isimp only [shape] at HT
    icases HT with ⟨_, Hframe, _⟩
    iapply Hdone $$ Hpool Hframe
  · have shape : typeCtx tid [fn, input, frame] =
        iprop(typeCtxEntry tid fn ∗ typeCtxEntry tid input ∗ typeCtxEntry tid frame ∗ typeCtx tid []) := rfl
    simp only [fn, input, fp, arg] at shape
    isimp only [shape]
    isplitl []
    · have eval : evalPath borrowedCallId.toExpr = some borrowedCallId := by
        generalize borrowedCallId = v
        cases v <;> exact toValue_toExpr _
      iapply (tctx_hasty_val' tid borrowedCallId.toExpr borrowedCallId (functionOwnership fp) eval).mpr
      iapply borrowed_call_id_own
    isplitl [Harg]
    · have eval : evalPath arg = some (.lit (.loc (base.shift offset))) := rfl
      iapply (tctx_hasty_val' tid arg (.lit (.loc (base.shift offset))) (packedBox boolPacked) eval).mpr $$ Harg
    iframe Hframe
    iunfold typeCtx
    itrivial

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
