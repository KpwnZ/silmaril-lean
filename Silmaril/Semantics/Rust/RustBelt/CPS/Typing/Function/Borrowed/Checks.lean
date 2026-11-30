module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Borrowed.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.Std Lifetime Packed
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private def idBody : Expr := .app (.var "return") [.var "arg"]

def borrowedCallId : Value := .recursive .anon [.named "return", .named "arg"] idBody rfl

@[expose] noncomputable def twoLifetimeParams (left right : Lft) : FunctionParams GF 1 :=
  ⟨callExternal [] [left, right], Vector.singleton boolPacked, boolPacked⟩

theorem two_lifetime_params_alive (left right : Lft) :
    ∀ κ ∈ ([(left, []), (right, [])] : LocalCtx).map Prod.fst,
      LocalLifetimeAlive (GF := GF) [] [(left, []), (right, [])] κ := by
  intro κ mem
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with eq | eq
  · subst κ
    exact lctx_lft_alive_local [] _ left [] (by simp) (by simp)
  · subst κ
    exact lctx_lft_alive_local [] _ right [] (by simp) (by simp)

theorem two_lifetime_params_external_sat (left right κ : Lft) :
    ExternalCtxSat (GF := GF) (callExternal [] [left, right] κ) [(left, []), (right, [])]
      ((twoLifetimeParams (GF := GF) left right).external κ) := by
  have entries : (twoLifetimeParams (GF := GF) left right).external κ =
      callExternal [] [left, right] κ := rfl
  rw [entries]
  intro q
  iintro _ !> HE
  iexact HE

theorem borrowed_call_id_own (left right : Lft) (tid : NaInvPoolName) :
    ⊢ functionOwnership (fun _ : Unit => twoLifetimeParams left right) tid [borrowedCallId] := by
  let fp := fun _ : Unit => twoLifetimeParams (GF := GF) left right
  let params := Vector.singleton (.named "arg" : Binder)
  have proof (x : Unit) (κ : Lft) (k : Value) (args : Vector Value 1) :
      ⊢ typedBody ((fp x).external κ) [(κ, [])] [returnCont κ k (packedBox (fp x).result)]
        (functionInputs (fp x) args) (functionBody .anon (.named "return") params idBody rfl k args) := by
    let arg := args[0]
    have single : args = Vector.singleton arg := by
      apply Vector.ext
      intro i hi
      obtain rfl : i = 0 := by omega
      exact (Vector.getElem_singleton _).symm
    have vals : args.toList = [arg] := congrArg Vector.toList single
    have reduce : functionBody .anon (.named "return") params idBody rfl k args =
        .app k.toExpr [arg.toExpr] := by
      unfold functionBody
      rw [vals]
      have fixed := subst_eq_self_of_closed _ "return" k.toExpr arg.closed (by simp)
      simp [idBody, params, Expr.substValues, Expr.substList, Expr.substBinder, Expr.subst,
        Expr.substEach, fixed]
    have inputs : functionInputs (fp x) args = [.hasty arg.toExpr (packedBox boolPacked)] := by
      unfold functionInputs
      rw [vals]
      rfl
    rw [reduce, inputs]
    let ret := returnCont κ k (packedBox (boolPacked (GF := GF)))
    exact typed_body_jump ((fp x).external κ) [ret] ret (Vector.singleton arg) List.mem_cons_self
  exact function_value_own fp .anon (.named "return") params idBody rfl proof tid

def afterBorrowedCall (k : Value) : Expr :=
  .letIn .anon endLifetimeExpr (.letIn .anon endLifetimeExpr (.app k.toExpr [.var "result"]))

def endCallerLifetimes (k : Value) : Value :=
  .recursive .anon [.named "result"] (afterBorrowedCall k) (by
    have closed := closed_weaken _ k.closed (larger := ["result"]) (by simp)
    simpa [afterBorrowedCall, endLifetimeExpr, Expr.letIn, Expr.Closed, Expr.isClosed,
      Expr.areClosed, Binder.names, Binder.name?, List.filterMap] using closed)

private theorem finish_caller_lifetimes (left right : Lft) (tid : NaInvPoolName) (k r : Value) :
    ⊢ lftCtx -∗ localCtx [(left, []), (right, [])] -∗ NonAtomicInvariant.own tid ⊤ -∗
      packedBox (boolPacked (GF := GF)) tid [r] -∗
      (∀ (receiver : NaInvPoolName) (result : Value), NonAtomicInvariant.own receiver ⊤ -∗
        packedBox boolPacked receiver [result] -∗ WP (Expr.app k.toExpr [result.toExpr]) {{ _v, True }}) -∗
      WP (Expr.app (endCallerLifetimes k).toExpr [r.toExpr]) {{ _v, True }} := by
  iintro #HLft HL Hpool Hr Hk
  iunfold endCallerLifetimes
  iapply wp_rec_one .anon (.named "result") (afterBorrowedCall k) _ r
  inext
  let tail := Expr.app k.toExpr [r.toExpr]
  let ending := Expr.letIn .anon endLifetimeExpr tail
  have code : unaryBody .anon (.named "result") (afterBorrowedCall k) r =
      Expr.letIn .anon endLifetimeExpr ending := by
    have fixed := subst_eq_self_of_closed _ "result" r.toExpr k.closed (by simp)
    simp [afterBorrowedCall, tail, ending, endLifetimeExpr, unaryBody, Expr.letIn, Expr.substBinder,
      Expr.subst, Expr.substEach, Binder.names, Binder.name?, fixed]
  isimp only [code]
  have closed : tail.Closed [] := by
    simp [tail, Expr.Closed, Expr.isClosed, Expr.areClosed, k.closed, r.closed]
  have endingClosed : ending.Closed [] := by
    simpa [ending, endLifetimeExpr, Expr.letIn, Expr.Closed, Expr.isClosed, Expr.areClosed,
      Binder.names, Binder.name?, List.filterMap] using closed
  let T : TypeCtx GF := [.hasty r.toExpr (packedBox boolPacked)]
  ihave Htail : typedBody [] [] [] T tail $$ [Hk]
  · iunfold typedBody
    iintro %receiver _ _ Hpool _ _ Hret
    iapply Hk $$ %receiver %r Hpool
    iapply (type_ctx_value receiver r (packedBox boolPacked)).mp $$ Hret
  have rightEnd : typedBody [] [] [] T tail ⊢ typedBody [] [(right, [])] [] T ending :=
    type_endlft_unblock_entries [] [] [] T right [] tail closed
  have leftEnd : typedBody [] [(right, [])] [] T ending ⊢
      typedBody [] [(left, []), (right, [])] [] T (.letIn .anon endLifetimeExpr ending) :=
    type_endlft_unblock_entries [] [(right, [])] [] T left [] ending endingClosed
  ihave Hright := rightEnd $$ Htail
  ihave Hbody := leftEnd $$ Hright
  iunfold typedBody at Hbody
  iapply Hbody $$ %tid HLft [] Hpool HL [] [Hr]
  · iunfold externalCtx
    itrivial
  · iunfold contCtx
    iintro %entry %mem
    exact (List.not_mem_nil mem).elim
  · iapply (type_ctx_value tid r (packedBox boolPacked)).mpr $$ Hr

/-- The actual CPS call borrows two local lifetimes while evaluating an
offset argument path. After return, the caller ends both originals using
their restored full context before jumping with the boxed result. -/
theorem type_call_two_lifetimes_then_end (left right : Lft) (tid : NaInvPoolName)
    (base : Location) (offset : Int) (k : Value) :
    ⊢ lftCtx -∗ localCtx [(left, []), (right, [])] -∗ NonAtomicInvariant.own tid ⊤ -∗
      packedBox (boolPacked (GF := GF)) tid [.lit (.loc (base.shift offset))] -∗
      (∀ (receiver : NaInvPoolName) (result : Value), NonAtomicInvariant.own receiver ⊤ -∗
        packedBox boolPacked receiver [result] -∗ WP (Expr.app k.toExpr [result.toExpr]) {{ _v, True }}) -∗
      WP (callPaths borrowedCallId.toExpr
        [.binOp .offset (.lit (.loc base)) (.lit (.int offset))] (endCallerLifetimes k)) {{ _v, True }} := by
  let L : LocalCtx := [(left, []), (right, [])]
  let p := borrowedCallId.toExpr
  let arg := Expr.binOp .offset (.lit (.loc base)) (.lit (.int offset))
  let fp := fun _ : Unit => twoLifetimeParams (GF := GF) left right
  let fn : TypeCtxEntry GF := .hasty p (functionOwnership fp)
  let input : TypeCtxEntry GF := .hasty arg (packedBox boolPacked)
  let ret := endCallerLifetimes k
  let out : Vector Value 1 → TypeCtx GF := fun vs => [.hasty vs[0].toExpr (packedBox boolPacked), fn]
  let entry : ContCtxEntry GF := ⟨ret, L, 1, out⟩
  have extract : TypeCtxExtractCtx [] L (callPathInputs (fp ()) [arg]) [fn, input] [fn] :=
    tctx_extract_ctx_perm [] L (List.Perm.swap input fn [])
  have result (r : Value) : TypeCtxIncl [] L (.hasty r.toExpr (packedBox boolPacked) :: [fn])
      (out (Vector.singleton r)) :=
    tctx_incl_perm [] L (.refl _)
  have run := type_call () [] L [entry] [fn, input] [fn] p [arg] fp ret out
    List.mem_cons_self (two_lifetime_params_alive left right)
    (two_lifetime_params_external_sat left right) extract List.mem_cons_self result
  iintro #HLft HL Hpool Harg Hk
  ihave Hrun := run
  iunfold typedBody at Hrun
  iapply Hrun $$ %tid HLft [] Hpool HL [Hk] [Harg]
  · iunfold externalCtx
    itrivial
  · iunfold contCtx
    iintro %candidate %mem
    have eq := List.mem_singleton.mp mem
    subst candidate
    iunfold contCtxEntry
    isimp only [entry, out]
    iintro %args Hpool HL Hresult
    let r := args[0]
    have single : args = Vector.singleton r := by
      apply Vector.ext
      intro i hi
      obtain rfl : i = 0 := by omega
      exact (Vector.getElem_singleton _).symm
    have vals : args.toList.map Value.toExpr = [r.toExpr] := by rw [single]; rfl
    isimp only [vals, ret]
    iapply finish_caller_lifetimes left right tid k r $$ HLft HL Hpool [Hresult] Hk
    have eval : evalPath r.toExpr = some r := by cases r <;> exact toValue_toExpr _
    have split : typeCtx tid [.hasty args[0].toExpr (packedBox boolPacked), fn] =
        iprop(typeCtxEntry tid (.hasty r.toExpr (packedBox boolPacked)) ∗ typeCtx tid [fn]) := rfl
    isimp only [split] at Hresult
    icases Hresult with ⟨Hresult, _⟩
    iapply (tctx_hasty_val' tid r.toExpr r (packedBox boolPacked) eval).mp $$ Hresult
  · have shape : typeCtx tid [fn, input] =
        iprop(typeCtxEntry tid fn ∗ typeCtxEntry tid input ∗ typeCtx tid []) := rfl
    isimp only [shape]
    isplitl []
    · have eval : evalPath p = some borrowedCallId := rfl
      iapply (tctx_hasty_val' tid p borrowedCallId (functionOwnership fp) eval).mpr
      iapply borrowed_call_id_own
    isplitl [Harg]
    · have eval : evalPath arg = some (.lit (.loc (base.shift offset))) := rfl
      iapply (tctx_hasty_val' tid arg (.lit (.loc (base.shift offset))) (packedBox boolPacked) eval).mpr $$ Harg
    · iunfold typeCtx
      itrivial

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
