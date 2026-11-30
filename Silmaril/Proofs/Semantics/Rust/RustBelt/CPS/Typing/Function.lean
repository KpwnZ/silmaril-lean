module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Thms
import Iris.ProgramLogic.Lifting

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing
open Iris Iris.BI Iris.Std Iris.ProgramLogic Lifetime

variable {GF : BundledGFunctors}
local bi (IProp GF)

theorem wp_rec_values [LRustG GF] (self : Binder) (params : List Binder) (body : Expr)
    (closed : body.Closed (Binder.names (self :: params))) (args : List Value) {result : Expr}
    (subst : body.substValues (self :: params) (.recursive self params body closed :: args) = some result)
    (post : Value → IProp GF) :
    (▷ WP result {{ post }}) ⊢
      WP (Expr.app (Value.recursive self params body closed).toExpr (args.map Value.toExpr)) {{ post }} := by
  letI : Inhabited Heap := ⟨Heap.empty⟩
  let e := Expr.app (Value.recursive self params body closed).toExpr (args.map Value.toExpr)
  have base (heap : Heap) : BaseStep.Reducible (e, heap) :=
    ⟨[], result, heap, [], rfl, .control (.beta (by simp [toValue_toExpr]) closed subst)⟩
  refine .trans ?_ (wp_lift_pure_det_step_no_fork (E := ⊤) (s := .NotStuck) ⊤
    (e₁ := e) (e₂ := result)
    (fun heap => EctxLanguage.primStep_reducible_of_baseStep_reducible (base heap)) ?_)
  · iintro H
    iapply step_fupd_intro LawfulSet.subset_refl
    inext
    iintro _
    iexact H
  · intro heap obs result' next children prim
    obtain ⟨hobs, head⟩ := EctxLanguage.baseStep_of_primStep_of_baseStep_reducible (base heap) prim
    dsimp [e, Value.toExpr] at head
    cases head with
    | control step =>
      cases step with
      | beta _ _ changed =>
        exact ⟨hobs, rfl, Option.some.inj (changed.symm.trans subst), rfl⟩

theorem functionBody_substitution {n : Nat} (self ret : Binder) (params : Vector Binder n)
    (body : Expr) (closed : body.Closed (Binder.names (self :: ret :: params.toList)))
    (k : Value) (args : Vector Value n) :
    body.substValues (self :: ret :: params.toList)
      (.recursive self (ret :: params.toList) body closed :: k :: args.toList) =
        some (functionBody self ret params body closed k args) := by
  unfold functionBody
  dsimp only
  have present : (body.substValues (self :: ret :: params.toList)
      (.recursive self (ret :: params.toList) body closed :: k :: args.toList)).isSome = true := by
    unfold Expr.substValues
    apply (substList_isSome ..).2
    simp
  generalize h : body.substValues (self :: ret :: params.toList)
    (.recursive self (ret :: params.toList) body closed :: k :: args.toList) = result at *
  cases result <;> simp_all

variable [G : TypeG GF]

theorem function_value_own {A : Type} {n : Nat} (fp : A → FunctionParams GF n)
    (self ret : Binder) (params : Vector Binder n) (body : Expr)
    (closed : body.Closed (Binder.names (self :: ret :: params.toList)))
    (typed : ∀ (x : A) (κ : Lft) (k : Value) (args : Vector Value n),
      ⊢ typedBody ((fp x).external κ) [(κ, [])] [returnCont κ k (packedBox (fp x).result)]
        (functionInputs (fp x) args) (functionBody self ret params body closed k args))
    (tid : NaInvPoolName) :
    ⊢ functionOwnership fp tid [.recursive self (ret :: params.toList) body closed] := by
  iunfold functionOwnership
  iexists self, ret, params, body, closed
  isplit
  · ipureintro
    rfl
  · inext
    iintro %x %κ %k %args !>
    iapply typed x κ k args

private theorem endCallCont_spec (κ : Lft) (tid : NaInvPoolName) (ty : Packed.PackedType GF)
    (q : Qp) (k : Value) :
    ⊢ lftCtx -∗ lft_tok G.atomicName q static -∗ callResult ty q k -∗
      contCtx tid [returnCont κ (endCallCont k) (packedBox ty)] := by
  iunfold contCtx
  iintro #HLft Hstatic Hk %entry %mem
  have eq := List.mem_singleton.mp mem
  subst entry
  iunfold contCtxEntry
  isimp only [returnCont]
  iintro %args Hpool Hlocal Hresult
  change Vector Value 1 at args
  let r := args[0]
  have singleton : args = Vector.singleton r := by
    apply Vector.ext
    intro i hi
    obtain rfl : i = 0 := by omega
    exact (Vector.getElem_singleton _).symm
  have vals : args.toList = [r] := congrArg Vector.toList singleton
  isimp only [vals, List.map_cons, List.map_nil]
  let tail := Expr.app k.toExpr [r.toExpr]
  have closed : tail.Closed [] := by
    simp [tail, Expr.Closed, Expr.isClosed, Expr.areClosed, k.closed, r.closed]
  have wrapper : unaryBody .anon (.named "_r") (endCallBody k) r =
      .letIn .anon endLifetimeExpr tail := by
    have fixed := subst_eq_self_of_closed _ "_r" r.toExpr k.closed (by simp)
    simp [tail, unaryBody, endCallBody, endLifetimeExpr, Expr.letIn, Expr.substBinder, Expr.subst,
      Expr.substEach, Binder.names, Binder.name?, fixed]
  iunfold endCallCont
  iapply wp_rec_one .anon (.named "_r") (endCallBody k) _ r
  inext
  isimp only [wrapper]
  let input : TypeCtx GF := [.hasty r.toExpr (packedBox ty)]
  ihave Htail : typedBody [] [] [] input tail $$ [Hstatic Hk]
  · iunfold typedBody
    iintro %receiver _ _ Hreceiver _ _ Hret
    iunfold callResult at Hk
    iapply Hk $$ %receiver %r Hreceiver Hstatic
    iapply (type_ctx_value receiver r (packedBox ty)).mp $$ Hret
  have endlft := type_endlft_unblock_entries [] [] [] input κ [] tail closed
  have unchanged : unblockEntries κ input = input := rfl
  rw [unchanged] at endlft
  ihave Hend := endlft $$ Htail
  iunfold typedBody at Hend
  iapply Hend $$ %tid HLft [] Hpool Hlocal [] Hresult
  · iunfold externalCtx
    itrivial
  · iunfold contCtx
    iintro %_ %empty
    exact (List.not_mem_nil empty).elim

theorem type_call_iris_values {A : Type} {n : Nat} (E : ExternalCtx) (x : A)
    (fp : A → FunctionParams GF n) (args : Vector Value n) (q : Qp)
    (tid : NaInvPoolName) (f k : Value)
    (env : ∀ κ, Packed.ExternalCtxSat (GF := GF) E [] ((fp x).external κ)) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗
      lft_tok G.atomicName q static -∗ functionOwnership fp tid [f] -∗
      typeCtx tid (functionInputs (fp x) args) -∗ callResult (fp x).result q k -∗
      WP (callValues f args k) {{ _v, True }} := by
  iintro #HLft #HE Hpool Hstatic Hfn Hargs Hk
  iunfold functionOwnership at Hfn
  icases Hfn with ⟨%self, %ret, %params, %body, %closed, %eq, Hbody⟩
  have eqFn := (List.cons.inj eq).1
  subst f
  iunfold callValues
  iapply wp_rec_values self (ret :: params.toList) body closed (endCallCont k :: args.toList)
    (functionBody_substitution self ret params body closed (endCallCont k) args)
  inext
  iapply fupd_wp
  ihave #Hctx := HLft
  iunfold lftCtx at Hctx
  imod recursive_lifetime_create G.atomicName G.intersectionName ⊤ CoPset.subseteq_top $$
    Hctx with ⟨%a, Htok, #Hend⟩
  let κ : Lft := {a}
  ihave #Henv := env κ 1 $$ []
  · iunfold localCtxAt
    itrivial
  imodintro
  ihave #Htyped := Hbody $$ %x %κ %(endCallCont k) %args
  iunfold typedBody at Htyped
  iapply Htyped $$ %tid HLft (Henv $$ HE) Hpool [Htok] [Hstatic Hk] Hargs
  · iunfold localCtx, localLifetime
    isplitl [Htok]
    · iexists κ
      iframe Htok Hend
      ipureintro
      simp only [List.foldr_nil, lft_intersect, static, disjUnion_empty_left]
    · iunfold localCtx
      itrivial
  · iapply endCallCont_spec κ tid (fp x).result q k $$ HLft Hstatic Hk

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
