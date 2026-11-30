module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.TypedSpawn.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.TypedJoin.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.ProgramLogic Iris.Std Lifetime Packed Shared

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private def spawnIntLayout : FracturedCopyLayout GF :=
  ⟨1, integerOwnership, integer_ownership_has_size, integerOwnership_persistent⟩

noncomputable def spawnInteger : PackedType GF :=
  packPointee (copyLayoutSharing spawnIntLayout) 1 spawnIntLayout.own_size

private def intWf : TyWf (spawnInteger (GF := GF)) := ⟨[], []⟩
private theorem intSend : Send (spawnInteger (GF := GF)) := fun _ _ _ => .rfl
private def intOnceBody : Expr := .app (.var "return") [.var "env"]

def intCallOnce : Value := .recursive .anon [.named "return", .named "env"] intOnceBody rfl

private theorem int_call_once_typed :
    TypedVal intCallOnce (packedUnaryFunction
      (spawnCallOnceParams (spawnInteger (GF := GF)) spawnInteger intWf intWf)).own := by
  let ty := spawnInteger (GF := GF)
  let sig := spawnCallOnceParams ty ty intWf intWf
  let fp := fun _ : Unit => sig
  let params := Vector.singleton (.named "env" : Binder)
  have body (x : Unit) (κ : Lft) (k : Value) (args : Vector Value 1) :
      ⊢ typedBody ((fp x).external κ) [(κ, [])] [returnCont κ k (packedBox (fp x).result)]
        (functionInputs (fp x) args)
        (functionBody .anon (.named "return") params intOnceBody rfl k args) := by
    have single : args = Vector.singleton args[0] := by
      apply Vector.ext
      intro i hi
      obtain rfl : i = 0 := by omega
      exact (Vector.getElem_singleton _).symm
    let ret := returnCont κ k (packedBox ty)
    have list : args.toList = [args[0]] := congrArg Vector.toList single
    have reduced : functionBody .anon (.named "return") params intOnceBody rfl k args =
        .app k.toExpr [args[0].toExpr] := by
      unfold functionBody
      rw [list]
      have fixed := subst_eq_self_of_closed _ "return" k.toExpr (args[0]).closed (by simp)
      simp [intOnceBody, params, Expr.substValues, Expr.substList, Expr.substBinder,
        Expr.subst, Expr.substEach, fixed]
    have inputs : functionInputs (fp x) args = [.hasty args[0].toExpr (packedBox ty)] := by
      unfold functionInputs
      rw [list]
      rfl
    rw [reduced, inputs]
    change ⊢ typedBody [] [(κ, [])] [ret] [.hasty args[0].toExpr (packedBox ty)]
      (.app k.toExpr [args[0].toExpr])
    exact typed_body_jump [] [ret] ret (Vector.singleton args[0]) List.mem_cons_self
  intro E L
  iunfold typedInstruction
  iintro %tid _ _ Hpool Hlocal _
  iapply wp_value (show Language.IntoVal intCallOnce.toExpr intCallOnce from ⟨rfl⟩)
  iframe Hpool Hlocal
  iapply (type_ctx_value tid intCallOnce (packedUnaryFunction sig).own).mpr
  have own : (packedUnaryFunction sig).own = functionOwnership fp := rfl
  isimp only [own]
  have value := function_value_own fp .anon (.named "return") params intOnceBody rfl body tid
  change ⊢ functionOwnership fp tid [intCallOnce] at value
  iapply value

private theorem wp_typed_unary_call (sig : FunctionParams GF 1) (f arg k : Value)
    (typed : TypedVal f (packedUnaryFunction sig).own)
    (empty : ∀ κ, sig.external κ = []) (L : LocalCtx) (q : Qp) (tid : NaInvPoolName) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ lft_tok G.atomicName q static -∗
      packedBox sig.args[0] tid [arg] -∗
      (localCtx L -∗ callResult sig.result q k) -∗
      WP (callValues f (Vector.singleton arg) k) {{ _v, True }} := by
  let fp := fun _ : Unit => sig
  have env (κ : Lft) : ExternalCtxSat (GF := GF) [] [] ((fp ()).external κ) := by
    change ExternalCtxSat (GF := GF) [] [] (sig.external κ)
    rw [empty κ]
    intro fraction
    iintro _ !> HE
    iexact HE
  iintro #HLft Hpool Hlocal Hstatic Harg Hret
  iapply fupd_wp
  ihave #HE : externalCtx ([] : ExternalCtx) $$ []
  · iunfold externalCtx
    itrivial
  ihave Htyped := typed [] L
  iunfold typedInstruction at Htyped
  imod (wp_value_fupd (show Language.IntoVal f.toExpr f from ⟨rfl⟩)).mp $$
    (Htyped $$ %tid HLft HE Hpool Hlocal []) with ⟨Hpool, Hlocal, Hfn⟩
  · iunfold typeCtx
    itrivial
  icases (type_ctx_value tid f (packedUnaryFunction sig).own).mp $$ Hfn with Hfn
  have own : (packedUnaryFunction sig).own = functionOwnership fp := rfl
  isimp only [own] at Hfn
  have single : sig.args = Vector.singleton sig.args[0] := by
    apply Vector.ext
    intro i hi
    obtain rfl : i = 0 := by omega
    exact (Vector.getElem_singleton _).symm
  have inputs : functionInputs (fp ()) (Vector.singleton arg) =
      [.hasty arg.toExpr (packedBox sig.args[0])] := by
    unfold functionInputs
    rw [show (fp ()).args.toList = [sig.args[0]] from congrArg Vector.toList single]
    rfl
  have run := type_call_iris_values [] () fp (Vector.singleton arg) q tid f k env
  rw [inputs] at run
  imodintro
  iapply run $$ HLft HE Hpool Hstatic Hfn [Harg] [Hlocal Hret]
  · iapply (type_ctx_value tid arg (packedBox sig.args[0])).mpr $$ Harg
  · iapply Hret $$ Hlocal

variable [TokenG GF]

def spawnJoinCont (k : Value) : Value :=
  .recursive .anon [.named "handle"] (spawnWorkerCall joinBoxFn.toExpr (.var "handle") k.toExpr) (by
    have h := closed_weaken _ k.closed (larger := ["_r", "handle"]) (by simp)
    simpa [spawnWorkerCall, endLifetimeExpr, joinBoxFn, joinBoxBody, joinBoxAfterLoad, joinFn,
      joinBody, joinSuccess, deleteExpr, deleteFn, Expr.letIn, Expr.Closed, Expr.isClosed,
      Expr.areClosed, Binder.names, Binder.name?, List.filterMap, Value.toExpr] using h)

/-- One real CPS call to the typed spawn, followed by a typed join on
the returned handle. The initial resource is a boxed integer environment. -/
theorem spawn_type_integer_join (L : LocalCtx) (q : Qp) (tid : NaInvPoolName) (arg k : Value) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      lft_tok G.atomicName q static -∗ packedBox spawnInteger tid [arg] -∗
      (∀ (receiver : NaInvPoolName) (r : Value), NonAtomicInvariant.own receiver ⊤ -∗ localCtx L -∗
        lft_tok G.atomicName q static -∗ packedBox spawnInteger receiver [r] -∗
        WP (Expr.app k.toExpr [r.toExpr]) {{ _v, True }}) -∗
      WP (callValues (spawnLibraryFn intCallOnce) (Vector.singleton arg) (spawnJoinCont k)) {{ _v, True }} := by
  let ty := spawnInteger (GF := GF)
  let spawnSig := spawnFunctionParams ty ty intWf intWf
  let joinSig := joinFunctionParams ty intWf
  let ret := spawnJoinCont k
  have spawn := spawn_type ty ty intWf intWf intSend intSend intCallOnce int_call_once_typed
  have runSpawn := wp_typed_unary_call spawnSig (spawnLibraryFn intCallOnce) arg ret spawn
    (fun _ => rfl) L q tid
  have spawnArg : spawnSig.args[0] = ty := rfl
  have spawnResult : spawnSig.result = joinHandleType ty := rfl
  rw [spawnArg, spawnResult] at runSpawn
  iintro #HLft Hpool Hlocal Hstatic Harg Hk
  iapply runSpawn $$ HLft Hpool Hlocal Hstatic Harg [Hk]
  iintro Hlocal
  iunfold callResult
  iintro %receiver %handle Hpool Hstatic Hbox
  iunfold ret, spawnJoinCont
  iapply wp_rec_one .anon (.named "handle") (spawnWorkerCall joinBoxFn.toExpr (.var "handle") k.toExpr) _ handle
  inext
  have code : unaryBody .anon (.named "handle")
      (spawnWorkerCall joinBoxFn.toExpr (.var "handle") k.toExpr) handle =
      callValues joinBoxFn (Vector.singleton handle) k := by
    have join := subst_eq_self_of_closed _ "handle" handle.toExpr joinBoxFn.closed (by simp)
    have fixed := subst_eq_self_of_closed _ "handle" handle.toExpr k.closed (by simp)
    simp [spawnWorkerCall, endLifetimeExpr, callValues, endCallCont, endCallBody, Expr.letIn,
      unaryBody, Expr.substBinder, Expr.subst, Expr.substEach, Binder.names, Binder.name?,
      List.filterMap, join, fixed]
    rfl
  isimp only [code]
  have runJoin := wp_typed_unary_call joinSig joinBoxFn handle k (join_type ty intWf)
    (fun _ => rfl) L q receiver
  have joinArg : joinSig.args[0] = joinHandleType ty := rfl
  have joinResult : joinSig.result = ty := rfl
  rw [joinArg, joinResult] at runJoin
  iapply runJoin $$ HLft Hpool Hlocal Hstatic Hbox [Hk]
  iintro Hlocal
  iunfold callResult
  iintro %resultTid %r Hpool Hstatic Hresult
  iapply Hk $$ %resultTid %r Hpool Hlocal Hstatic Hresult

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
