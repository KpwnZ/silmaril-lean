module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.CallOnce.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Thms

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.Std Iris.ProgramLogic Lifetime
open Packed (boolPacked)
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private def identityParams : Vector Binder 1 := Vector.singleton (.named "env")
private def identityBody : Expr := .app (.var "return") [.var "env"]
private theorem identityClosed : identityBody.Closed
    (Binder.names (.anon :: .named "return" :: identityParams.toList)) := rfl

/-- A CPS `call_once` witness that returns its boxed environment. -/
def boolCallOnce : Value :=
  .recursive .anon (.named "return" :: identityParams.toList) identityBody identityClosed

@[expose] noncomputable def boolCallSignature : FunctionParams GF 1 :=
  ⟨fun _ => [], Vector.singleton boolPacked, boolPacked⟩

theorem bool_call_once_own (tid : NaInvPoolName) :
    ⊢ functionOwnership (fun _ : Unit => boolCallSignature (GF := GF)) tid [boolCallOnce] := by
  apply function_value_own (fun _ : Unit => boolCallSignature)
    .anon (.named "return") identityParams identityBody identityClosed
  intro _ κ k args
  have single : args = Vector.singleton args[0] := by
    apply Vector.ext
    intro i hi
    obtain rfl : i = 0 := by omega
    exact (Vector.getElem_singleton _).symm
  let box := packedBox (boolPacked (GF := GF))
  have code : functionBody .anon (.named "return") identityParams identityBody identityClosed k args =
      .app k.toExpr [args[0].toExpr] := by
    unfold functionBody
    rw [show args.toList = [args[0]] from congrArg Vector.toList single]
    have fixed := subst_eq_self_of_closed _ "return" k.toExpr (args[0]).closed (by simp)
    simp [identityParams, identityBody, Expr.substValues, Expr.substList, Expr.substBinder,
      Expr.subst, Expr.substEach, fixed]
  have inputs : functionInputs (boolCallSignature (GF := GF)) args =
      [.hasty args[0].toExpr box] := by
    unfold functionInputs
    rw [show args.toList = [args[0]] from congrArg Vector.toList single]
    rfl
  let ret := returnCont κ k box
  have checked := typed_body_jump [] [ret] ret args List.mem_cons_self
  have argsList : args.toList = [args[0]] := congrArg Vector.toList single
  rw [code, inputs]
  simpa only [ret, returnCont, boolCallSignature, argsList, List.map_cons, List.map_nil] using checked

/-- Use the actual identity closure and outgoing box. The only finish-side
premise is the specification at the two-argument `finish` call. -/
theorem fork_bool_call_once (E : ExternalCtx) (parent : NaInvPoolName) (l : Location)
    (finish handle : Value) (frame : IProp GF) :
    let arg : Value := .lit (.loc l)
    (⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own parent ⊤ -∗
      packedBox (boolPacked (GF := GF)) parent [arg] -∗
      spawnFinishResult boolPacked parent finish handle -∗ frame -∗
      WP (Expr.fork (callValues boolCallOnce (Vector.singleton arg) (spawnFinishCont finish handle)))
        {{ w, ⌜w = .lit .poison⌝ ∗ NonAtomicInvariant.own parent ⊤ ∗ frame }}) := by
  dsimp only
  have env (κ : Lft) : Packed.ExternalCtxSat (GF := GF) E []
      ((boolCallSignature (GF := GF)).external κ) := by
    intro q
    iintro _ !> _
    isimp only [boolCallSignature]
    iunfold externalCtx
    itrivial
  have send : Packed.Send (boolPacked (GF := GF)) := fun _ _ _ => .rfl
  have input : (boolCallSignature (GF := GF)).args[0] = boolPacked := rfl
  have output : (boolCallSignature (GF := GF)).result = boolPacked := rfl
  have run := wp_fork_call_once E (boolCallSignature (GF := GF)) parent boolCallOnce
    (.lit (.loc l)) finish handle frame env send send
  rw [input, output] at run
  iintro #HLft #HE Hpool Harg Hfinish Hframe
  iapply run $$ HLft HE Hpool [] Harg Hfinish Hframe
  iapply bool_call_once_own

/-- Exercise the full child call with a checked result sink that frees
the returned box. The first sink operand is the box size. -/
theorem fork_bool_call_once_then_delete (E : ExternalCtx) (parent : NaInvPoolName)
    (l : Location) (frame : IProp GF) :
    let arg : Value := .lit (.loc l)
    (⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own parent ⊤ -∗
      packedBox (boolPacked (GF := GF)) parent [arg] -∗ frame -∗
      WP (Expr.fork (callValues boolCallOnce (Vector.singleton arg)
        (spawnFinishCont deleteFn (.lit (.int 1)))))
        {{ w, ⌜w = .lit .poison⌝ ∗ NonAtomicInvariant.own parent ⊤ ∗ frame }}) := by
  dsimp only
  iintro #HLft HE Hpool Harg Hframe
  iapply fork_bool_call_once E parent l deleteFn (.lit (.int 1)) frame $$
    HLft HE Hpool Harg [] Hframe
  iunfold spawnFinishResult
  iintro %child %r Hchild Hresult
  have sized : OwnershipHasSize (boolPacked (GF := GF)).own 1 := Packed.owned_size boolPacked
  have send : Packed.Send (boolPacked (GF := GF)) := fun _ _ _ => .rfl
  have code : deleteExpr (↑(1 : Nat)) r.toExpr =
      Expr.app deleteFn.toExpr [(Value.lit (.int 1)).toExpr, r.toExpr] := rfl
  have delete := type_delete_instr [] [] 1 boolPacked.own sized r.toExpr
  rw [code] at delete
  ihave Hdelete := delete
  iunfold typedInstruction at Hdelete
  -- The deletion rule needs the lifetime context, which is shared with the child.
  iapply wp_wand $$ (Hdelete $$ %child HLft [] Hchild [] [Hresult])
  · iunfold externalCtx
    itrivial
  · iunfold localCtx
    itrivial
  · iapply (type_ctx_value child r (boxOwnership 1 boolPacked.own)).mpr
    iunfold packedBox at Hresult
    isimp only [show (boolPacked (GF := GF)).size = 1 from rfl] at Hresult
    iapply box_ownership_send 1 boolPacked.own send parent child [r] $$ Hresult
  · iintro %_ _
    itrivial

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
