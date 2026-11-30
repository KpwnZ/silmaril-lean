module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.TypedJoin.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed
open Iris Iris.BI Iris.ProgramLogic Iris.Std Lifetime

variable {GF : BundledGFunctors} [TypeG GF] [TokenG GF]
local bi (IProp GF)

theorem join_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal joinBoxFn (joinFunctionType ty wf).own := by
  let fp := fun _ : Unit => joinFunctionParams ty wf
  let params := Vector.singleton (.named "c" : Binder)
  let body := joinBoxBody (.var "return") (.var "c")
  have closed : body.Closed (Binder.names (.anon :: .named "return" :: params.toList)) := rfl
  have typed (x : Unit) (κ : Lft) (k : Value) (args : Vector Value 1) :
      ⊢ typedBody ((fp x).external κ) [(κ, [])] [returnCont κ k (packedBox (fp x).result)]
        (functionInputs (fp x) args) (functionBody .anon (.named "return") params body closed k args) := by
    let b := args[0]
    have singleton : args = Vector.singleton b := by
      apply Vector.ext
      intro i hi
      obtain rfl : i = 0 := by omega
      exact (Vector.getElem_singleton _).symm
    have values : args.toList = [b] := congrArg Vector.toList singleton
    have inputs : functionInputs (fp x) args = [.hasty b.toExpr (packedBox (joinHandleType ty))] := by
      unfold functionInputs
      rw [values]
      rfl
    have reduce : functionBody .anon (.named "return") params body closed k args =
        joinBoxBody k.toExpr b.toExpr := by
      unfold functionBody
      rw [values]
      exact congrArg (fun e : Option Expr => e.getD body) (join_box_body_subst k b)
    let ret := returnCont κ k (packedBox ty)
    change ⊢ typedBody ((fp x).external κ) [(κ, [])] [ret] _
      (functionBody .anon (.named "return") params body closed k args)
    rw [inputs, reduce]
    iunfold typedBody
    iintro %tid #HLft #HE Hpool Hlocal Hcont Hinput
    icases (type_ctx_value tid b (packedBox (joinHandleType ty))).mp $$ Hinput with Hbox
    iapply wp_join_box_body ((fp x).external κ) [(κ, [])] tid ty k b (fun _ => iprop(True)) $$
      HLft HE Hpool Hlocal Hbox [Hcont]
    iintro %v Hpool Hlocal Hresult
    iunfold contCtx at Hcont
    have mem : ret ∈ [ret] := List.mem_cons_self
    ihave Hk := Hcont $$ %ret %mem
    iunfold contCtxEntry at Hk
    isimp only [ret, returnCont] at Hk
    let actual := Vector.singleton v
    ihave Hjump := Hk $$ %actual Hpool Hlocal
    have code : actual.toList.map Value.toExpr = [v.toExpr] := rfl
    have input : actual[0].toExpr = v.toExpr := rfl
    isimp only [code, input] at Hjump
    iapply Hjump
    iapply (type_ctx_value tid v (packedBox ty)).mpr $$ Hresult
  intro E L
  iunfold typedInstruction
  iintro %tid _ _ Hpool Hlocal _
  iapply wp_value (show Language.IntoVal joinBoxFn.toExpr joinBoxFn from ⟨rfl⟩)
  iframe Hpool Hlocal
  iapply (type_ctx_value tid joinBoxFn (joinFunctionType ty wf).own).mpr
  have own : (joinFunctionType ty wf).own = functionOwnership fp := rfl
  isimp only [own]
  have value := function_value_own fp .anon (.named "return") params body closed typed tid
  change ⊢ functionOwnership fp tid [joinBoxFn] at value
  iapply value

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
