module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.IntegerWorker.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed
open Iris Iris.BI Iris.Std Iris.ProgramLogic Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem int_call_once_typed :
    TypedVal intCallOnce (packedUnaryFunction
      (spawnCallOnceParams (spawnInteger (GF := GF)) spawnInteger spawnIntegerWf spawnIntegerWf)).own := by
  let ty := spawnInteger (GF := GF)
  let sig := spawnCallOnceParams ty ty spawnIntegerWf spawnIntegerWf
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

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
