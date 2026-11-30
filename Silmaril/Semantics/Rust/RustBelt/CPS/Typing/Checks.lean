module

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Thms

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.ProgramLogic Lifetime

private def unitAddress : Value := .lit (.loc ⟨0, 0⟩)

private def forwardBody : Expr := .app (.var "out") [unitAddress.toExpr]

private def mainBodyExpr : Expr :=
  Expr.letIn (.named "out") (.var "return") forwardBody

private def forwardMain : Value := .recursive .anon [.named "return"] mainBodyExpr rfl

-- Main binds the supplied continuation locally and jumps to it with a boxed unit.
section
variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem forwardMain_typed :
    TypedVal (GF := GF) forwardMain mainType := by
  let boxUnit := boxOwnership (GF := GF) 0 unitOwnership
  change TypedVal (Value.recursive .anon [.named "return"] mainBodyExpr rfl)
    (nullaryFnOwnership (A := Unit) (fun _ _ => []) (fun _ => 0) (fun _ => unitOwnership))
  apply typed_val_nullary
  intro _ κ k
  iunfold typedBody
  iintro %tid HLft HE Htid Hlocal Hcont Hempty
  let ret := returnCont κ k boxUnit
  let args : Vector Value ret.arity := Vector.singleton unitAddress
  have jump := typed_body_jump [] [ret] ret args List.mem_cons_self
  have instantiate : unaryBody .anon (.named "return") mainBodyExpr k =
      .app (Value.recursive .anon [.named "out"] forwardBody rfl).toExpr [k.toExpr] := rfl
  isimp only [instantiate]
  iapply wp_rec_one .anon (.named "out") forwardBody rfl k
  inext
  have forward : unaryBody .anon (.named "out") forwardBody k =
      .app ret.continuation.toExpr (args.toList.map Value.toExpr) := rfl
  isimp only [forward]
  ihave Hjump := jump
  iunfold typedBody at Hjump
  have lifetimes : ret.lifetimes = [(κ, [])] := rfl
  have inputs : ret.inputs args = [.hasty unitAddress.toExpr boxUnit] := rfl
  isimp only [lifetimes, inputs] at Hjump
  iapply Hjump $$ %tid HLft HE Htid Hlocal Hcont [Hempty]
  iapply (type_ctx_value tid unitAddress boxUnit).mpr
  iapply (box_unit_ownership tid unitAddress).mpr
  iunfold boxUnitOwn
  ipureintro
  exact ⟨⟨0, 0⟩, rfl⟩

end

private theorem singletonBeta (self param : Binder) (body : Expr)
    (closed : body.Closed (Binder.names [self, param])) (arg : Value) :
    Language.ErasedStep
      ([.app (Value.recursive self [param] body closed).toExpr [arg.toExpr]], Heap.empty)
      ([unaryBody self param body arg], Heap.empty) := by
  have step : ControlStep
      (.app (.recursive self [param] body) [arg.toExpr]) (unaryBody self param body arg) :=
    .beta (by simp [toValue_toExpr]) closed rfl
  exact ⟨[], .atomic (iris_primStep_iff.mpr ⟨rfl, .fill [] (.control step)⟩) [] []⟩

private theorem forwardMain_reaches :
    Reaches ([entry forwardMain], Heap.empty) ([.lit .poison], Heap.empty) := by
  have enter : Reaches _ _ :=
    .single (singletonBeta .anon (.named "return") mainBodyExpr rfl exitCont)
  exact (enter.tail (singletonBeta .anon (.named "out") forwardBody rfl exitCont)).tail
    (singletonBeta .anon .anon (.lit .poison) rfl unitAddress)

example :
    NonracingThreadpool [.lit .poison] Heap.empty ∧
      ∀ e ∈ ([.lit .poison] : List Expr), PrimStep.NotStuck (e, Heap.empty) :=
  typed_val_soundness_closed forwardMain_typed forwardMain_reaches

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
