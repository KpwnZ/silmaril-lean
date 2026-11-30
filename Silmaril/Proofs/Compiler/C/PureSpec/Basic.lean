module

public import Silmaril.Compiler.C.PureSpec.Defs

public section

namespace Silmaril.Proofs.Compiler.C.PureSpec

open Silmaril.Compiler.C
open Silmaril.Compiler.C.PureSpec

theorem flow_agrees {scope : List Scalar} {result : Scalar} (body : Body scope result)
    (args : List Int) :
    body.toFlow.run (flowSemantics scope result) args =
      (body.run args).map (fun value => (Flow.Control.returned value, args)) := by
  induction body with
  | ret value =>
    simp only [Body.toFlow, Body.run, Flow.Stmt.run, Flow.Step.bind, flowSemantics, Sum.elim_inr]
    cases value.eval args <;> rfl
  | branch test yes no ihYes ihNo =>
    simp only [Body.toFlow, Body.run, Flow.Stmt.run, Flow.Step.bind, flowSemantics, Sum.elim_inl]
    cases test.eval args with
    | error failure => rfl
    | ok value =>
      by_cases zero : value = 0
      · simpa [Except.map, Bind.bind, Except.bind, Flow.Step.pure, flowSemantics, zero] using ihNo
      · simpa [Except.map, Bind.bind, Except.bind, Flow.Step.pure, flowSemantics, zero] using ihYes

theorem denotes_iff {Frame : Type} {spec : Contract}
    {body : Body spec.signature.params spec.signature.result}
    (checked : spec.Checked body) (args : List Int) (before after : Frame) (value : Int) :
    body.denotes args before value after spec.precondition ↔
      spec.denotes args before value after := by
  constructor
  · rintro ⟨domain, run, frame⟩
    exact ⟨domain, Except.ok.inj (run.symm.trans (checked.evaluates args domain)), frame⟩
  · rintro ⟨domain, rfl, frame⟩
    exact ⟨domain, checked.evaluates args domain, frame⟩

end Silmaril.Proofs.Compiler.C.PureSpec
