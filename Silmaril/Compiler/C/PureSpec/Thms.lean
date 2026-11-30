module

public import Silmaril.Compiler.C.PureSpec.Defs
import Silmaril.Proofs.Compiler.C.PureSpec.Basic

public section

namespace Silmaril.Compiler.C.PureSpec


theorem Body.flow_agrees {scope : List Scalar} {result : Scalar} (body : Body scope result)
    (args : List Int) :
    body.toFlow.run (flowSemantics scope result) args =
      (body.run args).map (fun value => (Flow.Control.returned value, args)) :=
  Proofs.Compiler.C.PureSpec.flow_agrees body args

theorem Contract.Checked.denotes_iff {Frame : Type} {spec : Contract}
    {body : Body spec.signature.params spec.signature.result}
    (checked : spec.Checked body) (args : List Int) (before after : Frame) (value : Int) :
    body.denotes args before value after spec.precondition ↔
      spec.denotes args before value after :=
  Proofs.Compiler.C.PureSpec.denotes_iff checked args before after value

end Silmaril.Compiler.C.PureSpec
