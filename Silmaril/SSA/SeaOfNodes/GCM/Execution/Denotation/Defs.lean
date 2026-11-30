module

public import Silmaril.SSA.SeaOfNodes.GCM.Execution.Defs
public import Silmaril.Semantics.Elgot.Defs

/-! Partial Elgot denotation of the typed CFG used by Sea of Nodes GCM. -/

@[expose] public section

namespace Silmaril.SSA.SeaOfNodes.GCM.Execution

open Silmaril.MLIR.Arith (Env Width)
open Silmaril.MLIR.CF (Cfg Frame)
open Silmaril.MLIR.Pure (Eval OpSignature)

variable {Op : OpSignature} {Label : List Width → Type} {Input Result : List Width}
variable (cfg : Cfg Op Label Input Result) (evalOp : Eval Op) (input : Env Input)

/-- Each typed block takes an edge or returns. The external input is fixed
across the iteration, and a taken edge supplies the next block's typed frame. -/
def iterationBody (current : Option (Frame Label)) : Part (Env Result ⊕ Option (Frame Label)) :=
  Part.some (match evalAt cfg evalOp input current with
    | .inl next => .inr (some next)
    | .inr result => .inl result)

/-- Iterate the one-block transfer from an entry or successor frame. -/
noncomputable def denoteFrom (current : Option (Frame Label)) : Part (Env Result) :=
  Silmaril.Elgot.Part.run (iterationBody cfg evalOp input) current

/-- Start the iteration at the anonymous entry. -/
noncomputable def denote : Part (Env Result) :=
  denoteFrom cfg evalOp input none

end Silmaril.SSA.SeaOfNodes.GCM.Execution
