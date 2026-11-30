module

import Silmaril.SSA.SeaOfNodes.GCM.Execution.Denotation.Thms
import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Defs

namespace Silmaril.SSA.SeaOfNodes.GCM.Execution.DenotationRegression

open Silmaril.MLIR.Arith (Env Width)
open Silmaril.MLIR.CF (Cfg Frame)
open Silmaril.MLIR.Pure (i1)
open Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF (TargetOp evalOp)

private def i8 : Width := ⟨8, by decide⟩

private inductive Label : List Width → Type where
  | loop (index : Nat) : Label [i1]
  | exit : Label [i8]

-- The true arm feeds the captured input bit around the backedge.
-- The false arm sends the captured word to a differently typed return block.
private def cfg : Cfg TargetOp Label [i1, i8] [i8, i1] where
  entry := .letOp (.original (.constant (w := i1) 1)) .nil
    (.terminator (.br ⟨.loop 0, .cons .here .nil⟩))
  block
    | .loop index => .terminator (.condBr .here
        ⟨.loop index, .cons (.there .here) .nil⟩
        ⟨.exit, .cons (.there (.there .here)) .nil⟩)
    | .exit => .terminator (.ret (.cons .here (.cons (.there .here) .nil)))

private def input (flag : BitVec 1) : Env [i1, i8] := .cons flag (.cons 37 .nil)
private def output : Env [i8, i1] := .cons 37 (.cons 0 .nil)

private theorem short_budget : cfg.run evalOp 3 (input 0) = none := rfl

private theorem returns_after_backedge : cfg.run evalOp 4 (input 0) = some output := rfl

private theorem denotes_exact_result : output ∈ denote cfg evalOp (input 0) :=
  mem_denote_iff_run.mpr ⟨4, returns_after_backedge⟩

private theorem denotes_from_other_label :
    output ∈ denoteFrom cfg evalOp (input 0) (some ⟨.loop 12, .cons 1 .nil⟩) :=
  mem_denoteFrom_iff_runFrom.mpr ⟨3, rfl⟩

private def spinningFrames : Nat → Option (Frame Label)
  | 0 => none
  | _ + 1 => some ⟨.loop 0, .cons 1 .nil⟩

private theorem looping_denotation : denote cfg evalOp (input 1) = Part.none := by
  refine denoteFrom_eq_none_iff_infinite.mpr ⟨spinningFrames, rfl, fun n => ?_⟩
  cases n <;> exact ⟨⟨.loop 0, .cons 1 .nil⟩, rfl, rfl⟩

private theorem looping_exhausts_all_fuel : cfg.Diverges evalOp (input 1) :=
  denote_eq_none_iff.mp looping_denotation

end Silmaril.SSA.SeaOfNodes.GCM.Execution.DenotationRegression
