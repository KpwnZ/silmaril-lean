module

public import Silmaril.SSA.SeaOfNodes.GCM.Execution.Denotation.Defs
public import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.Denotation.Defs
public import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Defs
import Silmaril.SSA.SeaOfNodes.GCM.Execution.Denotation.Thms
import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.Denotation.Thms
import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Thms

public section

namespace Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.DenotationProofs

open SeaOfNodes.Diamond (ValueSort)
open SeaOfNodes.GCM.Execution (denote mem_denote_iff_run)
open SeaOfNodes.Loop.MLIR.CF (Op model evalOp)
open SeaOfNodes.MLIR.Lowering (encodeValues)
open Silmaril.MLIR.Arith (Env Width)
open Blocks (Bank)

variable {regs : List (ValueSort Width)} {result : Width}

theorem denote_lower_eq (p : Program Op regs (.data result)) (input : Bank (regs := regs) model) :
    denote (lower p) evalOp (encodeValues input) =
      (p.denote model input).map (fun word => Env.cons word .nil) := by
  apply Part.ext
  intro env
  cases env with
  | cons word tail =>
    cases tail
    refine (mem_denote_iff_run.trans ((returns_iff p input word).trans
      (p.mem_denote_iff_native model input word).symm)).trans ?_
    refine Iff.trans ?_ (Part.mem_map_iff _).symm
    constructor
    · intro member
      exact ⟨word, member, rfl⟩
    · rintro ⟨value, member, equal⟩
      have same : value = word := congrArg (fun env : Env [result] => env.get .here) equal
      exact same ▸ member

end Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.DenotationProofs
