module

public import Silmaril.SSA.SeaOfNodes.GCM.Execution.Denotation.Defs
public import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.Denotation.Defs
public import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Defs
import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.Diamond.MLIR.CF.Thms
import Silmaril.Proofs.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Denotation.Correctness

/-! Transfer and denotation of TwoBackedges in the shared typed CFG. -/

public section

namespace Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF

open SeaOfNodes.Diamond (ValueSort)
open SeaOfNodes.GCM.Execution (denote evalAt)
open SeaOfNodes.Loop.MLIR.CF (Op model evalOp)
open SeaOfNodes.MLIR (Word)
open SeaOfNodes.MLIR.Lowering (encodeValues)
open Tail.Diamond.MLIR.CF (destinationFrame exitFrame siteFrame source_entry_eval source_site_eval)
open Silmaril.MLIR.Arith (Env Width)
open Blocks (Bank)

variable {regs : List (ValueSort Width)} {result : Width}
variable (p : Program Op regs (.data result)) (input : Bank (regs := regs) model)

/-- The generic entry transfer supplies the native preheader's complete bank. -/
theorem evalAt_entry :
    evalAt (lower p) evalOp (encodeValues input) none =
      .inl (siteFrame 1 (p.preheader.eval model input)) :=
  source_entry_eval (src := p.source) (entry := 0) input

/-- Every labeled source transfer supplies its exact destination frame.
A native return routes the same word to the synthetic CF return block. -/
theorem evalAt_site (id : Fin 5) (bank : Bank (regs := regs) model) :
    evalAt (lower p) evalOp (encodeValues input) (some (siteFrame id bank)) =
      let next := (p.source id).body.eval model bank
      .inl (destinationFrame next ((p.source id).terminator.select model next)) :=
  source_site_eval (src := p.source) (entry := 0) input bank id

/-- The synthetic return block returns its typed singleton argument. -/
theorem evalAt_exit (word : Word result) :
    evalAt (lower p) evalOp (encodeValues input) (some (exitFrame word)) =
      .inr (Env.cons word .nil) :=
  rfl

/-- The shared CFG denotation is the native word denotation encoded as a
singleton result environment. -/
theorem denote_lower_eq :
    denote (lower p) evalOp (encodeValues input) =
      (p.denote model input).map (fun word => Env.cons word .nil) :=
  DenotationProofs.denote_lower_eq p input

end Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF
