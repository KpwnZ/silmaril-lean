module

public import Silmaril.SSA.SeaOfNodes.GCM.Execution.Denotation.Defs
import Silmaril.SSA.SeaOfNodes.GCM.Execution.Thms
import Silmaril.Proofs.SSA.SeaOfNodes.GCM.Execution.Denotation.Correctness

public section

namespace Silmaril.SSA.SeaOfNodes.GCM.Execution

open Silmaril.MLIR.Arith (Env Width)
open Silmaril.MLIR.CF (Cfg Frame)
open Silmaril.MLIR.Pure (Eval OpSignature)

variable {Op : OpSignature} {Label : List Width → Type} {Input Result : List Width}
variable {cfg : Cfg Op Label Input Result} {evalOp : Eval Op} {input : Env Input}
variable {current : Option (Frame Label)} {frame : Frame Label} {result : Env Result}

/-- Membership gives a concrete finite return of the entire typed result. -/
theorem mem_denoteFrom_iff_prefix :
    result ∈ denoteFrom cfg evalOp input current ↔
      ∃ fuel, (runPrefixFrom cfg evalOp input fuel current).result = some result :=
  DenotationProofs.mem_denoteFrom_iff_prefix

theorem mem_denoteFrom_iff_runFrom :
    result ∈ denoteFrom cfg evalOp input (some frame) ↔
      ∃ fuel, cfg.runFrom evalOp fuel input frame = some result :=
  mem_denoteFrom_iff_prefix.trans
    (exists_congr fun fuel => by rw [runPrefixFrom_result])

theorem mem_denote_iff_run :
    result ∈ denote cfg evalOp input ↔ ∃ fuel, cfg.run evalOp fuel input = some result :=
  mem_denoteFrom_iff_prefix.trans (exists_congr fun fuel => by rw [runPrefixFrom_result])

theorem denoteFrom_eq_none_iff :
    denoteFrom cfg evalOp input current = Part.none ↔
      ∀ fuel, (runPrefixFrom cfg evalOp input fuel current).result = none :=
  DenotationProofs.denoteFrom_eq_none_iff

theorem denoteFrom_eq_none_iff_runFrom :
    denoteFrom cfg evalOp input (some frame) = Part.none ↔
      ∀ fuel, cfg.runFrom evalOp fuel input frame = none :=
  denoteFrom_eq_none_iff.trans (forall_congr' fun fuel => by rw [runPrefixFrom_result])

/-- Undefined entry denotation agrees with the native CFG divergence predicate. -/
theorem denote_eq_none_iff :
    denote cfg evalOp input = Part.none ↔ cfg.Diverges evalOp input :=
  denoteFrom_eq_none_iff.trans (forall_congr' fun fuel => by rw [runPrefixFrom_result])

/-- Absence is exactly an infinite sequence of taken typed edges from the
given state. The total one-block transfer has no stuck case. -/
theorem denoteFrom_eq_none_iff_infinite :
    denoteFrom cfg evalOp input current = Part.none ↔
      ∃ frames : Nat → Option (Frame Label), frames 0 = current ∧
        ∀ n, ∃ next, evalAt cfg evalOp input (frames n) = .inl next ∧ frames (n + 1) = some next :=
  denoteFrom_eq_none_iff.trans DenotationProofs.all_prefixes_exhausted_iff

end Silmaril.SSA.SeaOfNodes.GCM.Execution
