module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.Example.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.OrderedExits.Example

/-! # Three ordered Bit exits and a state-changing cycle -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.OrderedExits.Example

open NTable.OrderedReflection (prefixObserve)
open TwoExitPoll (Result encodeBit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit bit)

theorem padding_map (slot : Fin 3) : RowMap (cycle slot) (padded slot) Fin.castSucc :=
  ⟨rfl, fun i => by simp [padded], fun i flag => by simp [padded]⟩

theorem padding_replay (slot : Fin 3) :
    WithPhaseUniformity.Eqv false [Bit] (cycle slot).source (padded slot).source (Bits 3) :=
  (padding_map slot).replay

theorem run_word (slot : Fin 3) (r : Except Bool Result) :
    (r, cycleWord) ∈ (prefixObserve (cycle slot).source false).outcomes ↔
      r = .ok (slot.val, encodeBit (bit true)) :=
  run_word_proof slot r

theorem reaches_each_exit (i : Fin 3) :
    ∃ w, (.ok (i.val, encodeBit (bit true)), w) ∈ (prefixObserve (cycle 2).source false).outcomes :=
  three_exits_proof i

theorem changed_exit_ne :
    prefixObserve (cycle 2).source false ≠ prefixObserve (cycle 1).source false := by
  intro eq
  have ends := (run_word 1 (.ok (2, encodeBit (bit true)))).1 (eq ▸ (run_word 2 _).2 rfl)
  exact (by decide : (2 : Nat) ≠ 1) (congrArg Prod.fst (Except.ok.inj ends))

theorem changed_exit_no_replay :
    ¬ WithPhaseUniformity.Eqv false [Bit] (cycle 2).source (cycle 1).source (Bits 3) :=
  fun h => changed_exit_ne ((prefix_eq_iff_replay.2 h) false)

theorem changed_exit_invalid :
    ¬ Valid (cycle 2).source_typed.hasType (cycle 1).source_typed.hasType :=
  fun h => changed_exit_ne ((prefix_eq_iff_valid.2 h) false)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.OrderedExits.Example
