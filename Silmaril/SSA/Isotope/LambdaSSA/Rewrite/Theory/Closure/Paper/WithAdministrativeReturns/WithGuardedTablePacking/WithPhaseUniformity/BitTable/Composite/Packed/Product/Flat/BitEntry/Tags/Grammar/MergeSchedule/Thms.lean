module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.MergeSchedule.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.MergeSchedule.Replay

/-! # Replay a checked finite quotient in the guarded table-packing closure -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable

open Paper.WithCaseBind.BitQuery (signature)
open TwoExitPoll (observe observe_eq_of_valid)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {N K M : Nat} {original : NTable N} {target : NTable K}
  {f : Fin (N + 1) → Fin (K + 1)}

theorem MergeLayout.pick_rightInverse (layout : MergeLayout K) :
    Function.RightInverse layout.pick layout.rowMap :=
  layout_rightInverse layout

theorem RowSimulation.rowsAgree (sim : RowSimulation original target f) : RowsAgree original f :=
  agrees_of_simulation sim

/-- Given a final row simulation, a finer stage need only check the
dependencies between its merged reply destinations. A mismatched opcode
or an exit against a jump would already violate the final simulation. -/
theorem RowSimulation.rowsAgree_of_dependencies {g : Fin (N + 1) → Fin (M + 1)}
    {final : NTable M} (sim : RowSimulation original final g)
    (refines : ∀ i j, f i = f j → g i = g j)
    (ready : ∀ i j tag p q, f i = f j →
      original.branch i tag = .goto p → original.branch j tag = .goto q → f p = f q) :
    RowsAgree original f :=
  agrees_of_dependencies sim refines ready

namespace MergeSchedule

/-- Every nonempty schedule starts with a surjective smaller stage whose
rows already agree. This condition also applies when the final map is a
valid simulation. -/
theorem first_merge {q : Nat} {source : NTable (q + 1)}
    {g : Fin (q + 2) → Fin (K + 1)} (schedule : MergeSchedule source K g) (smaller : K < q + 1) :
    ∃ ρ : Fin (q + 2) → Fin (q + 1), Function.Surjective ρ ∧ RowsAgree source ρ :=
  first_merge_proof schedule smaller

theorem simulation (schedule : MergeSchedule original K f) :
    RowSimulation original schedule.output f :=
  simulate_output schedule

/-- The computed table is the written quotient at the same numbering. -/
theorem output_eq (schedule : MergeSchedule original K f) (sim : RowSimulation original target f) :
    schedule.output = target :=
  output_eq_proof schedule sim

/-- Replay the exact original and target tables. The intermediate
tables and their pair certificates are constructed from the schedule. -/
theorem replay_to (schedule : MergeSchedule original K f) (sim : RowSimulation original target f) :
    WithGuardedTablePacking.Eqv false [Bit] original.source target.source [Bit] :=
  replay_to_proof schedule sim

theorem replay (schedule : MergeSchedule original K f) :
    WithGuardedTablePacking.Eqv false [Bit] original.source schedule.output.source [Bit] :=
  schedule.replay_to schedule.simulation

/-- Replay the same comparison with any common guarded ordered-exit continuation. -/
theorem replay_withExit (schedule : MergeSchedule original K f) (sim : RowSimulation original target f)
    {L : LCtx (Ty Empty)} {k : Region signature.Instr} (hk : ValueBranches [Bit, Bit] k L) :
    WithGuardedTablePacking.Eqv false [Bit] (original.withExit k) (target.withExit k) L :=
  .lsubstPost (schedule.replay_to sim) original.source_typed target.source_typed
    (fun _ _ hi => (List.mem_singleton.mp (List.mem_of_getElem? hi)).symm ▸ hk.hasType)

theorem valid_withExit (schedule : MergeSchedule original K f) (sim : RowSimulation original target f)
    {L : LCtx (Ty Empty)} {k : Region signature.Instr} (hk : ValueBranches [Bit, Bit] k L) :
    Valid (original.withExit_typed hk).hasType (target.withExit_typed hk).hasType :=
  WithGuardedTablePacking.valid_of_eqv false (schedule.replay_withExit sim hk) _ _

/-- Equality of the original complete ordered trace arrows. -/
theorem same_ordered_traces (schedule : MergeSchedule original K f) (sim : RowSimulation original target f)
    {L : LCtx (Ty Empty)} {k : Region signature.Instr} (hk : ValueBranches [Bit, Bit] k L) :
    observe (original.withExit k) = observe (target.withExit k) :=
  funext (observe_eq_of_valid (schedule.valid_withExit sim hk))

end MergeSchedule
end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable
