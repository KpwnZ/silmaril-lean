module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Simulation.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Simulation.Prefix
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Simulation.Physical

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved

open PhaseScheduler (Model RelatedPrograms)
open PhaseScheduler.Peer (Policy StablePools)
open PhaseScheduler.Peer.Adapter (Observes PoolSimulation physicalRank roundSchedule MatchesSchedule)
open Concurrent (PoolStep PoolSteps PoolSafe ScheduledRun)

/-- Invert an actual selected target step and match the same selection. The remaining caller
count decreases only at slot zero. -/
theorem prefix_step {m : Model} {p : Sparse.Place} {n i : Nat} {target source target' : Example18.Pool}
    (policy : Policy m p) (paired : PrefixPools m p (n + 1) target source)
    (step : PoolStep (Scheduled.Step m.targetProgram) target i target') :
    ∃ source', PoolStep (Scheduled.Step m.sourceProgram) source i source' ∧
      PrefixPools m p (if i = 0 then n else n + 1) target' source' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Simulation.prefix_step policy paired step

/-- At any reached zero-prefix pair, derive the physical adapter relation and Activation
source safety. -/
theorem safe_handoff {m : Model} {p : Sparse.Place} {initial target source : Example18.Pool}
    {schedule : List Nat} (programs : RelatedPrograms m)
    (paired : PrefixPools m p 0 target source)
    (reached : PoolSteps (Scheduled.Step m.sourceProgram) initial schedule source)
    (safe : PoolSafe (Scheduled.Step m.sourceProgram) initial) :
    StablePools m p target source ∧ SourceGrammar m source ∧
      PoolSafe (Activation.Step m.sourceProgram) source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Simulation.safe_handoff programs paired reached safe

/-- Match the combined runtime on the actual two-slot pools. The
same per-slot rank applies at entry and after the handoff. -/
@[expose] def physicalSimulation (m : Model) (p : Sparse.Place)
    (programs : RelatedPrograms m) (policy : Policy m p) :
    PoolSimulation (Scheduled.Step m.targetProgram) (Scheduled.Step m.sourceProgram) (Observes m) where
  related := RelatedPhysical m p
  rank target _ i := physicalRank target i
  length := by
    intro _ _ h
    exact Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Simulation.physical_length h
  progress := by
    intro _ _ _ _ related safe lookup
    exact Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Simulation.physical_progress programs policy related safe lookup
  matchStep := by
    intro _ _ _ _ related safe step
    exact Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Simulation.physical_step programs policy related safe step
  observeResult := by
    intro _ _ _ _ _ related safe lookupT lookupS
    exact Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Simulation.physical_observes programs policy related safe lookupT lookupS
  finish := by
    intro _ _ _ _ _ related _ lookupT lookupS
    exact (Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Simulation.physical_sync programs policy related lookupT lookupS).elim

/-- A returned target slot has already returned on the source. -/
theorem physical_synchronous_returns {m : Model} {p : Sparse.Place}
    (programs : RelatedPrograms m) (policy : Policy m p) :
    (physicalSimulation m p programs policy).SynchronousReturns := by
  intro _ _ _ _ _ related lookupT lookupS
  exact Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Simulation.physical_sync programs policy related lookupT lookupS

/-- Align fair rounds over the original physical pools, including
rounds that cross the last literal entry step. -/
theorem match_fair_rounds {m : Model} {p : Sparse.Place} {target source : Example18.Pool}
    (programs : RelatedPrograms m) (policy : Policy m p)
    (related : RelatedPhysical m p target source) (safe : PoolSafe (Scheduled.Step m.sourceProgram) source)
    (targetRun : ScheduledRun (Scheduled.Step m.targetProgram) target) (fair : targetRun.Fair) :
    ∃ sourceRun : ScheduledRun (Scheduled.Step m.sourceProgram) source, sourceRun.Fair ∧
      ∃ index : Nat → Nat, index 0 = 0 ∧
        (∀ n, RelatedPhysical m p (targetRun.pool (index n)) (sourceRun.pool n)) ∧
        ∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule targetRun.schedule (index n) count) (sourceRun.schedule n) :=
  (physicalSimulation m p programs policy).matchFairRounds
    (physical_synchronous_returns programs policy) related safe targetRun fair

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved
