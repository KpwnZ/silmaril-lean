module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Adapter.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Aliases.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases

/-- The literal identified entry prefix hands off to aliased Reserved. -/
abbrev Related (m : PhaseScheduler.Model) := RelatedFor m (PhaseScheduler.Aliases.Phase m)

open PhaseScheduler (Model)
open PhaseScheduler.Peer.Adapter (MatchesSchedule Observes)
open Concurrent (PoolSteps PoolSafe FairDiverges)

@[expose] def Adequacy (m : Model) (target source : Pool) : Prop :=
  PoolSafe (Scheduled.Step m.targetProgram) target ∧
    (∀ {schedule : List Nat} {last : Pool} {i : Nat} {v : Source.Result},
      PoolSteps (Scheduled.Step m.targetProgram) target schedule last →
      last.threads[i]? = some (.inr v) →
      ∃ matched sourceLast w, MatchesSchedule schedule matched ∧
        PoolSteps (Scheduled.Step m.sourceProgram) source matched sourceLast ∧
        sourceLast.threads[i]? = some (.inr w) ∧ Observes m i last v sourceLast w) ∧
    (FairDiverges (Scheduled.Step m.targetProgram) target → FairDiverges (Scheduled.Step m.sourceProgram) source)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases
