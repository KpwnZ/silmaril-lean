module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Physical.Simulation.Thms
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Physical.Adequacy

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter

open Peer (Policy StablePools StablePermit Related pool)

/-- Match a fair run directly on the two actual pools. All indices and
round intervals refer to the physical schedules. -/
theorem match_fair_rounds {m : Model} {p : Sparse.Place} {target source : Pool}
    (programs : RelatedPrograms m) (policy : Policy m p)
    (related : StablePools m p target source)
    (safe : Concurrent.PoolSafe (Activation.Step m.sourceProgram) source)
    (targetRun : Concurrent.ScheduledRun (Activation.Step m.targetProgram) target) (fair : targetRun.Fair) :
    ∃ sourceRun : Concurrent.ScheduledRun (Activation.Step m.sourceProgram) source, sourceRun.Fair ∧
      ∃ index : Nat → Nat, index 0 = 0 ∧
        (∀ n, StablePools m p (targetRun.pool (index n)) (sourceRun.pool n)) ∧
        ∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule targetRun.schedule (index n) count) (sourceRun.schedule n) :=
  (simulation m p programs policy).matchFairRounds
    (synchronous_returns programs policy) related safe targetRun fair

/-- Adequacy for the original physical two-slot scheduler. Returns match
the exact selection order in the sense of `MatchesSchedule`; neither
slot needs source-only completion. -/
theorem scheduler_adequacy {m : Model} {p : Sparse.Place} {target source : Pool}
    (programs : RelatedPrograms m) (policy : Policy m p)
    (related : StablePools m p target source)
    (safe : Concurrent.PoolSafe (Activation.Step m.sourceProgram) source) :
    (Concurrent.FairDiverges (Activation.Step m.targetProgram) target →
      Concurrent.FairDiverges (Activation.Step m.sourceProgram) source) ∧
    (∀ {schedule : List Nat} {last : Pool} {i : Nat} {v : Source.Result},
      Concurrent.PoolSteps (Activation.Step m.targetProgram) target schedule last →
      last.threads[i]? = some (.inr v) →
      ∃ schedule' sourceLast w, MatchesSchedule schedule schedule' ∧
        Concurrent.PoolSteps (Activation.Step m.sourceProgram) source schedule' sourceLast ∧
        sourceLast.threads[i]? = some (.inr w) ∧ Observes m i last v sourceLast w) ∧
    Concurrent.PoolSafe (Activation.Step m.targetProgram) target :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Physical.scheduler_adequacy programs policy related safe

/-- Start the adapter at the supplied Reserved caller and live peer. -/
theorem reserved_adequacy {m : Model} {p : Sparse.Place} {t s : Sparse.State}
    {peerT peerS : Source.Expr} (programs : RelatedPrograms m) (policy : Policy m p)
    (world : Callee.World m.allowed m.scalarRel m.view m.owners m.call m.tag m.cell.location
      m.loc (.reserved false) t s)
    (site : Activation.Site m.cell m.loc m.root m.via m.call t s)
    (script : Related m.scalarRel p (.inl peerT) (.inl peerS))
    (targetPermit : StablePermit p t) (sourcePermit : StablePermit p s)
    (safe : Concurrent.PoolSafe (Activation.Step m.sourceProgram) (pool (entryS m s) (.inl peerS))) :
    let target := pool (entryT m t) (.inl peerT)
    let source := pool (entryS m s) (.inl peerS)
    (Concurrent.FairDiverges (Activation.Step m.targetProgram) target →
      Concurrent.FairDiverges (Activation.Step m.sourceProgram) source) ∧
    (∀ {schedule : List Nat} {last : Pool} {i : Nat} {v : Source.Result},
      Concurrent.PoolSteps (Activation.Step m.targetProgram) target schedule last →
      last.threads[i]? = some (.inr v) →
      ∃ schedule' sourceLast w, MatchesSchedule schedule schedule' ∧
        Concurrent.PoolSteps (Activation.Step m.sourceProgram) source schedule' sourceLast ∧
        sourceLast.threads[i]? = some (.inr w) ∧ Observes m i last v sourceLast w) ∧
    Concurrent.PoolSafe (Activation.Step m.targetProgram) target :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Physical.reserved_adequacy programs policy world site script targetPermit sourcePermit safe

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter
