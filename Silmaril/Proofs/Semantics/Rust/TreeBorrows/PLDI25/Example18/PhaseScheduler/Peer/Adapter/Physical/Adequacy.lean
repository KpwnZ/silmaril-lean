module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Physical.Simulation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Physical

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Physical

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter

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
    Concurrent.PoolSafe (Activation.Step m.targetProgram) target := by
  let sim := simulation m p programs policy
  refine ⟨?_, ?_, sim.targetSafe related safe⟩
  · rintro ⟨run, fair⟩
    obtain ⟨sourceRun, sourceFair, _⟩ :=
      sim.matchFairRounds (synchronous_returns programs policy) related safe run fair
    exact ⟨sourceRun, sourceFair⟩
  · intro schedule last i v run result
    obtain ⟨schedule', sourceLast, matched, final, aligned, _⟩ := sim.matchSteps related safe run
    obtain ⟨w, returned, obs⟩ := returns final result
    exact ⟨schedule', sourceLast, w, aligned, matched, returned, obs⟩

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
  scheduler_adequacy programs policy
    ⟨_, _, _, _, rfl, rfl, .reserved (.call programs.argsF) world site, script, targetPermit, sourcePermit⟩ safe

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Physical
