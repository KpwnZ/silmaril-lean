module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Simulation.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Adequacy

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler

/-- Scheduler adequacy for the actual singleton pools from the Reserved
entry. The result transfers fair divergence, matches each observed return
with the public byte and erased call token, and proves target safety. -/
theorem scheduler_adequacy {m : Model} {t s : Sparse.State}
    (programs : RelatedPrograms m)
    (world : Callee.World m.allowed m.scalarRel m.view m.owners m.call m.tag m.cell.location
      m.loc (.reserved false) t s)
    (site : Activation.Site m.cell m.loc m.root m.via m.call t s)
    (safe : Concurrent.PoolSafe (Activation.Step m.sourceProgram) (runtimePool (entryS m s))) :
    (Concurrent.FairDiverges (Activation.Step m.targetProgram) (runtimePool (entryT m t)) →
      Concurrent.FairDiverges (Activation.Step m.sourceProgram) (runtimePool (entryS m s))) ∧
    (∀ {schedule : List Nat} {last : Pool} {v : Source.Result},
      Concurrent.PoolSteps (Activation.Step m.targetProgram) (runtimePool (entryT m t)) schedule last →
      last.threads[0]? = some (.inr v) →
      ∃ schedule' sourceLast,
        Concurrent.PoolSteps (Activation.Step m.sourceProgram) (runtimePool (entryS m s)) schedule' sourceLast ∧
        sourceLast.threads[0]? = some (.inr (.val [])) ∧ Observe m (v, last.state) (.val [], sourceLast.state)) ∧
    Concurrent.PoolSafe (Activation.Step m.targetProgram) (runtimePool (entryT m t)) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Adequacy.scheduler_adequacy
    programs world site safe

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler
