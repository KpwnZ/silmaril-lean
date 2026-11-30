module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Physical.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Physical
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter

/-- Use the original physical no-fork pools. Each selected-step proof
updates the whole phase relation, including evidence at the other slot. -/
@[expose] def simulation (m : Model) (p : Sparse.Place) (programs : RelatedPrograms m)
    (policy : Policy m p) :
    PoolSimulation (Activation.Step m.targetProgram) (Activation.Step m.sourceProgram) (Observes m) where
  related := StablePools m p
  rank target _ i := physicalRank target i
  length := by
    intro _ _ related
    exact Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Physical.length related
  progress := by
    intro _ _ _ _ related safe lookup
    exact Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.pool_progress programs related safe lookup
  matchStep := by
    intro _ _ _ _ related safe step
    exact Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Physical.matchStep programs policy related safe step
  observeResult := by
    intro _ _ _ _ _ related _ lookupT lookupS
    exact Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Physical.observeResult related lookupT lookupS
  finish := by
    intro _ _ _ _ _ related _ lookupT lookupS
    exact (Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Physical.noFinish related lookupT lookupS).elim

/-- Both actual slots have already returned on the source when their
target value is observed. -/
theorem synchronous_returns {m : Model} {p : Sparse.Place} (programs : RelatedPrograms m)
    (policy : Policy m p) : (simulation m p programs policy).SynchronousReturns := by
  intro _ _ _ _ _ related lookupT lookupS
  exact Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Physical.noFinish related lookupT lookupS

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter
