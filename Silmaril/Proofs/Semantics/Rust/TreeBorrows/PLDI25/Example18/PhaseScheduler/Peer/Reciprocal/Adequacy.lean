module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Fair

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer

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
    (∀ {schedule : List Nat} {last : Pool} {v : Source.Result},
      Concurrent.PoolSteps (Activation.Step m.targetProgram) target schedule last →
      last.threads[0]? = some (.inr v) →
      ∃ schedule' sourceLast,
        Concurrent.PoolSteps (Activation.Step m.sourceProgram) source schedule' sourceLast ∧
        sourceLast.threads[0]? = some (.inr (.val [])) ∧ Observe m (v, last.state) (.val [], sourceLast.state)) ∧
    Concurrent.PoolSafe (Activation.Step m.targetProgram) target := by
  have main : Phase m (entryT m t) (entryS m s) := .reserved (.call programs.argsF) world site
  have initial : StablePools m p (pool (entryT m t) (.inl peerT)) (pool (entryS m s) (.inl peerS)) :=
    ⟨_, _, _, _, rfl, rfl, main, script, targetPermit, sourcePermit⟩
  obtain ⟨safeT, returns⟩ := finite_adequacy programs policy initial safe
  exact ⟨Fair.match_fair programs policy initial safe, returns, safeT⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal
