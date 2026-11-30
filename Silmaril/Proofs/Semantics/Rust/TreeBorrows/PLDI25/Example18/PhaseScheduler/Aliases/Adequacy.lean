module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Aliases.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Aliases
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Pool
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Adequacy

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Aliases

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler hiding Phase
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Aliases

private theorem packed_return {m : Model} {peer : PackedThread} {result : PackedResult}
    (phase : Phase m (unpack (.inr result)) (unpack peer)) :
    ∃ value', peer = .inr value' ∧ Observe m result value' := by
  generalize eq : unpack (.inr result) = start at phase
  generalize peerEq : unpack peer = source at phase
  cases phase with
  | later phase => exact PhaseScheduler.packed_result (by rw [eq, peerEq]; exact phase)
  | _ => cases eq

private def simulation (m : Model) (programs : RelatedPrograms m) :
    Concurrent.LocalSimulation (PackedStep m.targetProgram) (PackedStep m.sourceProgram) (Observe m) where
  stateRel _ _ threads := threads.length = 1
  threadRel i t s := i = 0 ∧ Phase m (unpack t) (unpack s)
  rank _ t _ := Callee.rank (unpack t).1
  progress := by
    intro _ source i e _ _ lookup safe related
    obtain ⟨next, state, step⟩ := progress_of_ready programs related.2 rfl (PhaseScheduler.source_ready safe lookup)
    exact ⟨pack (next, state), (), next, state, step, rfl⟩
  matchStep := by
    intro _ _ source i e peer next length lookup safe related step
    obtain ⟨thread, t', actual, rfl⟩ := step
    obtain ⟨n, matched, s', run, continued, rank⟩ :=
      step_of_ready programs related.2 rfl (PhaseScheduler.source_ready safe lookup) actual
    have one : source.state = () := Subsingleton.elim _ _
    have packed := Pool.pack_local run
    change Concurrent.LocalSteps (PackedStep m.sourceProgram) n (pack (unpack peer)) ()
      (pack (matched, s')) () at packed
    rw [Pool.pack_unpack] at packed
    exact ⟨n, pack (matched, s'), (), by simpa only [one] using packed,
      by simpa only [List.length_set] using length, ⟨related.1, by simpa only [Pool.unpack_pack] using continued⟩,
      by simpa only [Pool.unpack_pack] using rank⟩
  finish := by
    intro _ source _ _ _ _ _ _ related
    obtain ⟨value', rfl, observed⟩ := packed_return related.2
    exact ⟨0, value', source.state, .refl, observed⟩

private theorem framed_finish {m : Model} (programs : RelatedPrograms m) :
    (simulation m programs).FramedFinish := by
  intro _ _ _ _ _ related _ targetAt sourceAt
  obtain ⟨_, impossible, _⟩ := packed_return (related.2.2 _ _ _ targetAt sourceAt).2
  cases impossible

theorem scheduler_adequacy {m : Model} {target source : Slot}
    (programs : RelatedPrograms m) (phase : Phase m target source)
    (safe : Concurrent.PoolSafe (Activation.Step m.sourceProgram) (runtimePool source)) :
    (Concurrent.FairDiverges (Activation.Step m.targetProgram) (runtimePool target) →
      Concurrent.FairDiverges (Activation.Step m.sourceProgram) (runtimePool source)) ∧
    (∀ {schedule : List Nat} {last : Pool} {v : Source.Result},
      Concurrent.PoolSteps (Activation.Step m.targetProgram) (runtimePool target) schedule last →
      last.threads[0]? = some (.inr v) →
      ∃ schedule' sourceLast,
        Concurrent.PoolSteps (Activation.Step m.sourceProgram) (runtimePool source) schedule' sourceLast ∧
        sourceLast.threads[0]? = some (.inr (.val [])) ∧ Observe m (v, last.state) (.val [], sourceLast.state)) ∧
    Concurrent.PoolSafe (Activation.Step m.targetProgram) (runtimePool target) := by
  apply Adequacy.adequacy_of_packed (simulation m programs) (framed_finish programs) _ safe
  refine ⟨rfl, rfl, ?_⟩
  intro i t s targetAt sourceAt
  cases i with
  | zero =>
    simp only [packedPool, List.getElem?_cons_zero, Option.some.injEq] at targetAt sourceAt
    subst t
    subst s
    exact ⟨rfl, by simpa only [Pool.unpack_pack] using phase⟩
  | succ i => simp [packedPool] at targetAt

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Aliases
