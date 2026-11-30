module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler

/-- The selected target slot can step at each running phase. Source
reducibility at a call supplies the lookup in its installed program. -/
theorem phase_progress {m : Model} (programs : RelatedPrograms m) {t s : Slot} {e : Source.Expr}
    (phase : Phase m t s) (running : t.1 = .inl e)
    (sourceReady : ∀ {es}, s.1 = .inl es → Concurrent.Reducible (Activation.Step m.sourceProgram) s.2 es) :
    Concurrent.Reducible (Activation.Step m.targetProgram) t.2 e :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.phase_progress programs phase running sourceReady

/-- Every concrete target step restores the selected pair's phase. The
callee rank bounds stutter, and activation, publication, call exit and
return each make positive source progress. -/
theorem phase_step {m : Model} (programs : RelatedPrograms m) {t s : Slot} {e : Source.Expr}
    {next : Thread} {t' : Sparse.State}
    (phase : Phase m t s) (running : t.1 = .inl e)
    (sourceReady : ∀ {es}, s.1 = .inl es → Concurrent.Reducible (Activation.Step m.sourceProgram) s.2 es)
    (step : Activation.Step m.targetProgram t.2 e next t') :
    ∃ n peer s', Concurrent.LocalSteps (Activation.Step m.sourceProgram) n s.1 s.2 peer s' ∧
      Phase m (next, t') (peer, s') ∧ (n = 0 → Callee.rank next < Callee.rank t.1) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.phase_step programs phase running sourceReady step

/-- A closed simulation with one slot at index zero. Carrying the physical
state in that slot makes phase evidence available to the scheduler's thread
relation. The singleton representation preserves the original reductions. -/
@[expose] def simulation (m : Model) (programs : RelatedPrograms m) :
    Concurrent.LocalSimulation (PackedStep m.targetProgram) (PackedStep m.sourceProgram) (Observe m) where
  stateRel _ _ threads := threads.length = 1
  threadRel i t s := i = 0 ∧ Phase m (unpack t) (unpack s)
  rank _ t _ := Callee.rank (unpack t).1
  progress := by
    intro _ _ _ _ _ _ lookup safe related
    exact Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.packed_progress programs lookup safe related.2
  matchStep := by
    intro _ _ _ _ _ _ _ length lookup safe related step
    obtain ⟨n, peer, run, next, rank⟩ :=
      Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.packed_match
        programs lookup safe related.2 step
    exact ⟨n, peer, (), run, by simpa only [List.length_set] using length, ⟨related.1, next⟩, rank⟩
  finish := by
    intro _ source _ _ _ _ _ _ related
    obtain ⟨value', rfl, observed⟩ :=
      Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.packed_result related.2
    exact ⟨0, value', source.state, .refl, observed⟩

/-- The return phase has already matched the source's empty result. -/
theorem framed_finish {m : Model} (programs : RelatedPrograms m) :
    (simulation m programs).FramedFinish := by
  intro _ _ _ _ _ related _ targetAt sourceAt
  obtain ⟨_, impossible, _⟩ :=
    Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.packed_result
      (related.2.2 _ _ _ targetAt sourceAt).2
  cases impossible

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler
