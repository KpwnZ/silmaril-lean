module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Aliases.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Aliases
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Aliases.Adequacy

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Aliases

open Concurrent (LocalSteps Reducible PoolSafe)

/-- Source pool safety supplies the readiness needed for each related target phase. -/
theorem phase_progress {m : Model} (programs : RelatedPrograms m) {t s : Slot} {e : Source.Expr}
    (phase : Phase m t s) (running : t.1 = .inl e)
    (safe : PoolSafe (Activation.Step m.sourceProgram) (runtimePool s)) :
    Reducible (Activation.Step m.targetProgram) t.2 e :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Aliases.phase_progress
    programs phase running safe

/-- Match every actual target phase step. The two loads, store and discard advance the source.
Callee stuttering strictly decreases the existing expression rank. -/
theorem phase_step {m : Model} (programs : RelatedPrograms m) {t s : Slot} {e : Source.Expr}
    {next : Thread} {t' : Sparse.State}
    (phase : Phase m t s) (running : t.1 = .inl e)
    (safe : PoolSafe (Activation.Step m.sourceProgram) (runtimePool s))
    (actual : Activation.Step m.targetProgram t.2 e next t') :
    ∃ n peer s', LocalSteps (Activation.Step m.sourceProgram) n s.1 s.2 peer s' ∧
      Phase m (next, t') (peer, s') ∧ (n = 0 → Callee.rank next < Callee.rank t.1) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Aliases.phase_step
    programs phase running safe actual

/-- Transfer source safety and match returns and fair divergence for the actual singleton
pools from any related aliased phase. -/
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
    Concurrent.PoolSafe (Activation.Step m.targetProgram) (runtimePool target) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Aliases.scheduler_adequacy
    programs phase safe

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Aliases
