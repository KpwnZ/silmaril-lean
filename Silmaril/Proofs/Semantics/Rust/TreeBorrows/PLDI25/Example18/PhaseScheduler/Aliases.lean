module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Aliases.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Aliases

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler hiding Phase
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Aliases
open OpenCall (seq)
open Concurrent (LocalSteps Reducible PoolSafe)

private theorem framed_loads {m : Model} {t s : Sparse.State} (held : Reserved m t s) :
    Activation.Step m.targetProgram t m.restFT (.inl (afterCopy m true)) t ∧
    Activation.Step m.sourceProgram s m.restFS (.inl (afterCopy m false)) s ∧
    Activation.Step m.targetProgram t (afterCopy m true) (.inl (atStore m true)) t ∧
    Activation.Step m.sourceProgram s (afterCopy m false) (.inl (atStore m false)) s :=
  Activation.cousin_load_steps m.atGT m.atGS held.world.framed held.size held.cleanup

private theorem store_match {m : Model} (programs : RelatedPrograms m) {t s : Sparse.State}
    (held : Reserved m t s) (sourceReady : Reducible (Activation.Step m.sourceProgram) s (atStore m false)) :
    ∃ t' s', Activation.Step m.targetProgram t (atStore m true) (.inl (afterStore m true)) t' ∧
      Activation.Step m.sourceProgram s (atStore m false) (.inl (afterStore m false)) s' ∧
      Active m t' s' := by
  obtain ⟨peer, s', step⟩ := sourceReady
  obtain ⟨rfl, rfl, target, framed, _, owned, cleanup, zero⟩ :=
    Activation.cousin_store_of_step (programT := m.targetProgram) m.atGT m.atGS
      held.world.framed held.targetWF held.cleanup held.targetTree held.sourceTree step
  have writes p (allow : m.allowed p) := Entry.Scheduled.preserve_public_store
    (m := m) (held.world.writes p allow) (programs.otherBlock p allow)
  exact ⟨_, _, target, step, ⟨⟨framed, writes⟩, owned, cleanup, zero, held.size⟩⟩

theorem progress_of_ready {m : Model} (programs : RelatedPrograms m) {t s : Slot} {e : Source.Expr}
    (phase : Phase m t s) (running : t.1 = .inl e)
    (sourceReady : ∀ {es}, s.1 = .inl es → Reducible (Activation.Step m.sourceProgram) s.2 es) :
    Reducible (Activation.Step m.targetProgram) t.2 e := by
  cases phase with
  | reserved pending held =>
    cases running
    exact Callee.framed_callee_progress programs.tables pending held.world (sourceReady rfl)
  | copy held =>
    cases running
    exact ⟨_, _, (framed_loads held).1⟩
  | deref held =>
    cases running
    exact ⟨_, _, (framed_loads held).2.2.1⟩
  | write held =>
    cases running
    obtain ⟨_, _, target, _, _⟩ := store_match programs held (sourceReady rfl)
    exact ⟨_, _, target⟩
  | discard =>
    cases running
    exact ⟨_, _, Steps.let_step _ _⟩
  | later phase => exact PhaseScheduler.phase_progress programs phase running sourceReady

theorem step_of_ready {m : Model} (programs : RelatedPrograms m) {t s : Slot} {e : Source.Expr}
    {next : Thread} {t' : Sparse.State}
    (phase : Phase m t s) (running : t.1 = .inl e)
    (sourceReady : ∀ {es}, s.1 = .inl es → Reducible (Activation.Step m.sourceProgram) s.2 es)
    (actual : Activation.Step m.targetProgram t.2 e next t') :
    ∃ n peer s', LocalSteps (Activation.Step m.sourceProgram) n s.1 s.2 peer s' ∧
      Phase m (next, t') (peer, s') ∧ (n = 0 → Callee.rank next < Callee.rank t.1) := by
  cases phase with
  | reserved pending held =>
    cases running
    obtain ⟨n, peer, s', run, world, kept, residual, rank⟩ :=
      Callee.framed_callee_step programs.tables pending held.world (sourceReady rfl) actual
    obtain ⟨wf, cleanup, shapeT, shapeS⟩ := Entry.Scheduled.preserve_alias_caller held.targetWF
      (.cons actual .refl) kept held.cleanup held.targetTree held.sourceTree
    have held' : Reserved m t' s' := ⟨world, wf, held.size, cleanup, shapeT, shapeS⟩
    refine ⟨n, peer, s', run, ?_, rank⟩
    cases residual with
    | pending p => exact .reserved p held'
    | resumed _ => exact .copy held'
  | copy held =>
    cases running
    obtain ⟨checkT, checkS, _, _⟩ := framed_loads held
    obtain ⟨_, rfl, rfl⟩ := Steps.activation_step
      (ActivationExpr.copy (cell := m.cell) (rest := m.atGT)) rfl actual checkT
    exact ⟨1, _, _, .cons checkS .refl, .deref held, nofun⟩
  | deref held =>
    cases running
    obtain ⟨_, _, checkT, checkS⟩ := framed_loads held
    obtain ⟨_, rfl, rfl⟩ := Steps.activation_step
      (ActivationExpr.deref (cell := m.cell) (rest := m.atGT) [.pointer m.loc m.via]) rfl actual checkT
    exact ⟨1, _, _, .cons checkS .refl, .write held, nofun⟩
  | write held =>
    cases running
    obtain ⟨_, _, checkT, matchS, active⟩ := store_match programs held (sourceReady rfl)
    obtain ⟨rfl, rfl⟩ := Activation.literal_store_deterministic actual checkT
    exact ⟨1, _, _, .cons matchS .refl, .discard active, nofun⟩
  | discard active =>
    cases running
    obtain ⟨rfl, rfl⟩ := Steps.let_step_inv actual
    exact ⟨1, _, _, .cons (Steps.let_step _ _) .refl, .later (.active (.call programs.argsG) active), nofun⟩
  | later phase =>
    obtain ⟨n, peer, s', run, continued, rank⟩ := PhaseScheduler.phase_step programs phase running sourceReady actual
    exact ⟨n, peer, s', run, .later continued, rank⟩

theorem phase_progress {m : Model} (programs : RelatedPrograms m) {t s : Slot} {e : Source.Expr}
    (phase : Phase m t s) (running : t.1 = .inl e)
    (safe : PoolSafe (Activation.Step m.sourceProgram) (runtimePool s)) :
    Reducible (Activation.Step m.targetProgram) t.2 e :=
  progress_of_ready programs phase running (fun h => safe .refl (i := 0) (by simp [runtimePool, h]))

theorem phase_step {m : Model} (programs : RelatedPrograms m) {t s : Slot} {e : Source.Expr}
    {next : Thread} {t' : Sparse.State}
    (phase : Phase m t s) (running : t.1 = .inl e)
    (safe : PoolSafe (Activation.Step m.sourceProgram) (runtimePool s))
    (actual : Activation.Step m.targetProgram t.2 e next t') :
    ∃ n peer s', LocalSteps (Activation.Step m.sourceProgram) n s.1 s.2 peer s' ∧
      Phase m (next, t') (peer, s') ∧ (n = 0 → Callee.rank next < Callee.rank t.1) :=
  step_of_ready programs phase running (fun h => safe .refl (i := 0) (by simp [runtimePool, h])) actual

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Aliases
