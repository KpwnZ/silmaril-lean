module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Adapter.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Aliases.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Effect.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Overwrite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Aliases.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.State
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Access

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools (Caller)
open PhaseScheduler (Model Slot RelatedPrograms Active PostExit runtimePool ActivationExpr)
open PhaseScheduler.Aliases (Phase Reserved afterCopy atStore afterStore)
open PhaseScheduler.Peer (Policy Keeps Unprotected)
open OpenCall (overwrite overwrite_domain overwrite_wf)
open Concurrent (LocalSteps PoolSafe)

private theorem overwrite_cell {s : Sparse.State} {l loc : Location} {old value : Sparse.Scalar}
    {tag : Sparse.NumericTag} (present : s.heap l = some old) (cell : LocalCell s loc tag) :
    LocalCell (overwrite s l value) loc tag :=
  ⟨fun off => (overwrite_domain present value (loc.1, off)) ▸ cell.cell off, cell.root⟩

theorem overwrite_reserved_separate {m : Model} {p : Sparse.Place} {v w oldT oldS : Sparse.Scalar}
    {t s : Sparse.State} (sep : PhaseScheduler.Peer.Separate m p) (values : m.scalarRel v w)
    (presentT : t.heap p.location = some oldT) (presentS : s.heap p.location = some oldS)
    (before : Reserved m t s) :
    Reserved m (overwrite t p.location v) (overwrite s p.location w) :=
  ⟨PhaseScheduler.Peer.overwrite_world sep values presentT presentS before.world,
    overwrite_wf before.targetWF presentT, before.size,
    ⟨before.cleanup.separate, overwrite_cell presentT before.cleanup.targetCell,
      overwrite_cell presentS before.cleanup.sourceCell⟩, before.targetTree, before.sourceTree⟩

theorem overwrite_reserved {m : Model} {p : Sparse.Place} {v w oldT oldS : Sparse.Scalar}
    {t s : Sparse.State} (policy : Policy m p) (values : m.scalarRel v w)
    (presentT : t.heap p.location = some oldT) (presentS : s.heap p.location = some oldS)
    (before : Reserved m t s) :
    Reserved m (overwrite t p.location v) (overwrite s p.location w) :=
  overwrite_reserved_separate policy.toSeparate values presentT presentS before

theorem overwrite_phase {m : Model} {p : Sparse.Place} {v w oldT oldS : Sparse.Scalar}
    {t s : Slot} (policy : Policy m p) (values : m.scalarRel v w)
    (presentT : t.2.heap p.location = some oldT) (presentS : s.2.heap p.location = some oldS)
    (phase : Phase m t s) :
    Phase m (t.1, overwrite t.2 p.location v) (s.1, overwrite s.2 p.location w) := by
  cases phase with
  | reserved pending held => exact .reserved pending (overwrite_reserved policy values presentT presentS held)
  | copy held => exact .copy (overwrite_reserved policy values presentT presentS held)
  | deref held => exact .deref (overwrite_reserved policy values presentT presentS held)
  | write held => exact .write (overwrite_reserved policy values presentT presentS held)
  | discard held => exact .discard (PhaseScheduler.Peer.overwrite_active policy.toSeparate values presentT presentS held)
  | later phase => exact .later (PhaseScheduler.Peer.overwrite_phase policy.toSeparate values presentT presentS phase)

theorem framed_loads {m : Model} {t s : Sparse.State} (held : Reserved m t s) :
    Activation.Step m.targetProgram t m.restFT (.inl (afterCopy m true)) t ∧
    Activation.Step m.sourceProgram s m.restFS (.inl (afterCopy m false)) s ∧
    Activation.Step m.targetProgram t (afterCopy m true) (.inl (atStore m true)) t ∧
    Activation.Step m.sourceProgram s (afterCopy m false) (.inl (atStore m false)) s :=
  Activation.cousin_load_steps m.atGT m.atGS held.world.framed held.size held.cleanup

theorem keeps_cousin_store {m : Model} {p : Sparse.Place} {s : Sparse.State}
    (apart : p.location.1 ≠ m.loc.1) (value : Int) :
    Keeps p s (Activation.activatedCousinState s m.loc m.root m.via value) := by
  have different : p.location ≠ m.loc := fun h => apart (congrArg Prod.fst h)
  exact ⟨by simp [Activation.activatedCousinState, overwrite, different],
    by simp [Activation.activatedCousinState, apart]⟩

theorem step_effect {m : Model} (programs : RelatedPrograms m) {t s : Slot} {e : Source.Expr}
    {next : Thread} {t' : Sparse.State} (phase : Phase m t s) (running : t.1 = .inl e)
    (safe : PoolSafe (Activation.Step m.sourceProgram) (runtimePool s))
    (actual : Activation.Step m.targetProgram t.2 e next t') :
    ∃ n peer s', LocalSteps (Activation.Step m.sourceProgram) n s.1 s.2 peer s' ∧
      Phase m (next, t') (peer, s') ∧ (n = 0 → Callee.rank next < Callee.rank t.1) ∧
      ∀ p, Policy m p → Unprotected p t.2 → Unprotected p s.2 → Keeps p t.2 t' ∧ Keeps p s.2 s' := by
  have ready {es : Source.Expr} (eq : s.1 = .inl es) :=
    safe .refl (i := 0) (congrArg some eq)
  cases phase with
  | reserved pending held =>
    cases running
    obtain ⟨n, peer, s', run, world, kept, residual, rank, effect⟩ :=
      Callee.framed_callee_step_effect programs.tables pending held.world (ready rfl) actual
    obtain ⟨wf, cleanup, shapeT, shapeS⟩ := Scheduled.preserve_alias_caller held.targetWF
      (.cons actual .refl) kept held.cleanup held.targetTree held.sourceTree
    have held' : Reserved m t' s' := ⟨world, wf, held.size, cleanup, shapeT, shapeS⟩
    refine ⟨n, peer, s', run, ?_, rank, fun _ policy _ _ => PhaseScheduler.Peer.Reciprocal.keeps_callee policy effect⟩
    cases residual with
    | pending p => exact .reserved p held'
    | resumed _ => exact .copy held'
  | copy held =>
    cases running
    obtain ⟨checkT, checkS, _, _⟩ := framed_loads held
    obtain ⟨_, rfl, rfl⟩ := PhaseScheduler.Steps.activation_step
      (ActivationExpr.copy (cell := m.cell) (rest := m.atGT)) rfl actual checkT
    exact ⟨1, _, _, .cons checkS .refl, .deref held, nofun, fun _ _ _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  | deref held =>
    cases running
    obtain ⟨_, _, checkT, checkS⟩ := framed_loads held
    obtain ⟨_, rfl, rfl⟩ := PhaseScheduler.Steps.activation_step
      (ActivationExpr.deref (cell := m.cell) (rest := m.atGT) [.pointer m.loc m.via]) rfl actual checkT
    exact ⟨1, _, _, .cons checkS .refl, .write held, nofun, fun _ _ _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  | write held =>
    cases running
    obtain ⟨_, _, step⟩ := ready rfl
    obtain ⟨rfl, rfl, checkT, framed, _, owned, cleanup, zero⟩ :=
      Activation.cousin_store_of_step (programT := m.targetProgram) m.atGT m.atGS
        held.world.framed held.targetWF held.cleanup held.targetTree held.sourceTree step
    obtain ⟨rfl, rfl⟩ := Activation.literal_store_deterministic actual checkT
    have writes p (allow : m.allowed p) :=
      Scheduled.preserve_public_store (m := m) (held.world.writes p allow) (programs.otherBlock p allow)
    exact ⟨1, _, _, .cons step .refl, .discard ⟨⟨framed, writes⟩, owned, cleanup, zero, held.size⟩,
      nofun, fun _ policy _ _ => ⟨keeps_cousin_store policy.protectedBlock 0, keeps_cousin_store policy.protectedBlock 10⟩⟩
  | discard held =>
    cases running
    obtain ⟨rfl, rfl⟩ := PhaseScheduler.Steps.let_step_inv actual
    exact ⟨1, _, _, .cons (PhaseScheduler.Steps.let_step _ _) .refl,
      .later (.active (.call programs.argsG) held), nofun, fun _ _ _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  | later phase =>
    obtain ⟨n, peer, s', run, continued, rank, kept⟩ :=
      PhaseScheduler.phase_step_effect programs phase running ready actual
    exact ⟨n, peer, s', run, .later continued, rank, kept⟩

private theorem return_inv {m : Model} {t s : Slot} {v : Source.Result}
    (phase : Phase m t s) (returned : t.1 = .inr v) :
    v = .val [] ∧ s.1 = .inr (.val []) ∧ PostExit m t.2 s.2 := by
  cases phase with
  | later phase => exact PhaseScheduler.return_inv phase returned
  | _ => cases returned

theorem caller {m : Model} (programs : RelatedPrograms m) : Caller m (Phase m) :=
  ⟨PhaseScheduler.Aliases.phase_progress programs, step_effect programs, overwrite_phase, return_inv⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases
