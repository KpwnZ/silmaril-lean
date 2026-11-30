module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Phase
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.ReadStep
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.State
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Steps

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18 hiding Step
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools (Caller)
open Example18.Entry.Interleaved.FinitePools.Readers
open PhaseScheduler (Model Slot ActivationExpr PostExit runtimePool)
open PhaseScheduler.Aliases (afterStore atStore)
open PhaseScheduler.Peer (Policy Keeps Unprotected)
open OpenCall (seq overwrite)
open Concurrent (LocalSteps Reducible PoolSafe)

variable {f g : Source.Expr → Source.Expr → Prop} {sitesF sitesG : Sparse.Place → Prop}

private theorem activation_store {m : Model} {t s : Sparse.State}
    (programs : CallSteps m f g sitesF sitesG) (held : ReservedReadersUsing m sitesF sitesG t s)
    (ready : Reducible (Activation.Step m.sourceProgram) s (atStore m false)) :
    let target := Activation.activatedCousinState t m.loc m.root m.via 0
    let source := Activation.activatedCousinState s m.loc m.root m.via 10
    Activation.Step m.targetProgram t (atStore m true) (.inl (afterStore m true)) target ∧
    Activation.Step m.sourceProgram s (atStore m false) (.inl (afterStore m false)) source ∧
    ActiveReaderUsing m sitesG target source := by
  obtain ⟨_, _, actual⟩ := ready
  obtain ⟨rfl, rfl, stepT, framed, _, owned, cleanup, zero⟩ :=
    Activation.cousin_store_of_step (programT := m.targetProgram) m.atGT m.atGS
      held.held.world.framed held.held.targetWF held.held.cleanup held.held.targetTree held.held.sourceTree actual
  have writes p (allowed : m.allowed p) :=
    Scheduled.preserve_public_store (m := m) (held.held.world.writes p allowed) (programs.otherBlock p allowed)
  exact ⟨stepT, actual, ⟨⟨⟨framed, writes⟩, owned, cleanup, zero, held.held.size⟩,
    fun p hp => ⟨Scheduled.preserve_public_store (m := m) (held.g p hp).store (held.g p hp).separate,
      (held.g p hp).separate⟩⟩⟩

private theorem progress {m : Model} {t s : Slot} {e : Source.Expr}
    (programs : CallSteps m f g sitesF sitesG) (phase : PhaseUsing m f g sitesF sitesG t s) (running : t.1 = .inl e)
    (safe : PoolSafe (Activation.Step m.sourceProgram) (runtimePool s)) :
    Reducible (Activation.Step m.targetProgram) t.2 e := by
  cases phase with
  | f pending held =>
    cases running
    obtain ⟨_, _, step, _⟩ := programs.nextF held pending
    exact ⟨_, _, step⟩
  | copy held =>
    cases running
    exact ⟨_, _, (Aliases.framed_loads held.held).1⟩
  | deref held =>
    cases running
    exact ⟨_, _, (Aliases.framed_loads held.held).2.2.1⟩
  | write held =>
    cases running
    have ready := safe .refl (i := 0) rfl
    exact ⟨_, _, (activation_store programs held ready).1⟩
  | discard =>
    cases running
    exact ⟨_, _, PhaseScheduler.Steps.let_step _ _⟩
  | g pending held =>
    cases running
    obtain ⟨_, _, step, _⟩ := programs.nextG held pending
    exact ⟨_, _, step⟩
  | cleanup phase => exact PhaseScheduler.cleanup_progress programs.zero phase running

private theorem match_step {m : Model} {t s : Slot} {e : Source.Expr}
    {next : Thread} {t' : Sparse.State}
    (programs : CallSteps m f g sitesF sitesG) (phase : PhaseUsing m f g sitesF sitesG t s) (running : t.1 = .inl e)
    (safe : PoolSafe (Activation.Step m.sourceProgram) (runtimePool s))
    (actual : Activation.Step m.targetProgram t.2 e next t') :
    ∃ n peer s', LocalSteps (Activation.Step m.sourceProgram) n s.1 s.2 peer s' ∧
      PhaseUsing m f g sitesF sitesG (next, t') (peer, s') ∧ (n = 0 → Callee.rank next < Callee.rank t.1) ∧
      ∀ p, Policy m p → Unprotected p t.2 → Unprotected p s.2 → Keeps p t.2 t' ∧ Keeps p s.2 s' := by
  cases phase with
  | f pending held =>
    cases running
    obtain ⟨_, _, _, unique, source, after⟩ := programs.nextF held pending
    obtain ⟨rfl, rfl⟩ := unique actual
    refine ⟨1, _, _, .cons source .refl, ?_, nofun, fun _ _ _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
    cases after with
    | same next => exact .f next held
    | done => exact .copy held
  | copy held =>
    cases running
    obtain ⟨checkT, checkS, _, _⟩ := Aliases.framed_loads held.held
    obtain ⟨_, rfl, rfl⟩ := PhaseScheduler.Steps.activation_step
      (ActivationExpr.copy (cell := m.cell) (rest := m.atGT)) rfl actual checkT
    exact ⟨1, _, _, .cons checkS .refl, .deref held, nofun, fun _ _ _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  | deref held =>
    cases running
    obtain ⟨_, _, checkT, checkS⟩ := Aliases.framed_loads held.held
    obtain ⟨_, rfl, rfl⟩ := PhaseScheduler.Steps.activation_step
      (ActivationExpr.deref (cell := m.cell) (rest := m.atGT) [.pointer m.loc m.via]) rfl actual checkT
    exact ⟨1, _, _, .cons checkS .refl, .write held, nofun, fun _ _ _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  | write held =>
    cases running
    obtain ⟨checkT, source, active⟩ := activation_store programs held (safe .refl (i := 0) rfl)
    obtain ⟨rfl, rfl⟩ := Activation.literal_store_deterministic actual checkT
    exact ⟨1, _, _, .cons source .refl, .discard active, nofun,
      fun _ policy _ _ => ⟨Aliases.keeps_cousin_store policy.protectedBlock 0,
        Aliases.keeps_cousin_store policy.protectedBlock 10⟩⟩
  | discard held =>
    cases running
    obtain ⟨rfl, rfl⟩ := PhaseScheduler.Steps.let_step_inv actual
    exact ⟨1, _, _, .cons (PhaseScheduler.Steps.let_step _ _) .refl, .g programs.dispatchG held,
      nofun, fun _ _ _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  | g pending held =>
    cases running
    obtain ⟨_, _, _, unique, source, after⟩ := programs.nextG held pending
    obtain ⟨rfl, rfl⟩ := unique actual
    refine ⟨1, _, _, .cons source .refl, ?_, nofun, fun _ _ _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
    cases after with
    | same next => exact .g next held
    | done => exact .cleanup (.cleanup held.held)
  | cleanup phase =>
    obtain ⟨n, peer, source, run, after, rank, keeps⟩ :=
      PhaseScheduler.cleanup_step_effect programs.zero phase running actual
    exact ⟨n, peer, source, run, .cleanup after, rank, keeps⟩

theorem overwrite_phase {m : Model} {p : Sparse.Place} {t s : Slot}
    {v w oldT oldS : Sparse.Scalar}
    (policy : Policy m p) (values : m.scalarRel v w)
    (allocatedT : t.2.heap p.location = some oldT) (allocatedS : s.2.heap p.location = some oldS)
    (phase : PhaseUsing m f g sitesF sitesG t s) :
    PhaseUsing m f g sitesF sitesG (t.1, overwrite t.2 p.location v) (s.1, overwrite s.2 p.location w) := by
  have reserved {t s : Sparse.State} {ot os : Sparse.Scalar}
      (atT : t.heap p.location = some ot) (atS : s.heap p.location = some os)
      (held : ReservedReadersUsing m sitesF sitesG t s) :
      ReservedReadersUsing m sitesF sitesG (overwrite t p.location v) (overwrite s p.location w) :=
    ⟨Aliases.overwrite_reserved policy values atT atS held.held,
      fun q hq => overwrite_read atT atS (held.f q hq), fun q hq => overwrite_read atT atS (held.g q hq)⟩
  have active {t s : Sparse.State} {ot os : Sparse.Scalar}
      (atT : t.heap p.location = some ot) (atS : s.heap p.location = some os)
      (held : ActiveReaderUsing m sitesG t s) :
      ActiveReaderUsing m sitesG (overwrite t p.location v) (overwrite s p.location w) :=
    ⟨PhaseScheduler.Peer.overwrite_active policy.toSeparate values atT atS held.held,
      fun q hq => overwrite_read atT atS (held.g q hq)⟩
  cases phase with
  | f pending held => exact .f pending (reserved allocatedT allocatedS held)
  | copy held => exact .copy (reserved allocatedT allocatedS held)
  | deref held => exact .deref (reserved allocatedT allocatedS held)
  | write held => exact .write (reserved allocatedT allocatedS held)
  | discard held => exact .discard (active allocatedT allocatedS held)
  | g pending held => exact .g pending (active allocatedT allocatedS held)
  | cleanup phase =>
    exact .cleanup (PhaseScheduler.Peer.overwrite_cleanup policy.toSeparate values allocatedT allocatedS phase)

private theorem returned {m : Model} {t s : Slot} {v : Source.Result}
    (phase : PhaseUsing m f g sitesF sitesG t s) (hasReturned : t.1 = .inr v) :
    v = .val [] ∧ s.1 = .inr (.val []) ∧ PostExit m t.2 s.2 := by
  cases phase with
  | cleanup phase =>
    cases phase with
    | returned post =>
      cases hasReturned
      exact ⟨rfl, rfl, post⟩
    | _ => cases hasReturned
  | _ => cases hasReturned

theorem callerUsing {m : Model} (programs : CallSteps m f g sitesF sitesG) :
    Caller m (PhaseUsing m f g sitesF sitesG) :=
  ⟨progress programs, match_step programs, overwrite_phase, returned⟩

theorem caller {m : Model} {pF pG : Sparse.Place} (programs : Programs m pF pG) :
    Caller m (Phase m pF pG) := by
  apply callerUsing
  refine ⟨programs.otherBlock, programs.zero, .dispatch, ?_, ?_⟩
  · intro _ _ _ _ held pending
    exact reader_next (Or.inl rfl) programs.target.installedF programs.source.installedF
      (Scheduled.Read.after_f_code _ _ _ true) (Scheduled.Read.after_f_code _ _ _ false)
      rfl rfl held.held.world.framed.related (held.f pF rfl) pending
  · intro _ _ _ _ held pending
    exact reader_next (Or.inr rfl) programs.target.installedG programs.source.installedG
      (Scheduled.Read.after_g_code _ _ true) (Scheduled.Read.after_g_code _ _ false)
      rfl rfl held.held.world.framed.related (held.g pG rfl) pending

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers
