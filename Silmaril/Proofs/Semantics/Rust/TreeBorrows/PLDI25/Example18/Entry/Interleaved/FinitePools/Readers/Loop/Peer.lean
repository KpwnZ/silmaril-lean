module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Frames
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Pool
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Steps

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Readers.Loop
open PhaseScheduler (Model)
open OpenCall (Program overwrite)
open Concurrent (LocalSteps Reducible)

private theorem dispatch_head {program : Program} {p : Sparse.Place} {v : Sparse.Scalar}
    (installed : program "spin" = some (fn p v)) (s : Sparse.State) :
    Source.PrimStep (Allocation.Head program) call s (body p v) s [] := by
  have evaluated : (fn p v).apply (.val []) = body p v := by
    simp [fn, body, call, OpenCall.Function.apply, OpenCall.seq, Callee.store,
      OpenCall.callExpr, Expr.subst, Result.toExpr]
  exact ⟨[], _, _, rfl, evaluated.symm, .entry (.openCall (.pure (.callPS installed)))⟩

theorem dispatch {program : Program} {p : Sparse.Place} {v : Sparse.Scalar}
    (installed : program "spin" = some (fn p v)) (s : Sparse.State) :
    Scheduled.Step program s call (.inl (body p v)) s := by
  obtain ⟨k, a, b, h, j, rule⟩ := dispatch_head installed s
  exact ⟨_, ⟨k, a, b, h, j, Or.inl rule⟩, rfl⟩

theorem dispatch_inv {program : Program} {p : Sparse.Place} {v : Sparse.Scalar}
    {s s' : Sparse.State} {next : Thread}
    (installed : program "spin" = some (fn p v))
    (step : Scheduled.Step program s call next s') :
    next = .inl (body p v) ∧ s' = s := by
  obtain ⟨out, actual, rfl⟩ := step
  have same := Scheduled.primitive_unique (dispatch_head installed s) actual
  cases same
  exact ⟨rfl, rfl⟩

theorem store {program : Program} {p : Sparse.Place} {v : Sparse.Scalar} {s : Sparse.State}
    (permit : PhaseScheduler.Peer.Permit p s) :
    Scheduled.Step program s (body p v) (.inl discard) (overwrite s p.location v) :=
  lift_step (PhaseScheduler.Peer.store_step v call permit)

theorem store_inv {program : Program} {p : Sparse.Place} {v : Sparse.Scalar}
    {s s' : Sparse.State} {next : Thread} (permit : PhaseScheduler.Peer.Permit p s)
    (step : Scheduled.Step program s (body p v) next s') :
    next = .inl discard ∧ s' = overwrite s p.location v :=
  PhaseScheduler.Peer.store_inv permit ((Scheduled.activation_step_iff
    ⟨_, _, PhaseScheduler.Peer.store_step v call permit⟩).mp step)

theorem bind {program : Program} (s : Sparse.State) :
    Scheduled.Step program s discard (.inl call) s :=
  lift_step (PhaseScheduler.Steps.let_step s call)

theorem bind_inv {program : Program} {s s' : Sparse.State} {next : Thread}
    (step : Scheduled.Step program s discard next s') :
    next = .inl call ∧ s' = s :=
  PhaseScheduler.Steps.let_step_inv ((Scheduled.activation_step_iff
    ⟨_, _, PhaseScheduler.Steps.let_step s call⟩).mp step)

private theorem peer_progress {m : Model} {p : Sparse.Place} {v w : Sparse.Scalar}
    {footprint : Footprint} {s : Sparse.State} {e : Source.Expr} {peer : Thread}
    (tables : Tables m p v w) (permit : Permits footprint s)
    (phase : Peers m.scalarRel p v w footprint (.inl e) peer) :
    Reducible (Scheduled.Step m.targetProgram) s e := by
  cases phase with
  | finite script => exact finite_peer.progress permit script
  | call _ => exact ⟨_, _, dispatch tables.target s⟩
  | write member => exact ⟨_, _, store ((permit p member).toPermit)⟩
  | discard _ => exact ⟨_, _, bind s⟩

private theorem peer_step {m : Model} {p : Sparse.Place} {v w : Sparse.Scalar}
    {footprint : Footprint} {t s t' : Sparse.State} {e : Source.Expr} {source next : Thread}
    (tables : Tables m p v w) (phase : Peers m.scalarRel p v w footprint (.inl e) source)
    (permitT : Permits footprint t) (permitS : Permits footprint s)
    (actual : Scheduled.Step m.targetProgram t e next t') :
    ∃ nextS s', LocalSteps (Scheduled.Step m.sourceProgram) 1 source s nextS s' ∧
      Peers m.scalarRel p v w footprint next nextS ∧ PeerEffect m.scalarRel footprint t s t' s' := by
  cases phase with
  | finite script =>
    obtain ⟨nextS, s', run, after, effect⟩ := finite_peer.step script permitT permitS actual
    exact ⟨nextS, s', run, .finite after, effect⟩
  | call member =>
    obtain ⟨rfl, rfl⟩ := dispatch_inv tables.target actual
    exact ⟨_, _, .cons (dispatch tables.source s) .refl, .write member, .idle⟩
  | write member =>
    obtain ⟨rfl, rfl⟩ := store_inv (permitT p member).toPermit actual
    exact ⟨_, _, .cons (store (permitS p member).toPermit) .refl, .discard member, .store member tables.values⟩
  | discard member =>
    obtain ⟨rfl, rfl⟩ := bind_inv actual
    exact ⟨_, _, .cons (bind s) .refl, .call member, .idle⟩

theorem machine {m : Model} {p : Sparse.Place} {v w : Sparse.Scalar} (tables : Tables m p v w) :
    PeerMachine m (Peers m.scalarRel p v w) where
  progress := peer_progress tables
  step := peer_step tables
  returned := by
    intro _ _ _ before
    cases before with
    | finite script => exact finite_peer.returned script

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop
