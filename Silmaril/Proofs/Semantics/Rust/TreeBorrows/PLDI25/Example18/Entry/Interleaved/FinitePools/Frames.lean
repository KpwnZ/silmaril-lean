module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Access

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools
open PhaseScheduler (Model)
open PhaseScheduler.Peer (Keeps StablePermit)
open PhaseScheduler.Peer.Reciprocal (preserve)
open OpenCall (overwrite)
open Concurrent (PoolStep Reducible)

theorem lift_step {program : OpenCall.Program} {s s' : Sparse.State}
    {e : Source.Expr} {next : Thread} (step : Activation.Step program s e next s') :
    Scheduled.Step program s e next s' :=
  (Scheduled.activation_step_iff ⟨_, _, step⟩).mpr step

theorem lookup_peer {r : OpenCall.ScalarRel} {places : List Sparse.Place} {t s : Example18.Pool}
    {j : Nat} {thread : Thread} (frames : Frames r places t s)
    (lookup : t.threads[j + 1]? = some thread) :
    ∃ p, places[j]? = some p := by
  have bound := (List.getElem?_eq_some_iff.mp lookup).choose
  rw [frames.targetLength] at bound
  exact ⟨_, List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩⟩

theorem replace_selected {pool : Example18.Pool} {i : Nat} {old next : Thread} {state : Sparse.State}
    (found : pool.threads[i]? = some old) :
    (pool.replace i next state).threads[i]? = some next :=
  List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).choose

theorem replace_other {pool : Example18.Pool} {i j : Nat} {next : Thread} {state : Sparse.State}
    (apart : j ≠ i) : (pool.replace i next state).threads[j]? = pool.threads[j]? :=
  List.getElem?_set_ne apart.symm

theorem update_frames {r : OpenCall.ScalarRel} {places : List Sparse.Place} {t s : Example18.Pool}
    {i : Nat} {nextT nextS : Thread} {stateT stateS : Sparse.State}
    (frames : Frames r places t s)
    (keep : ∀ {j : Nat} {p : Sparse.Place}, places[j]? = some p → j + 1 ≠ i →
      Keeps p t.state stateT ∧ Keeps p s.state stateS)
    (selected : ∀ {j : Nat} {p : Sparse.Place}, places[j]? = some p → j + 1 = i →
      PhaseScheduler.Peer.Related r p nextT nextS ∧
      StablePermit p stateT ∧ StablePermit p stateS) :
    Frames r places (t.replace i nextT stateT) (s.replace i nextS stateS) ∧
      KeepsOthers places i t s (t.replace i nextT stateT) (s.replace i nextS stateS) := by
  refine ⟨⟨by simpa [Concurrent.Pool.replace] using frames.targetLength,
    by simpa [Concurrent.Pool.replace] using frames.sourceLength, ?_⟩,
    fun _ different => ⟨replace_other different, replace_other different⟩, keep⟩
  intro j p found
  obtain ⟨pt, ps, lookupT, lookupS, script, permitT, permitS⟩ := frames.atPeer found
  by_cases same : j + 1 = i
  · subst i
    exact ⟨nextT, nextS, replace_selected lookupT, replace_selected lookupS, selected found rfl⟩
  · obtain ⟨kt, ks⟩ := keep found same
    exact ⟨pt, ps, (replace_other same).trans lookupT, (replace_other same).trans lookupS,
      script, preserve kt permitT, preserve ks permitS⟩

theorem effect_own {r : OpenCall.ScalarRel} {p : Sparse.Place} {t s t' s' : Sparse.State}
    (effect : PeerEffect r p t s t' s') (permitT : StablePermit p t) (permitS : StablePermit p s) :
    StablePermit p t' ∧ StablePermit p s' := by
  cases effect with
  | idle => exact ⟨permitT, permitS⟩
  | @store v w _ =>
    exact ⟨{ permitT with allocated := ⟨v, by simp [overwrite]⟩ },
      { permitS with allocated := ⟨w, by simp [overwrite]⟩ }⟩

theorem effect_other {r : OpenCall.ScalarRel} {p q : Sparse.Place} {t s t' s' : Sparse.State}
    (effect : PeerEffect r p t s t' s') (apart : q.location.1 ≠ p.location.1) :
    Keeps q t t' ∧ Keeps q s s' := by
  cases effect with
  | idle => exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  | store =>
    have ne : q.location ≠ p.location := fun same => apart (congrArg Prod.fst same)
    exact ⟨⟨by simp [overwrite, ne], rfl⟩, ⟨by simp [overwrite, ne], rfl⟩⟩

theorem peer_progress {program : OpenCall.Program} {r : OpenCall.ScalarRel} {p : Sparse.Place}
    {s : Sparse.State} {e : Source.Expr} {peer : Thread} (permit : StablePermit p s)
    (script : PhaseScheduler.Peer.Related r p (.inl e) peer) :
    Reducible (Scheduled.Step program) s e := by
  obtain ⟨_, _, step⟩ := PhaseScheduler.Peer.progress (program := program) permit.toPermit script
  exact ⟨_, _, lift_step step⟩

theorem peer_step {m : Model} {p : Sparse.Place} {t s t' : Sparse.State}
    {e : Source.Expr} {source next : Thread} (script : PhaseScheduler.Peer.Related m.scalarRel p (.inl e) source)
    (permitT : StablePermit p t) (permitS : StablePermit p s)
    (step : Scheduled.Step m.targetProgram t e next t') :
    ∃ nextS s', Concurrent.LocalSteps (Scheduled.Step m.sourceProgram) 1 source s nextS s' ∧
      PhaseScheduler.Peer.Related m.scalarRel p next nextS ∧ PeerEffect m.scalarRel p t s t' s' := by
  have ready := PhaseScheduler.Peer.progress (program := m.targetProgram) permitT.toPermit script
  have actual := (Scheduled.activation_step_iff ready).mp step
  cases script with
  | @write v w _ restS values rest =>
    obtain ⟨rfl, rfl⟩ := PhaseScheduler.Peer.store_inv permitT.toPermit actual
    exact ⟨_, _, .cons (lift_step (PhaseScheduler.Peer.store_step w restS permitS.toPermit)) .refl,
      .bind rest, .store values⟩
  | @bind _ restS rest =>
    obtain ⟨rfl, rfl⟩ := PhaseScheduler.Steps.let_step_inv actual
    refine ⟨_, _, .cons (lift_step (PhaseScheduler.Steps.let_step s restS)) .refl, ?_, .idle⟩
    cases rest with
    | done => exact .done
    | write values tail => exact .write values tail

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools
