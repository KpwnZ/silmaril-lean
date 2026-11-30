module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Simulation.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Pool
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Steps

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Simulation

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved
open PhaseScheduler (Model Phase Slot entryT entryS)
open PhaseScheduler.Peer (Policy Related StablePermit StablePools pool)
open OpenCall (overwrite seq)
open Concurrent (PoolStep PoolSteps Reducible)

theorem handoff {m : Model} {p : Sparse.Place} {target source : Example18.Pool}
    (related : PrefixPools m p 0 target source) :
    StablePools m p target source ∧ SourceGrammar m source := by
  cases related with
  | pair preT preS phase script permitT permitS =>
    cases preT
    cases preS
    exact ⟨⟨_, _, _, _, rfl, rfl, phase, script, permitT, permitS⟩,
      fun lookup => Interleaved.reserved_peer_grammar script lookup⟩

private theorem peerStep {m : Model} {p : Sparse.Place} {n : Nat} {t s : Slot}
    {peerS next : Thread} {atFT atFS : Sparse.State} {e : Source.Expr} {state : Sparse.State}
    (policy : Policy m p) (preT : Prefix m.targetProgram m.loc.1 m.cell.location.1 n t (entryT m atFT))
    (preS : Prefix m.sourceProgram m.loc.1 m.cell.location.1 n s (entryS m atFS))
    (phase : Phase m (entryT m atFT) (entryS m atFS)) (script : Related m.scalarRel p (.inl e) peerS)
    (permitT : StablePermit p t.2) (permitS : StablePermit p s.2)
    (actual : Scheduled.Step m.targetProgram t.2 e next state) :
    ∃ peerS' s', PoolStep (Scheduled.Step m.sourceProgram) (pool s peerS) 1 (pool (s.1, s') peerS') ∧
      PrefixPools m p n (pool (t.1, state) next) (pool (s.1, s') peerS') := by
  have ready := PhaseScheduler.Peer.progress (program := m.targetProgram) permitT.toPermit script
  have edge := (Scheduled.activation_step_iff ready).mp actual
  cases script with
  | @write v w _ restS values body =>
    obtain ⟨rfl, rfl⟩ := PhaseScheduler.Peer.store_inv permitT.toPermit edge
    obtain ⟨_, byteT⟩ := permitT.allocated
    obtain ⟨_, byteS⟩ := permitS.allocated
    obtain ⟨preT', keptT⟩ := Interleaved.transport (v := v)
      policy.protectedBlock policy.pointerBlock byteT preT
    obtain ⟨preS', keptS⟩ := Interleaved.transport (v := w)
      policy.protectedBlock policy.pointerBlock byteS preS
    have phase' := PhaseScheduler.Peer.overwrite_phase policy.toSeparate values
      (keptT.heap.trans byteT) (keptS.heap.trans byteS) phase
    have sourceEdge := PhaseScheduler.Peer.store_step (program := m.sourceProgram) w restS permitS.toPermit
    refine ⟨_, overwrite s.2 p.location w, .run rfl ((Scheduled.activation_step_iff ⟨_, _, sourceEdge⟩).mpr sourceEdge),
      .pair preT' preS' phase' (.bind body) ?_ ?_⟩
    · exact { permitT with allocated := ⟨v, by simp [overwrite]⟩ }
    · exact { permitS with allocated := ⟨w, by simp [overwrite]⟩ }
  | @bind _ restS body =>
    obtain ⟨rfl, rfl⟩ := PhaseScheduler.Steps.let_step_inv edge
    have sourceEdge := PhaseScheduler.Steps.let_step (program := m.sourceProgram) s.2 restS
    refine ⟨_, s.2, .run rfl ((Scheduled.activation_step_iff ⟨_, _, sourceEdge⟩).mpr sourceEdge),
      .pair preT preS phase ?_ permitT permitS⟩
    cases body with
    | done => exact .done
    | write values rest => exact .write values rest

/-- Invert the actual selected step. A caller step consumes both certified
heads, while the peer store or poison let keeps the same remaining count. -/
theorem prefix_step {m : Model} {p : Sparse.Place} {n i : Nat} {target source target' : Example18.Pool}
    (policy : Policy m p) (paired : PrefixPools m p (n + 1) target source)
    (step : PoolStep (Scheduled.Step m.targetProgram) target i target') :
    ∃ source', PoolStep (Scheduled.Step m.sourceProgram) source i source' ∧
      PrefixPools m p (if i = 0 then n else n + 1) target' source' := by
  cases paired with
  | @pair t s _ _ peerT peerS preT preS phase script permitT permitS =>
    cases step with
    | @run e next state lookup actual =>
      cases i with
      | zero =>
        have running : t.1 = .inl e := Option.some.inj lookup
        obtain ⟨preT', _, permitT'⟩ := Interleaved.advance
          policy.protectedBlock policy.pointerBlock permitT preT running actual
        cases preS with
        | advance checked tail =>
          obtain ⟨_, _, permitS'⟩ := Interleaved.advance policy.protectedBlock policy.pointerBlock
            permitS (.advance checked tail) rfl (Pool.edge checked)
          exact ⟨_, .run rfl (Pool.edge checked), .pair preT' tail phase script permitT' permitS'⟩
      | succ i =>
        cases i with
        | zero =>
          have running : peerT = .inl e := Option.some.inj lookup
          subst peerT
          obtain ⟨_, _, matched, after⟩ := peerStep policy preT preS phase script permitT permitS actual
          exact ⟨_, matched, after⟩
        | succ i => simp [pool] at lookup

theorem prefix_progress {m : Model} {p : Sparse.Place} {n i : Nat} {e : Source.Expr}
    {target source : Example18.Pool} (paired : PrefixPools m p (n + 1) target source)
    (lookup : target.threads[i]? = some (.inl e)) : Reducible (Scheduled.Step m.targetProgram) target.state e := by
  cases paired with
  | @pair t _ _ _ peerT _ preT _ _ script permitT _ =>
    cases i with
    | zero =>
      have running : t.1 = .inl e := Option.some.inj lookup
      cases preT with
      | advance checked _ =>
        cases running
        exact ⟨_, _, Pool.edge checked⟩
    | succ i =>
      cases i with
      | zero =>
        have running : peerT = .inl e := Option.some.inj lookup
        subst peerT
        have ready := PhaseScheduler.Peer.progress (program := m.targetProgram) permitT.toPermit script
        obtain ⟨_, _, edge⟩ := ready
        exact ⟨_, _, (Scheduled.activation_step_iff ⟨_, _, edge⟩).mpr edge⟩
      | succ i => simp [pool] at lookup

theorem prefix_return {m : Model} {p : Sparse.Place} {n i : Nat} {v : Source.Result}
    {target source : Example18.Pool} (paired : PrefixPools m p (n + 1) target source)
    (lookup : target.threads[i]? = some (.inr v)) :
    i = 1 ∧ v = .val [] ∧ source.threads[i]? = some (.inr (.val [])) := by
  cases paired with
  | @pair t _ _ _ peerT _ preT _ _ script _ _ =>
    cases i with
    | zero =>
      cases preT
      cases lookup
    | succ i =>
      cases i with
      | zero =>
        have done : peerT = .inr v := Option.some.inj lookup
        subst peerT
        cases script
        exact ⟨rfl, rfl, rfl⟩
      | succ i => simp [pool] at lookup

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Simulation
