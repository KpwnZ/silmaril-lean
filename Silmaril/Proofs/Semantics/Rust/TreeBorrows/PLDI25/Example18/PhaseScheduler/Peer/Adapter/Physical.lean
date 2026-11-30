module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Physical.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Physical

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter

theorem length {m : Model} {p : Sparse.Place} {target source : Pool}
    (related : StablePools m p target source) :
    target.threads.length = source.threads.length := by
  obtain ⟨_, _, _, _, rfl, rfl, _⟩ := related
  rfl

private theorem unselected_rank {program : OpenCall.Program} {target next : Pool} {i j : Nat}
    (step : Concurrent.PoolStep (Activation.Step program) target i next) (other : j ≠ i) :
    physicalRank next j = physicalRank target j := by
  cases step
  simp [physicalRank, Concurrent.Pool.replace, Ne.symm other]

private theorem selected_rank {m : Model} {p : Sparse.Place} {target source next : Pool} {i : Nat}
    (related : StablePools m p target source)
    (step : Concurrent.PoolStep (Activation.Step m.targetProgram) target i next)
    (total : (next.threads.map Callee.rank).sum < (target.threads.map Callee.rank).sum) :
    physicalRank next i < physicalRank target i := by
  obtain ⟨_, _, _, _, rfl, rfl, _⟩ := related
  cases step with
  | run lookup _ =>
    cases i with
    | zero =>
      simp [physicalRank, pool, Concurrent.Pool.replace] at total ⊢
      omega
    | succ i =>
      cases i with
      | zero =>
        simp [physicalRank, pool, Concurrent.Pool.replace] at total ⊢
        omega
      | succ i => simp [pool] at lookup

theorem matchStep {m : Model} {p : Sparse.Place} {target source next : Pool} {i : Nat}
    (programs : RelatedPrograms m) (policy : Policy m p) (related : StablePools m p target source)
    (safe : Concurrent.PoolSafe (Activation.Step m.sourceProgram) source)
    (step : Concurrent.PoolStep (Activation.Step m.targetProgram) target i next) :
    ∃ n last, Concurrent.PoolSteps (Activation.Step m.sourceProgram) source (List.replicate n i) last ∧
      StablePools m p next last ∧
      ∀ j, j ∉ List.replicate n i →
        physicalRank next j ≤ physicalRank target j ∧
        (j = i → physicalRank next j < physicalRank target j) := by
  obtain ⟨n, last, run, after, rank, _⟩ := Reciprocal.match_pool_step programs policy related safe step
  refine ⟨n, last, run, after, ?_⟩
  intro j omitted
  by_cases selected : j = i
  · subst j
    have zero : n = 0 := by simpa using omitted
    have strict := selected_rank related step (rank zero)
    exact ⟨Nat.le_of_lt strict, fun _ => strict⟩
  · exact ⟨Nat.le_of_eq (unselected_rank step selected), fun same => (selected same).elim⟩

theorem returns {m : Model} {p : Sparse.Place} {target source : Pool} {i : Nat} {v : Source.Result}
    (related : StablePools m p target source) (lookup : target.threads[i]? = some (.inr v)) :
    ∃ w, source.threads[i]? = some (.inr w) ∧ Observes m i target v source w := by
  obtain ⟨t, s, peerT, peerS, rfl, rfl, phase, scripts, _, _⟩ := related
  cases i with
  | zero =>
    obtain ⟨empty, returned, post⟩ := return_inv phase (Option.some.inj lookup)
    exact ⟨.val [], congrArg some returned, empty, rfl, fun _ => post⟩
  | succ i =>
    cases i with
    | zero =>
      have same : peerT = .inr v := Option.some.inj lookup
      subst peerT
      cases scripts
      exact ⟨.val [], rfl, rfl, rfl, nofun⟩
    | succ i => simp [pool] at lookup

theorem observeResult {m : Model} {p : Sparse.Place} {target source : Pool} {i : Nat}
    {v w : Source.Result} (related : StablePools m p target source)
    (lookupT : target.threads[i]? = some (.inr v)) (lookupS : source.threads[i]? = some (.inr w)) :
    Observes m i target v source w := by
  obtain ⟨_, sameSlot, observed⟩ := returns related lookupT
  rw [lookupS] at sameSlot
  cases sameSlot
  exact observed

theorem noFinish {m : Model} {p : Sparse.Place} {target source : Pool} {i : Nat}
    {v : Source.Result} {e : Source.Expr} (related : StablePools m p target source)
    (lookupT : target.threads[i]? = some (.inr v)) (lookupS : source.threads[i]? = some (.inl e)) :
    False := by
  obtain ⟨_, returned, _⟩ := returns related lookupT
  rw [lookupS] at returned
  cases returned

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Physical
