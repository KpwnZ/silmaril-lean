module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Simulation.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Physical.Simulation.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Simulation.Prefix
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Adequacy

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Simulation

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved
open PhaseScheduler (Model RelatedPrograms)
open PhaseScheduler.Peer (Policy StablePools pool)
open PhaseScheduler.Peer.Adapter (physicalRank Observes PoolSimulation)
open Concurrent (PoolStep PoolSteps PoolSafe Reducible)

theorem safe_handoff {m : Model} {p : Sparse.Place} {initial target source : Example18.Pool}
    {schedule : List Nat} (programs : RelatedPrograms m)
    (paired : PrefixPools m p 0 target source)
    (reached : PoolSteps (Scheduled.Step m.sourceProgram) initial schedule source)
    (safe : PoolSafe (Scheduled.Step m.sourceProgram) initial) :
    StablePools m p target source ∧ SourceGrammar m source ∧
      PoolSafe (Activation.Step m.sourceProgram) source := by
  obtain ⟨stable, grammar⟩ := handoff paired
  exact ⟨stable, grammar, Interleaved.source_handoff_safe programs reached grammar safe⟩

private theorem activation_safe {m : Model} {source : Example18.Pool}
    (programs : RelatedPrograms m) (grammar : SourceGrammar m source)
    (safe : PoolSafe (Scheduled.Step m.sourceProgram) source) :
    PoolSafe (Activation.Step m.sourceProgram) source :=
  Interleaved.source_handoff_safe programs .refl grammar safe

theorem physical_length {m : Model} {p : Sparse.Place} {target source : Example18.Pool}
    (related : RelatedPhysical m p target source) : target.threads.length = source.threads.length := by
  rcases related with ⟨_, paired⟩ | ⟨stable, _⟩
  · cases paired
    rfl
  · obtain ⟨_, _, _, _, rfl, rfl, _⟩ := stable
    rfl

theorem physical_progress {m : Model} {p : Sparse.Place} {target source : Example18.Pool}
    {i : Nat} {e : Source.Expr} (programs : RelatedPrograms m) (policy : Policy m p)
    (related : RelatedPhysical m p target source)
    (safe : PoolSafe (Scheduled.Step m.sourceProgram) source)
    (lookup : target.threads[i]? = some (.inl e)) : Reducible (Scheduled.Step m.targetProgram) target.state e := by
  rcases related with ⟨_, paired⟩ | ⟨stable, grammar⟩
  · exact prefix_progress paired lookup
  · let adapter := PhaseScheduler.Peer.Adapter.simulation m p programs policy
    have ready := adapter.progress stable (activation_safe programs grammar safe) lookup
    obtain ⟨_, _, step⟩ := ready
    exact ⟨_, _, (Scheduled.activation_step_iff ⟨_, _, step⟩).mpr step⟩

private theorem activation_step {m : Model} {p : Sparse.Place} {target source next : Example18.Pool}
    {i : Nat} (programs : RelatedPrograms m) (policy : Policy m p)
    (stable : StablePools m p target source)
    (safe : PoolSafe (Activation.Step m.sourceProgram) source)
    (step : PoolStep (Scheduled.Step m.targetProgram) target i next) :
    PoolStep (Activation.Step m.targetProgram) target i next := by
  cases step with
  | run lookup edge =>
    have ready := (PhaseScheduler.Peer.Adapter.simulation m p programs policy).progress stable safe lookup
    exact .run lookup ((Scheduled.activation_step_iff ready).mp edge)

theorem physical_step {m : Model} {p : Sparse.Place} {target source next : Example18.Pool}
    {i : Nat} (programs : RelatedPrograms m) (policy : Policy m p)
    (related : RelatedPhysical m p target source) (safe : PoolSafe (Scheduled.Step m.sourceProgram) source)
    (step : PoolStep (Scheduled.Step m.targetProgram) target i next) :
    ∃ n last, PoolSteps (Scheduled.Step m.sourceProgram) source (List.replicate n i) last ∧
      RelatedPhysical m p next last ∧ ∀ j, j ∉ List.replicate n i →
        physicalRank next j ≤ physicalRank target j ∧ (j = i → physicalRank next j < physicalRank target j) := by
  rcases related with ⟨k, paired⟩ | ⟨stable, grammar⟩
  · obtain ⟨last, sourceStep, after⟩ := prefix_step policy paired step
    have relatedAfter : RelatedPhysical m p next last := by
      split at after
      · cases k with
        | zero => exact .inr (handoff after)
        | succ k => exact .inl ⟨k, after⟩
      · exact .inl ⟨k, after⟩
    refine ⟨1, last, .cons sourceStep .refl, relatedAfter, ?_⟩
    intro j omitted
    have apart : i ≠ j := by simpa [eq_comm] using omitted
    refine ⟨?_, fun same => (apart same.symm).elim⟩
    cases step with
    | run =>
      change ((target.threads.set i _)[j]?.map Callee.rank).getD 0 ≤ (target.threads[j]?.map Callee.rank).getD 0
      rw [List.getElem?_set_ne apart]
      exact Nat.le_refl _
  · have ready : PoolSafe (Activation.Step m.sourceProgram) source := activation_safe programs grammar safe
    let adapter := PhaseScheduler.Peer.Adapter.simulation m p programs policy
    obtain ⟨n, last, matched, stable', ranks⟩ :=
      adapter.matchStep stable ready (activation_step programs policy stable ready step)
    have lifted := Scheduled.Adequacy.lift_run matched
    have grammar' : SourceGrammar m last := (Interleaved.transport_suffix programs grammar lifted).2
    exact ⟨n, last, lifted, .inr ⟨stable', grammar'⟩, ranks⟩

theorem physical_observes {m : Model} {p : Sparse.Place} {target source : Example18.Pool}
    {i : Nat} {v w : Source.Result} (programs : RelatedPrograms m) (policy : Policy m p)
    (related : RelatedPhysical m p target source) (safe : PoolSafe (Scheduled.Step m.sourceProgram) source)
    (lookupT : target.threads[i]? = some (.inr v)) (lookupS : source.threads[i]? = some (.inr w)) :
    Observes m i target v source w := by
  rcases related with ⟨_, paired⟩ | ⟨stable, grammar⟩
  · obtain ⟨rfl, rfl, found⟩ := prefix_return paired lookupT
    rw [found] at lookupS
    cases lookupS
    exact ⟨rfl, rfl, fun impossible => (Nat.noConfusion impossible)⟩
  · exact (PhaseScheduler.Peer.Adapter.simulation m p programs policy).observeResult stable
      (activation_safe programs grammar safe) lookupT lookupS

theorem physical_sync {m : Model} {p : Sparse.Place} {target source : Example18.Pool}
    {i : Nat} {v : Source.Result} {e : Source.Expr} (programs : RelatedPrograms m) (policy : Policy m p)
    (related : RelatedPhysical m p target source)
    (lookupT : target.threads[i]? = some (.inr v)) (lookupS : source.threads[i]? = some (.inl e)) :
    False := by
  rcases related with ⟨_, paired⟩ | ⟨stable, _⟩
  · obtain ⟨_, _, found⟩ := prefix_return paired lookupT
    rw [found] at lookupS
    cases lookupS
  · exact PhaseScheduler.Peer.Adapter.synchronous_returns programs policy stable lookupT lookupS

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Simulation
