module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Scheduler.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter

open Concurrent

/-- Keep the order of target selections, matching each by zero or more
consecutive source selections of the same index. -/
inductive MatchesSchedule : List Nat → List Nat → Prop where
  | nil : MatchesSchedule [] []
  | cons {i : Nat} {target source : List Nat} (n : Nat) :
      MatchesSchedule target source →
      MatchesSchedule (i :: target) (List.replicate n i ++ source)

/-- The pool-level premises used by the fixed-pool scheduler after a
selected-step match. The relation may see both thread lists and both
physical states. Return observations may depend on the final pools. -/
structure PoolSimulation {Expr Value State : Type} (targetStep sourceStep : Step Expr Value State)
    (observe : Nat → Pool Expr Value State → Value → Pool Expr Value State → Value → Prop) where
  related : Pool Expr Value State → Pool Expr Value State → Prop
  rank : Pool Expr Value State → Pool Expr Value State → Nat → Nat
  length : ∀ {target source}, related target source → target.threads.length = source.threads.length
  progress : ∀ {target source : Pool Expr Value State} {i : Nat} {e : Expr}, related target source → PoolSafe sourceStep source →
    target.threads[i]? = some (.inl e) → Reducible targetStep target.state e
  matchStep : ∀ {target source next : Pool Expr Value State} {i : Nat}, related target source → PoolSafe sourceStep source →
    PoolStep targetStep target i next →
    ∃ n last, PoolSteps sourceStep source (List.replicate n i) last ∧ related next last ∧
      ∀ j, j ∉ List.replicate n i →
        rank next last j ≤ rank target source j ∧ (j = i → rank next last j < rank target source j)
  observeResult : ∀ {target source : Pool Expr Value State} {i : Nat} {v w : Value}, related target source → PoolSafe sourceStep source →
    target.threads[i]? = some (.inr v) → source.threads[i]? = some (.inr w) →
    observe i target v source w
  finish : ∀ {target source : Pool Expr Value State} {i : Nat} {v : Value} {e : Expr}, related target source → PoolSafe sourceStep source →
    target.threads[i]? = some (.inr v) → source.threads[i]? = some (.inl e) →
    ∃ n last w, n ≠ 0 ∧ PoolSteps sourceStep source (List.replicate n i) last ∧
      related target last ∧ last.threads[i]? = some (.inr w)

/-- Concatenate a contiguous interval of a scheduler's rounds. -/
@[expose] def roundSchedule (schedule : Nat → List Nat) (start : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => schedule start ++ roundSchedule schedule (start + 1) n

/-- Every returned target slot already has a returned source slot.
This excludes the additional source-only completion allowed by #6249. -/
@[expose] def PoolSimulation.SynchronousReturns {Expr Value State : Type}
    {targetStep sourceStep : Step Expr Value State}
    {observe : Nat → Pool Expr Value State → Value → Pool Expr Value State → Value → Prop}
    (sim : PoolSimulation targetStep sourceStep observe) : Prop :=
  ∀ {target source : Pool Expr Value State} {i : Nat} {v : Value} {e : Expr},
    sim.related target source → target.threads[i]? = some (.inr v) →
    source.threads[i]? = some (.inl e) → False

/-- Lift #6249's thread-pair measure to the selected pool index. -/
@[expose] def localRank {Expr Value State : Type} {targetStep sourceStep : Step Expr Value State}
    {observe : Value → Value → Prop} (sim : LocalSimulation targetStep sourceStep observe)
    (target source : Pool Expr Value State) (i : Nat) : Nat :=
  match target.threads[i]?, source.threads[i]? with
  | some t, some s => sim.rank i t s
  | _, _ => 0

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter
