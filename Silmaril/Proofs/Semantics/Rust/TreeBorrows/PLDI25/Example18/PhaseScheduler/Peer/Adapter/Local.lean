module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Local

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter

variable {Expr Value State : Type}
variable {targetStep sourceStep : Step Expr Value State}
variable {observe : Value → Value → Prop}

private theorem lookupBound {α : Type} {xs : List α} {i : Nat} {x : α}
    (lookup : xs[i]? = some x) : i < xs.length :=
  (List.getElem?_eq_some_iff.mp lookup).choose

private theorem peerExists {target source : Pool Expr Value State} {i : Nat}
    {t : Thread Expr Value} (len : target.threads.length = source.threads.length)
    (lookup : target.threads[i]? = some t) : ∃ s, source.threads[i]? = some s := by
  have bound := len ▸ lookupBound lookup
  exact ⟨_, List.getElem?_eq_some_iff.mpr ⟨bound, rfl⟩⟩

private theorem replaceLookup {pool : Pool Expr Value State} {i : Nat}
    {before after : Thread Expr Value} {state : State} (lookup : pool.threads[i]? = some before) :
    (pool.replace i after state).threads[i]? = some after :=
  List.getElem?_set_self (lookupBound lookup)

private theorem relatedReplace (sim : LocalSimulation targetStep sourceStep observe)
    {target source : Pool Expr Value State} {i : Nat} {t s t' s' : Thread Expr Value}
    {stateT stateS : State} (related : sim.Related target source)
    (lookupT : target.threads[i]? = some t) (lookupS : source.threads[i]? = some s)
    (state : sim.stateRel stateT stateS (source.threads.set i s'))
    (slot : sim.threadRel i t' s') :
    sim.Related (target.replace i t' stateT) (source.replace i s' stateS) := by
  refine ⟨state, by simpa [Pool.replace] using related.2.1, ?_⟩
  intro j a b atT atS
  by_cases same : i = j
  · subst j
    rw [replaceLookup lookupT] at atT
    rw [replaceLookup lookupS] at atS
    cases atT
    cases atS
    exact slot
  · exact related.2.2 j a b (by simpa [Pool.replace, same] using atT)
      (by simpa [Pool.replace, same] using atS)

private theorem replaceSelf {pool : Pool Expr Value State} {i : Nat} {t : Thread Expr Value}
    (lookup : pool.threads[i]? = some t) : pool.replace i t pool.state = pool := by
  obtain ⟨bound, eq⟩ := List.getElem?_eq_some_iff.mp lookup
  rcases pool with ⟨threads, state⟩
  simp only [Pool.replace, Pool.mk.injEq, and_true]
  exact eq ▸ List.set_getElem_self bound

theorem matchStep (sim : LocalSimulation targetStep sourceStep observe)
    {target source next : Pool Expr Value State} {i : Nat}
    (related : sim.Related target source) (safe : PoolSafe sourceStep source)
    (run : PoolStep targetStep target i next) :
    ∃ n last, PoolSteps sourceStep source (List.replicate n i) last ∧ sim.Related next last ∧
      ∀ j, j ∉ List.replicate n i →
        localRank sim next last j ≤ localRank sim target source j ∧
        (j = i → localRank sim next last j < localRank sim target source j) := by
  cases run with
  | @run _ nextThread nextState lookupT head =>
    obtain ⟨peer, lookupS⟩ := peerExists related.2.1 lookupT
    obtain ⟨n, peer', state', steps, stateRel, threadRel, decreases⟩ :=
      sim.matchStep related.1 lookupS safe (related.2.2 _ _ _ lookupT lookupS) head
    refine ⟨n, _, steps.toPool lookupS, relatedReplace sim related lookupT lookupS stateRel
      threadRel, ?_⟩
    intro j absent
    by_cases same : j = i
    · subst j
      have zero : n = 0 := by simpa using absent
      have lt := decreases zero
      simp only [localRank, lookupT, lookupS, replaceLookup lookupT, replaceLookup lookupS]
      exact ⟨Nat.le_of_lt lt, fun _ => lt⟩
    · have eq : localRank sim (target.replace i nextThread nextState) (source.replace i peer' state') j =
          localRank sim target source j := by
        simp [localRank, Pool.replace, Ne.symm same]
      exact ⟨Nat.le_of_eq eq, fun h => (same h).elim⟩

theorem progress (sim : LocalSimulation targetStep sourceStep observe)
    {target source : Pool Expr Value State} {i : Nat} {e : Expr}
    (related : sim.Related target source) (safe : PoolSafe sourceStep source)
    (lookup : target.threads[i]? = some (.inl e)) :
    Reducible targetStep target.state e := by
  obtain ⟨peer, atSource⟩ := peerExists related.2.1 lookup
  exact sim.progress related.1 atSource safe (related.2.2 _ _ _ lookup atSource)

theorem observeResult (sim : LocalSimulation targetStep sourceStep observe)
    {target source : Pool Expr Value State} {i : Nat} {v w : Value}
    (related : sim.Related target source) (safe : PoolSafe sourceStep source)
    (lookupT : target.threads[i]? = some (.inr v)) (lookupS : source.threads[i]? = some (.inr w)) :
    observe v w := by
  obtain ⟨_, _, _, steps, observed⟩ := sim.finish related.1 lookupS safe (related.2.2 _ _ _ lookupT lookupS)
  cases steps
  exact observed

theorem finish (sim : LocalSimulation targetStep sourceStep observe) (framed : sim.FramedFinish)
    {target source : Pool Expr Value State} {i : Nat} {v : Value} {e : Expr}
    (related : sim.Related target source) (safe : PoolSafe sourceStep source)
    (lookupT : target.threads[i]? = some (.inr v)) (lookupS : source.threads[i]? = some (.inl e)) :
    ∃ n last w, n ≠ 0 ∧ PoolSteps sourceStep source (List.replicate n i) last ∧
      sim.Related target last ∧ last.threads[i]? = some (.inr w) := by
  obtain ⟨n, w, state', steps, stateRel, threadRel⟩ := framed related safe lookupT lookupS
  have positive : n ≠ 0 := by
    intro zero
    subst n
    cases steps
  have preserved := relatedReplace sim related lookupT lookupS stateRel threadRel
  rw [replaceSelf lookupT] at preserved
  exact ⟨n, _, w, positive, steps.toPool lookupS, preserved, replaceLookup lookupS⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Local
