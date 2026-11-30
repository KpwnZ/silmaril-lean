module

public import Silmaril.Semantics.Brookes.Divergence.Simulation.Defs
import Silmaril.Semantics.Brookes.Divergence.Thms
import Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Finite
import Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Infinite

public section

namespace Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation

open Silmaril.Semantics.Brookes
open Silmaril.Semantics.Brookes.Divergence

universe u v x y z

variable {Store : Type u} {A : Type v} {X : Type x} {Y : Type y}
variable {p : Machine Store X A} {q : Machine Store Y A}
variable (sim : Machine.WeakSimulation.{u,v,x,y,z} p q)

private theorem prefix_constant {m : Machine Store X A} {x initial}
    (run : m.InfiniteRun x initial) {n k : Nat} (h : n ≤ k)
    (silent : ∀ i ≥ n, run.label i = .silent) : run.prefix k = run.prefix n := by
  induction h with
  | refl => rfl
  | @step k h ih => simp [Machine.InfiniteRun.prefix, silent k h, Label.trace, ih]

private theorem label_silent_of_prefix_eq {m : Machine Store X A} {x initial}
    (run : m.InfiniteRun x initial) {k : Nat} (h : run.prefix (k + 1) = run.prefix k) :
    run.label k = .silent := by
  cases hl : run.label k with
  | silent => rfl
  | visible edge =>
    have lengths := congrArg List.length h
    simp [Machine.InfiniteRun.prefix, hl, Label.trace] at lengths

private theorem prefix_cover {rank x y initial} (related : sim.relates rank x y)
    (source : p.InfiniteRun x initial) :
    ∃ target : q.InfiniteRun y initial, ∃ boundary : Nat → Nat,
      (∀ n, target.prefix (boundary n) = source.prefix n) ∧
      (∀ k, ∃ n, target.prefix k = source.prefix n) ∧
      (source.Productive → target.Productive) ∧
      (∀ n, (∀ k ≥ n, source.label k = .silent) →
        ∀ k ≥ boundary n, target.label k = .silent) := by
  obtain ⟨target, boundary, zero, mono, cofinal, atBoundary⟩ := match_run sim related source
  refine ⟨target, boundary, atBoundary, ?_, ?_, ?_⟩
  · have cover (n k : Nat) (hk : k ≤ boundary n) : ∃ i, target.prefix k = source.prefix i := by
      induction n with
      | zero =>
        have : k = 0 := Nat.eq_zero_of_le_zero (zero ▸ hk)
        subst k
        exact ⟨0, rfl⟩
      | succ n ih =>
        by_cases before : k ≤ boundary n
        · exact ih before
        · have left : source.prefix n <+: target.prefix k :=
            (atBoundary n) ▸ target.prefix_mono (by omega : boundary n ≤ k)
          have right : target.prefix k <+: source.prefix (n + 1) :=
            (atBoundary (n + 1)) ▸ target.prefix_mono hk
          have grows : (source.prefix (n + 1)).length ≤ (source.prefix n).length + 1 := by
            cases hl : source.label n <;> simp [Machine.InfiniteRun.prefix, hl, Label.trace]
          have lower := left.length_le
          have upper := right.length_le
          by_cases same : (target.prefix k).length = (source.prefix n).length
          · exact ⟨n, (left.eq_of_length same.symm).symm⟩
          · exact ⟨n + 1, right.eq_of_length (by omega)⟩
    intro k
    obtain ⟨n, hn⟩ := cofinal k
    exact cover n k (Nat.le_of_lt hn)
  · intro productive
    rcases target.productive_or_eventually_silent with h | ⟨k, silent⟩
    · exact h
    · obtain ⟨m, hm⟩ := cofinal k
      obtain ⟨n, hn, edge, he⟩ := productive m
      have after : k ≤ boundary n := Nat.le_trans (Nat.le_of_lt hm) (mono m n hn)
      have afterNext : k ≤ boundary (n + 1) :=
        Nat.le_trans after (mono n (n + 1) (Nat.le_succ _))
      have eq : source.prefix (n + 1) = source.prefix n := by
        rw [← atBoundary (n + 1), ← atBoundary n,
          prefix_constant target afterNext silent, prefix_constant target after silent]
      have impossible : (Label.silent : Label Store) = .visible edge :=
        (label_silent_of_prefix_eq source eq).symm.trans he
      cases impossible
  · intro n silent k after
    obtain ⟨m, hm⟩ := cofinal (k + 1)
    let j := max m n
    have last : k + 1 ≤ boundary j :=
      Nat.le_trans (Nat.le_of_lt hm) (mono m j (Nat.le_max_left ..))
    have eq : target.prefix (boundary j) = target.prefix (boundary n) := by
      rw [atBoundary j, atBoundary n]
      exact prefix_constant source (Nat.le_max_right ..) silent
    have fixed (i : Nat) (lower : boundary n ≤ i) (upper : i ≤ boundary j) :
        target.prefix i = target.prefix (boundary n) := by
      have left := target.prefix_mono lower
      have right := (eq ▸ target.prefix_mono upper : target.prefix i <+: target.prefix (boundary n))
      exact left.eq_of_length_le right.length_le |>.symm
    apply label_silent_of_prefix_eq target
    rw [fixed (k + 1) (by omega) last, fixed k after (by omega)]

theorem observationsLE {rank x y} (related : sim.relates rank x y) :
    p.ObservationsLE x q y := by
  refine ⟨completed_le sim related, ?_, ?_⟩
  · rintro initial prefixes ⟨source, productive, family⟩
    obtain ⟨target, boundary, atBoundary, cover, preserves, _⟩ := prefix_cover sim related source
    refine ⟨target, preserves productive, fun trace => (family trace).trans ?_⟩
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨boundary n, atBoundary n⟩
    · rintro ⟨k, rfl⟩
      obtain ⟨n, hn⟩ := cover k
      exact ⟨n, hn.symm⟩
  · rintro initial visible ⟨source, n, rfl, silent⟩
    obtain ⟨target, boundary, atBoundary, _, _, preserves⟩ := prefix_cover sim related source
    exact ⟨target, boundary n, atBoundary n, preserves n silent⟩

end Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation
