module

public import Silmaril.Semantics.Brookes.Divergence.Simulation.Defs
import Silmaril.Semantics.Brookes.Divergence.Thms
import Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Paths
import Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Gluing

public section

namespace Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation

open Silmaril.Semantics.Brookes
open Silmaril.Semantics.Brookes.Divergence

universe u v x y z

variable {Store : Type u} {A : Type v} {X : Type x} {Y : Type y}
variable {p : Machine Store X A} {q : Machine Store Y A}
variable (sim : Machine.WeakSimulation.{u,v,x,y,z} p q)

private theorem no_descent {Rank : Type*} {decrease : Rank → Rank → Prop}
    (wf : WellFounded decrease) (ranks : Nat → Rank)
    (decreases : ∀ n, decrease (ranks (n + 1)) (ranks n)) : False := by
  have impossible (rank : Rank) : ∀ n, ranks n = rank → False := by
    induction rank using wf.induction with
    | h rank ih =>
      intro n hn
      exact ih (ranks (n + 1)) (hn ▸ decreases n) (n + 1) rfl
  exact impossible (ranks 0) 0 rfl

/-- Match successive source microsteps and accumulate their target logs.
Well-founded descent makes the accumulated lengths cofinal in the naturals. -/
theorem match_run {rank x y initial} (related : sim.relates rank x y)
    (source : p.InfiniteRun x initial) :
    ∃ (target : q.InfiniteRun y initial) (boundary : Nat → Nat),
      boundary 0 = 0 ∧
      (∀ i j, i ≤ j → boundary i ≤ boundary j) ∧
      (∀ k, ∃ n, k < boundary n) ∧
      ∀ n, target.prefix (boundary n) = source.prefix n := by
  classical
  let State (n : Nat) := { data : sim.Rank × Y // sim.relates data.1 (source.control n) data.2 }
  have startRelated : sim.relates rank (source.control 0) y := source.starts.symm ▸ related
  let select (n : Nat) (state : State n) :=
    sim.step state.property (source.steps n) (source.realizes n)
  let next (n : Nat) (state : State n) : State (n + 1) :=
    ⟨((select n state).choose, (select n state).choose_spec.choose),
      (select n state).choose_spec.choose_spec.choose_spec.2.2.1⟩
  let state : (n : Nat) → State n := Nat.rec ⟨(rank, y), startRelated⟩ next
  let chunk (n : Nat) := (select n (state n)).choose_spec.choose_spec.choose
  have matched (n : Nat) :
      q.Path ((state n).val.2, source.store n) (chunk n)
        ((state (n + 1)).val.2, source.store (n + 1)) ∧
      Machine.Path.visible (chunk n) = (source.label n).trace ∧
      (chunk n = [] → sim.decrease (state (n + 1)).val.1 (state n).val.1) := by
    have spec := (select n (state n)).choose_spec.choose_spec.choose_spec
    exact ⟨spec.1, spec.2.1, spec.2.2.2⟩
  let logs : Nat → List (Machine.Move Store Y) := Nat.rec [] (fun n log => log ++ chunk n)
  let finish (n : Nat) := ((state n).val.2, source.store n)
  have paths (n : Nat) : q.Path (y, initial) (logs n) (finish n) := by
    induction n with
    | zero =>
      change q.Path (y, initial) [] (y, source.store 0)
      rw [source.initialStore]
      exact .nil _
    | succ n ih => exact path_append ih (matched n).1
  have extend (i j : Nat) (h : i ≤ j) : logs i <+: logs j := by
    induction h with
    | refl => exact ⟨[], List.append_nil _⟩
    | step _ ih => exact ih.trans (List.prefix_append _ _)
  have progress (m : Nat) : ∃ n ≥ m, chunk n ≠ [] := by
    by_contra absent
    apply no_descent sim.wellFounded (fun n => (state (m + n)).val.1)
    intro n
    apply (matched (m + n)).2.2
    by_contra nonempty
    exact absent ⟨m + n, by omega, nonempty⟩
  have unbounded (k : Nat) : ∃ n, k < (logs n).length := by
    induction k with
    | zero =>
      obtain ⟨n, _, nonempty⟩ := progress 0
      have positive := List.length_pos_iff_ne_nil.mpr nonempty
      exact ⟨n + 1, by change 0 < (logs n ++ chunk n).length; simp; omega⟩
    | succ k ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨n, hn, nonempty⟩ := progress m
      have grows := (extend m n hn).length_le
      have positive := List.length_pos_iff_ne_nil.mpr nonempty
      refine ⟨n + 1, ?_⟩
      change k + 1 < (logs n ++ chunk n).length
      simp only [List.length_append]
      omega
  obtain ⟨target, traced⟩ := glue logs finish paths extend unbounded
  refine ⟨target, fun n => (logs n).length, rfl,
    fun i j h => (extend i j h).length_le, unbounded, fun n => (traced n).trans ?_⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    change Machine.Path.visible (logs n ++ chunk n) =
      source.prefix n ++ (source.label n).trace
    rw [visible_append, ih, (matched n).2.1]

end Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation
