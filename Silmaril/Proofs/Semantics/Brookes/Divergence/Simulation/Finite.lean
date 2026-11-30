module

public import Silmaril.Semantics.Brookes.Divergence.Simulation.Defs
import Silmaril.Semantics.Brookes.Thms
import Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Paths

public section

namespace Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation

open Silmaril.Semantics.Brookes
open Silmaril.Semantics.Brookes.Divergence

universe u v x y z

variable {Store : Type u} {A : Type v} {X : Type x} {Y : Type y}
variable {p : Machine Store X A} {q : Machine Store Y A}
variable (sim : Machine.WeakSimulation.{u,v,x,y,z} p q)

theorem completed_le {rank x y} (related : sim.relates rank x y) :
    ∀ ⦃trace a⦄, (p.completed x).accepts trace a → (q.completed y).accepts trace a := by
  rintro trace a ⟨raw, ⟨hne, path⟩, reduce⟩
  refine (q.completed y).stable (?_ : (q.completed y).accepts raw a) reduce
  clear trace reduce hne
  induction path generalizing rank y with
  | @done x a returned s =>
    obtain ⟨endY, log, matched, _, returns⟩ := sim.returns related returned s
    have runs : Runs s (edges s log ++ [(s, s)]) s :=
      Runs.append_iff.mpr ⟨s, path_runs matched, .cons (.nil s)⟩
    have nonempty : edges s log ++ [(s, s)] ≠ [] := by simp
    exact ⟨_, ⟨nonempty, path_finishes matched (.done returns s)⟩,
      runs.reduces_singleton nonempty⟩
  | @step x next label s t tail a hs he _ ih =>
    obtain ⟨nextRank, nextY, log, matched, _, relatedNext, _⟩ := sim.step related hs he
    obtain ⟨raw, ⟨rawNonempty, finishes⟩, reduce⟩ := ih relatedNext
    have target := path_finishes matched finishes
    have nonempty : edges s log ++ raw ≠ [] :=
      fun empty => rawNonempty (List.append_eq_nil_iff.mp empty).2
    refine ⟨_, ⟨nonempty, target⟩, ?_⟩
    cases log with
    | nil =>
      cases matched
      exact reduce.tail (by simpa using Rewrite.stutter [] tail s)
    | cons move log =>
      have collapse : Reduces (edges s (move :: log)) [(s, t)] :=
        (path_runs matched).reduces_singleton (by rcases move with ⟨_, _, _⟩; simp [edges])
      exact collapse.append reduce

end Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation
