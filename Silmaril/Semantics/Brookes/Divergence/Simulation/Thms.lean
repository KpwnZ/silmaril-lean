module

public import Silmaril.Semantics.Brookes.Divergence.Simulation.Defs
import Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Paths
import Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Observation
import Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Infinite
import Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Preorder

public section

namespace Silmaril.Semantics.Brookes.Divergence

universe u v w x y z r d

variable {Store : Type u} {A : Type v} {B : Type w} {X : Type x} {Y : Type y}
variable {p : Machine Store X A} {q : Machine Store Y B}

theorem Machine.Path.append {start middle finish : X × Store} {left right}
    (hl : p.Path start left middle) (hr : p.Path middle right finish) :
    p.Path start (left ++ right) finish :=
  Proofs.Semantics.Brookes.Divergence.Simulation.path_append hl hr

theorem Machine.Path.map {start finish : X × Store} {log} (h : p.Path start log finish)
    (f : X → Y) (step : ∀ ⦃x label next⦄, p.Steps x label next → q.Steps (f x) label (f next)) :
    q.Path (f start.1, start.2) (log.map fun m => (m.1, (f m.2.1, m.2.2)))
      (f finish.1, finish.2) :=
  Proofs.Semantics.Brookes.Divergence.Simulation.path_map h f step

theorem Machine.Path.visible_append (left right : List (Machine.Move Store X)) :
    Machine.Path.visible (left ++ right) = Machine.Path.visible left ++ Machine.Path.visible right :=
  Proofs.Semantics.Brookes.Divergence.Simulation.visible_append left right

theorem Machine.Path.visible_map (f : X → Y) (log : List (Machine.Move Store X)) :
    Machine.Path.visible (log.map fun m => (m.1, (f m.2.1, m.2.2))) = Machine.Path.visible log :=
  Proofs.Semantics.Brookes.Divergence.Simulation.visible_map f log

/-- Source microstep boundaries occur at cofinal target microstep indices
with the same literal visible prefixes. -/
theorem Machine.WeakSimulation.matchRun {q : Machine Store Y A}
    (sim : Machine.WeakSimulation.{u,v,x,y,r} p q) {rank x y initial}
    (related : sim.relates rank x y) (source : p.InfiniteRun x initial) :
    ∃ (target : q.InfiniteRun y initial) (boundary : Nat → Nat),
      boundary 0 = 0 ∧
      (∀ i j, i ≤ j → boundary i ≤ boundary j) ∧
      (∀ k, ∃ n, k < boundary n) ∧
      ∀ n, target.prefix (boundary n) = source.prefix n :=
  Proofs.Semantics.Brookes.Divergence.Simulation.match_run sim related source

/-- Ranked weak simulation implies inclusion of completed open words, raw
productive prefix families, and raw silent divergence. -/
theorem Machine.WeakSimulation.observationsLE {q : Machine Store Y A}
    (sim : Machine.WeakSimulation.{u,v,x,y,z} p q) {rank x y} (related : sim.relates rank x y) :
    p.ObservationsLE x q y :=
  Proofs.Semantics.Brookes.Divergence.Simulation.observationsLE sim related

@[expose] def Machine.WeakSimulation.refl (p : Machine Store X A) :
    Machine.WeakSimulation.{u,v,x,x,r} p p where
  Rank := PUnit.{r+1}
  decrease := emptyWf.rel
  wellFounded := emptyWf.wf
  relates := fun _ x y => x = y
  step := by
    rintro _ _ _ next label s t rfl hs hr
    exact ⟨PUnit.unit, next, [(label, (next, t))], .cons hs hr (.nil _),
      List.append_nil _, rfl, fun empty => by cases empty⟩
  returns := by
    intro _ x y a same returned s
    subst y
    exact ⟨x, [], .nil _, rfl, returned⟩

/-- If the middle path is empty, the first simulation must decrease. If a
nonempty middle path is entirely erased, the second decreases transitively. -/
@[expose] def Machine.WeakSimulation.trans {q : Machine Store Y A} {Z : Type d}
    {m : Machine Store Z A} (outer : Machine.WeakSimulation.{u,v,x,y,r} p q)
    (inner : Machine.WeakSimulation.{u,v,y,d,z} q m) :
    Machine.WeakSimulation.{u,v,x,d,max z r} p m where
  Rank := inner.Rank × outer.Rank
  decrease := Prod.Lex (Relation.TransGen inner.decrease) outer.decrease
  wellFounded := (Prod.lex ⟨_, inner.wellFounded.transGen⟩ ⟨_, outer.wellFounded⟩).wf
  relates := fun rank x z => ∃ y, outer.relates rank.2 x y ∧ inner.relates rank.1 y z
  step := by
    intro _ _ _ _ _ _ _ related hs hr
    exact Proofs.Semantics.Brookes.Divergence.Simulation.trans_step outer inner related hs hr
  returns := by
    intro _ _ _ _ related returned s
    exact Proofs.Semantics.Brookes.Divergence.Simulation.trans_returns outer inner related returned s

end Silmaril.Semantics.Brookes.Divergence
