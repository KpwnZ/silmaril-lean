module

public import Silmaril.Semantics.Brookes.Divergence.Simulation.Defs
import Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Paths

public section

namespace Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation

open Silmaril.Semantics.Brookes.Divergence

universe u v x y z r w

variable {Store : Type u} {A : Type v} {X : Type x} {Y : Type y} {Z : Type z}
variable {p : Machine Store X A} {q : Machine Store Y A} {m : Machine Store Z A}

theorem match_path (sim : Machine.WeakSimulation.{u,v,x,y,r} p q)
    {start finish : X × Store} {log} (path : p.Path start log finish)
    {rank y} (related : sim.relates rank start.1 y) :
    ∃ rank' y' target, q.Path (y, start.2) target (y', finish.2) ∧
      Machine.Path.visible target = Machine.Path.visible log ∧
      sim.relates rank' finish.1 y' ∧
      (target = [] → (rank' = rank ∧ log = []) ∨ Relation.TransGen sim.decrease rank' rank) := by
  induction path generalizing rank y with
  | nil start => exact ⟨rank, y, [], .nil _, rfl, related, fun _ => Or.inl ⟨rfl, rfl⟩⟩
  | @cons x next s t label log finish hs hr _ ih =>
    obtain ⟨midRank, midY, first, firstPath, firstTrace, relatedMid, firstRank⟩ :=
      sim.step related hs hr
    obtain ⟨endRank, endY, rest, restPath, restTrace, relatedEnd, restRank⟩ := ih relatedMid
    refine ⟨endRank, endY, first ++ rest, path_append firstPath restPath, ?_, relatedEnd, ?_⟩
    · rw [visible_append, firstTrace, restTrace]
      rfl
    · intro empty
      obtain ⟨emptyFirst, emptyRest⟩ := List.append_eq_nil_iff.mp empty
      have decreases := Relation.TransGen.single (firstRank emptyFirst)
      rcases restRank emptyRest with ⟨rfl, _⟩ | more
      · exact Or.inr decreases
      · exact Or.inr (more.tail (firstRank emptyFirst))

theorem trans_step (outer : Machine.WeakSimulation.{u,v,x,y,r} p q)
    (inner : Machine.WeakSimulation.{u,v,y,z,w} q m)
    {rank : inner.Rank × outer.Rank} {x z next label s t}
    (related : ∃ y, outer.relates rank.2 x y ∧ inner.relates rank.1 y z)
    (hs : p.Steps x label next) (hr : label.Realizes s t) :
    ∃ rank' z' log, m.Path (z, s) log (z', t) ∧ Machine.Path.visible log = label.trace ∧
      (∃ y', outer.relates rank'.2 next y' ∧ inner.relates rank'.1 y' z') ∧
      (log = [] → Prod.Lex (Relation.TransGen inner.decrease) outer.decrease rank' rank) := by
  obtain ⟨y, outerRelated, innerRelated⟩ := related
  obtain ⟨newOuter, y', middle, middlePath, middleTrace, outerNext, outerRank⟩ :=
    outer.step outerRelated hs hr
  obtain ⟨newInner, z', log, path, trace, innerNext, innerRank⟩ :=
    match_path inner middlePath innerRelated
  refine ⟨(newInner, newOuter), z', log, path, trace.trans middleTrace, ⟨y', outerNext, innerNext⟩, ?_⟩
  intro empty
  rcases innerRank empty with ⟨same, emptyMiddle⟩ | decreases
  · rcases rank with ⟨innerRank, outerRank'⟩
    cases same
    exact .right _ (outerRank emptyMiddle)
  · exact .left _ _ decreases

theorem trans_returns (outer : Machine.WeakSimulation.{u,v,x,y,r} p q)
    (inner : Machine.WeakSimulation.{u,v,y,z,w} q m)
    {rank : inner.Rank × outer.Rank} {x z a}
    (related : ∃ y, outer.relates rank.2 x y ∧ inner.relates rank.1 y z)
    (returned : p.inspect x = .inl a) (s : Store) :
    ∃ z' log, m.Path (z, s) log (z', s) ∧ Machine.Path.visible log = [] ∧ m.inspect z' = .inl a := by
  obtain ⟨y, outerRelated, innerRelated⟩ := related
  obtain ⟨y', middle, middlePath, middleTrace, middleReturn⟩ := outer.returns outerRelated returned s
  obtain ⟨_, z', first, firstPath, firstTrace, innerNext, _⟩ := match_path inner middlePath innerRelated
  obtain ⟨endZ, rest, restPath, restTrace, endReturn⟩ := inner.returns innerNext middleReturn s
  refine ⟨endZ, first ++ rest, path_append firstPath restPath, ?_, endReturn⟩
  rw [visible_append, firstTrace, middleTrace, restTrace]
  rfl

end Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation
