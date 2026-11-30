module

public import Silmaril.Semantics.Brookes.Divergence.Simulation.Thms
import Silmaril.Semantics.Brookes.Divergence.Thms

public section

namespace Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation

open Silmaril.Semantics.Brookes.Divergence

universe u v w x y z a r d

variable {Store : Type u} {A : Type v} {B : Type w}
variable {X : Type x} {Y : Type y} {Z : Type z} {W : Type a}
variable {p : Machine Store X A} {q : Machine Store Y A}
variable {m : Machine Store Z B} {n : Machine Store W B}
variable (left : Machine.WeakSimulation.{u,v,x,y,r} p q)
variable (right : Machine.WeakSimulation.{u,w,z,a,d} m n)

theorem parallel_step {rank : left.Rank × right.Rank} {x y next label s t}
    (related : left.relates rank.1 x.1 y.1 ∧ right.relates rank.2 x.2 y.2)
    (hs : (p.parallel m).Steps x label next) (hr : label.Realizes s t) :
    ∃ rank' y' log, (q.parallel n).Path (y, s) log (y', t) ∧
      Machine.Path.visible log = label.trace ∧
      (left.relates rank'.1 next.1 y'.1 ∧ right.relates rank'.2 next.2 y'.2) ∧
      (log = [] → Prod.Lex left.decrease right.decrease rank' rank) := by
  rcases Machine.parallel_steps_iff.mp hs with ⟨stepped, same⟩ | ⟨stepped, same⟩
  · obtain ⟨rank', y', log, path, trace, relation, decrease⟩ := left.step related.1 stepped hr
    let embed (control : Y) := (control, y.2)
    have moved := path.map (q := q.parallel n) embed (fun {_ _ _} hs =>
      Machine.parallel_steps_iff.mpr (.inl ⟨hs, rfl⟩))
    refine ⟨(rank', rank.2), (y', y.2), _, moved, (Machine.Path.visible_map embed log).trans trace,
      ⟨relation, same.symm ▸ related.2⟩, fun empty => ?_⟩
    rcases rank with ⟨l, r⟩
    exact .left _ _ (decrease (List.map_eq_nil_iff.mp empty))
  · obtain ⟨rank', y', log, path, trace, relation, decrease⟩ := right.step related.2 stepped hr
    let embed (control : W) := (y.1, control)
    have moved := path.map (q := q.parallel n) embed (fun {_ _ _} hs =>
      Machine.parallel_steps_iff.mpr (.inr ⟨hs, rfl⟩))
    refine ⟨(rank.1, rank'), (y.1, y'), _, moved, (Machine.Path.visible_map embed log).trans trace,
      ⟨same.symm ▸ related.1, relation⟩, fun empty => ?_⟩
    rcases rank with ⟨l, r⟩
    exact .right _ (decrease (List.map_eq_nil_iff.mp empty))

theorem parallel_returns {rank : left.Rank × right.Rank} {x y a}
    (related : left.relates rank.1 x.1 y.1 ∧ right.relates rank.2 x.2 y.2)
    (returned : (p.parallel m).inspect x = .inl a) (s : Store) :
    ∃ y' log, (q.parallel n).Path (y, s) log (y', s) ∧
      Machine.Path.visible log = [] ∧ (q.parallel n).inspect y' = .inl a := by
  have returns : p.inspect x.1 = .inl a.1 ∧ m.inspect x.2 = .inl a.2 := by
    cases hl : p.inspect x.1 <;> cases hr : m.inspect x.2 <;>
      simp [Machine.parallel, hl, hr] at returned
    case inl.inl => cases returned; exact ⟨rfl, rfl⟩
  obtain ⟨yl, ll, pl, tl, hl⟩ := left.returns related.1 returns.1 s
  obtain ⟨yr, lr, pr, tr, hr⟩ := right.returns related.2 returns.2 s
  let fl (control : Y) := (control, y.2)
  let fr (control : W) := (yl, control)
  have leftPath := pl.map (q := q.parallel n) fl (fun {_ _ _} hs =>
    Machine.parallel_steps_iff.mpr (.inl ⟨hs, rfl⟩))
  have rightPath := pr.map (q := q.parallel n) fr (fun {_ _ _} hs =>
    Machine.parallel_steps_iff.mpr (.inr ⟨hs, rfl⟩))
  refine ⟨(yl, yr), _, leftPath.append rightPath, ?_, ?_⟩
  · rw [Machine.Path.visible_append, Machine.Path.visible_map, Machine.Path.visible_map, tl, tr]
    rfl
  · simp [Machine.parallel, hl, hr]

end Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation
