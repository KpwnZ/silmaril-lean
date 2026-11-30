module

public import Silmaril.Semantics.Brookes.Divergence.Simulation.Congruence.Defs
import Silmaril.Semantics.Brookes.Divergence.Simulation.Thms
import Silmaril.Semantics.Brookes.Divergence.Composition.Thms

public section

namespace Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation

open Silmaril.Semantics.Brookes.Divergence

universe u v w x y z d r k

variable {Store : Type u} {A : Type v} {B : Type w}
variable {X : Type x} {Y : Type y} {Z : Type z} {W : Type d}
variable {p : Machine Store X A} {q : Machine Store Y A}
variable {m : Machine Store Z B} {n : Machine Store W B}
variable (first : Machine.WeakSimulation.{u,v,x,y,r} p q)
variable (next : Machine.WeakSimulation.{u,w,z,d,k} m n)
variable {enterP : A → Z} {enterQ : A → W}

theorem bind_step (entries : ∀ a, ∃ rank, next.relates rank (enterP a) (enterQ a))
    {rank x y target label s t}
    (related : Machine.WeakSimulation.BindRel first.relates next.relates rank x y)
    (hs : (p.bind m enterP).Steps x label target) (hr : label.Realizes s t) :
    ∃ rank' y' log, (q.bind n enterQ).Path (y, s) log (y', t) ∧
      Machine.Path.visible log = label.trace ∧
      Machine.WeakSimulation.BindRel first.relates next.relates rank' target y' ∧
      (log = [] → Sum.Lex first.decrease next.decrease rank' rank) := by
  cases related with
  | @first rank x y h =>
    cases target with
    | inl x' =>
      obtain ⟨rank', y', log, path, trace, relates, decrease⟩ :=
        first.step h (Machine.bind_steps_left_iff.mp hs) hr
      have lifted := path.map (q := q.bind n enterQ) Sum.inl
        (fun {_ _ _} step => Machine.bind_steps_left_iff.mpr step)
      exact ⟨.inl rank', .inl y', _, lifted, (Machine.Path.visible_map Sum.inl log).trans trace,
        .first relates, fun empty => .inl (decrease (List.map_eq_nil_iff.mp empty))⟩
    | inr z =>
      cases hi : p.inspect x with
      | inr round => simp [Machine.bind, Machine.Steps, hi, Round.map] at hs
      | inl a =>
        have dispatch : label = .silent ∧ z = enterP a := by
          simpa [Machine.bind, Machine.Steps, hi, Round.pure] using hs
        rcases dispatch with ⟨rfl, rfl⟩
        change s = t at hr
        subst t
        obtain ⟨y', log, path, trace, returned⟩ := first.returns h hi s
        obtain ⟨rank', relates⟩ := entries a
        have lifted := path.map (q := q.bind n enterQ) Sum.inl
          (fun {_ _ _} step => Machine.bind_steps_left_iff.mpr step)
        have step : (q.bind n enterQ).Steps (.inl y') .silent (.inr (enterQ a)) := by
          simp [Machine.bind, Machine.Steps, returned, Round.pure]
        have dispatchPath : (q.bind n enterQ).Path (.inl y', s)
            [(.silent, (.inr (enterQ a), s))] (.inr (enterQ a), s) := .cons step rfl (.nil _)
        refine ⟨.inr rank', .inr (enterQ a), _, lifted.append dispatchPath, ?_, .next relates, ?_⟩
        · rw [Machine.Path.visible_append, Machine.Path.visible_map, trace]
          rfl
        · intro empty
          obtain ⟨_, impossible⟩ := List.append_eq_nil_iff.mp empty
          cases impossible
  | @next rank z y h =>
    cases hi : m.inspect z with
    | inl a => simp [Machine.bind, Machine.Steps, hi] at hs
    | inr round =>
      obtain ⟨z', stepRound, rfl⟩ : ∃ z', round.step label z' ∧ Sum.inr z' = target := by
        simpa [Machine.bind, Machine.Steps, hi, Round.map] using hs
      have step : m.Steps z label z' := by simpa [Machine.Steps, hi] using stepRound
      obtain ⟨rank', y', log, path, trace, relates, decrease⟩ := next.step h step hr
      have lifted := path.map (q := q.bind n enterQ) Sum.inr
        (fun {_ _ _} step => Machine.bind_steps_right step)
      exact ⟨.inr rank', .inr y', _, lifted, (Machine.Path.visible_map Sum.inr log).trans trace,
        .next relates, fun empty => .inr (decrease (List.map_eq_nil_iff.mp empty))⟩

theorem bind_returns {rank x y a}
    (related : Machine.WeakSimulation.BindRel first.relates next.relates rank x y)
    (returned : (p.bind m enterP).inspect x = .inl a) (s : Store) :
    ∃ y' log, (q.bind n enterQ).Path (y, s) log (y', s) ∧
      Machine.Path.visible log = [] ∧ (q.bind n enterQ).inspect y' = .inl a := by
  cases related with
  | @first rank x y h => cases hi : p.inspect x <;> simp [Machine.bind, hi] at returned
  | @next rank z y h =>
    have hi : m.inspect z = .inl a := by
      cases eq : m.inspect z <;> simp [Machine.bind, eq] at returned ⊢
      exact returned
    obtain ⟨y', log, path, trace, terminal⟩ := next.returns h hi s
    refine ⟨.inr y', _, path.map Sum.inr (fun {_ _ _} step => Machine.bind_steps_right step),
      (Machine.Path.visible_map Sum.inr log).trans trace, ?_⟩
    simp [Machine.bind, terminal]

end Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation
