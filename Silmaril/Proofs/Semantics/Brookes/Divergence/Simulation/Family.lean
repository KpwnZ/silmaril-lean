module

public import Silmaril.Semantics.Brookes.Divergence.Simulation.Congruence.Defs
import Silmaril.Semantics.Brookes.Divergence.Simulation.Thms
import Silmaril.Semantics.Brookes.Divergence.Composition.Thms

public section

namespace Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation

open Silmaril.Semantics.Brookes.Divergence

universe u v w x y r

variable {Store : Type u} {A : Type v} {B : Type w}
variable {X : A → Type x} {Y : A → Type y}

private theorem indexed_lift {p : (a : A) → Machine Store (X a) B} {a : A}
    {x next : X a} {label : Label Store} (hs : (p a).Steps x label next) :
    (Machine.indexed p).Steps ⟨a, x⟩ label ⟨a, next⟩ := by
  cases hi : (p a).inspect x with
  | inl b => simp [Machine.Steps, hi] at hs
  | inr round =>
    have inspect : (Machine.indexed p).inspect ⟨a, x⟩ = .inr (round.map (Sigma.mk a)) := by
      simp [Machine.indexed, hi]
    rw [Machine.Steps, inspect]
    exact ⟨next, by simpa [Machine.Steps, hi] using hs, rfl⟩

section Indexed

variable {p : (a : A) → Machine Store (X a) B}
variable {q : (a : A) → Machine Store (Y a) B}
variable (sim : (a : A) → Machine.WeakSimulation.{u,w,x,y,r} (p a) (q a))

theorem indexed_step {rank x y next label s t}
    (related : Machine.WeakSimulation.FamilyRel (fun a => (sim a).relates) rank x y)
    (hs : (Machine.indexed p).Steps x label next) (hr : label.Realizes s t) :
    ∃ rank' y' log, (Machine.indexed q).Path (y, s) log (y', t) ∧
      Machine.Path.visible log = label.trace ∧
      Machine.WeakSimulation.FamilyRel (fun a => (sim a).relates) rank' next y' ∧
      (log = [] → PSigma.Lex emptyWf.rel (fun a => (sim a).decrease) rank' rank) := by
  cases related with
  | @member a rank x y h =>
    cases hi : (p a).inspect x with
    | inl b => simp [Machine.indexed, Machine.Steps, hi] at hs
    | inr round =>
      obtain ⟨x', stepRound, rfl⟩ : ∃ x', round.step label x' ∧ Sigma.mk a x' = next := by
        simpa [Machine.indexed, Machine.Steps, hi, Round.map] using hs
      have step : (p a).Steps x label x' := by simpa [Machine.Steps, hi] using stepRound
      obtain ⟨rank', y', log, path, trace, relates, decrease⟩ := (sim a).step h step hr
      exact ⟨⟨a, rank'⟩, ⟨a, y'⟩, _, path.map (Sigma.mk a) (fun {_ _ _} hs => indexed_lift hs),
        (Machine.Path.visible_map (Sigma.mk a) log).trans trace, .member relates,
        fun empty => .right a (decrease (List.map_eq_nil_iff.mp empty))⟩

theorem indexed_returns {rank x y b}
    (related : Machine.WeakSimulation.FamilyRel (fun a => (sim a).relates) rank x y)
    (returned : (Machine.indexed p).inspect x = .inl b) (s : Store) :
    ∃ y' log, (Machine.indexed q).Path (y, s) log (y', s) ∧
      Machine.Path.visible log = [] ∧ (Machine.indexed q).inspect y' = .inl b := by
  cases related with
  | @member a rank x y h =>
    have hi : (p a).inspect x = .inl b := by
      cases eq : (p a).inspect x <;> simp [Machine.indexed, eq] at returned ⊢
      exact returned
    obtain ⟨y', log, path, trace, terminal⟩ := (sim a).returns h hi s
    refine ⟨⟨a, y'⟩, _, path.map (Sigma.mk a) (fun {_ _ _} hs => indexed_lift hs),
      (Machine.Path.visible_map (Sigma.mk a) log).trans trace, ?_⟩
    simp [Machine.indexed, terminal]

end Indexed

section Feedback

variable {p : (a : A) → Machine Store (X a) (B ⊕ A)}
variable {q : (a : A) → Machine Store (Y a) (B ⊕ A)}
variable (sim : (a : A) → Machine.WeakSimulation.{u,max w v,x,y,r} (p a) (q a))
variable {enterP : (a : A) → X a} {enterQ : (a : A) → Y a}

theorem feedback_step (entries : ∀ a, ∃ rank, (sim a).relates rank (enterP a) (enterQ a))
    {rank x y next label s t}
    (related : Machine.WeakSimulation.FamilyRel (fun a => (sim a).relates) rank x y)
    (hs : (Machine.feedback p enterP).Steps x label next) (hr : label.Realizes s t) :
    ∃ rank' y' log, (Machine.feedback q enterQ).Path (y, s) log (y', t) ∧
      Machine.Path.visible log = label.trace ∧
      Machine.WeakSimulation.FamilyRel (fun a => (sim a).relates) rank' next y' ∧
      (log = [] → PSigma.Lex emptyWf.rel (fun a => (sim a).decrease) rank' rank) := by
  cases related with
  | @member a rank x y h =>
    cases hi : (p a).inspect x with
    | inr round =>
      obtain ⟨x', stepRound, rfl⟩ : ∃ x', round.step label x' ∧ Sigma.mk a x' = next := by
        simpa [Machine.feedback, Machine.Steps, hi, Round.map] using hs
      have step : (p a).Steps x label x' := by simpa [Machine.Steps, hi] using stepRound
      obtain ⟨rank', y', log, path, trace, relates, decrease⟩ := (sim a).step h step hr
      have lifted := path.map (q := Machine.feedback q enterQ) (Sigma.mk a)
        (fun {_ _ _} hs => Machine.feedback_steps_body hs)
      exact ⟨⟨a, rank'⟩, ⟨a, y'⟩, _, lifted, (Machine.Path.visible_map (Sigma.mk a) log).trans trace,
        .member relates, fun empty => .right a (decrease (List.map_eq_nil_iff.mp empty))⟩
    | inl result =>
      cases result with
      | inl b => simp [Machine.feedback, Machine.Steps, hi] at hs
      | inr a' =>
        have dispatch : label = .silent ∧ next = Sigma.mk a' (enterP a') := by
          simpa [Machine.feedback, Machine.Steps, hi, Round.pure] using hs
        rcases dispatch with ⟨rfl, rfl⟩
        change s = t at hr
        subst t
        obtain ⟨y', log, path, trace, returned⟩ := (sim a).returns h hi s
        obtain ⟨rank', relates⟩ := entries a'
        have lifted := path.map (q := Machine.feedback q enterQ) (Sigma.mk a)
          (fun {_ _ _} hs => Machine.feedback_steps_body hs)
        have step : (Machine.feedback q enterQ).Steps ⟨a, y'⟩ .silent ⟨a', enterQ a'⟩ := by
          simp [Machine.feedback, Machine.Steps, returned, Round.pure]
        have dispatchPath : (Machine.feedback q enterQ).Path (⟨a, y'⟩, s)
            [(.silent, (⟨a', enterQ a'⟩, s))] (⟨a', enterQ a'⟩, s) := .cons step rfl (.nil _)
        refine ⟨⟨a', rank'⟩, ⟨a', enterQ a'⟩, _, lifted.append dispatchPath, ?_, .member relates, ?_⟩
        · rw [Machine.Path.visible_append, Machine.Path.visible_map, trace]
          rfl
        · intro empty
          obtain ⟨_, impossible⟩ := List.append_eq_nil_iff.mp empty
          cases impossible

theorem feedback_returns {rank x y b}
    (related : Machine.WeakSimulation.FamilyRel (fun a => (sim a).relates) rank x y)
    (returned : (Machine.feedback p enterP).inspect x = .inl b) (s : Store) :
    ∃ y' log, (Machine.feedback q enterQ).Path (y, s) log (y', s) ∧
      Machine.Path.visible log = [] ∧ (Machine.feedback q enterQ).inspect y' = .inl b := by
  cases related with
  | @member a rank x y h =>
    have hi : (p a).inspect x = .inl (.inl b) := by
      cases eq : (p a).inspect x with
      | inr round => simp [Machine.feedback, eq] at returned
      | inl result =>
        cases result <;> simp [Machine.feedback, eq] at returned ⊢
        exact returned
    obtain ⟨y', log, path, trace, terminal⟩ := (sim a).returns h hi s
    refine ⟨⟨a, y'⟩, _, path.map (Sigma.mk a) (fun {_ _ _} hs => Machine.feedback_steps_body hs),
      (Machine.Path.visible_map (Sigma.mk a) log).trans trace, ?_⟩
    simp [Machine.feedback, terminal]

end Feedback

end Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation
