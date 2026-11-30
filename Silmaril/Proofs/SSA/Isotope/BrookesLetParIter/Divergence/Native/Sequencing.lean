module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Renaming.Thms
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Defs
public import Silmaril.Semantics.Brookes.Divergence.Simulation.Thms

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.BrookesLetParIter.Divergence.Native
open Silmaril.Isotope.LetIter.ProofRelevant.LocallyNameless (HasType)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

private theorem round_map_map {A B C : Type} (round : Round Store A) (f : A → B) (g : B → C) :
    (round.map f).map g = round.map (fun a => g (f a)) := by
  apply congrArg Round.mk
  funext label c
  apply propext
  constructor
  · rintro ⟨_, ⟨a, hs, rfl⟩, rfl⟩
    exact ⟨a, hs, rfl⟩
  · rintro ⟨a, hs, rfl⟩
    exact ⟨f a, ⟨a, hs, rfl⟩, rfl⟩

private theorem round_map_pure {A B : Type} (a : A) (f : A → B) :
    (Round.pure (Store := Store) a).map f = Round.pure (f a) := by
  apply congrArg Round.mk
  funext label b
  apply propext
  constructor
  · rintro ⟨_, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨a, ⟨rfl, rfl⟩, rfl⟩

/-- The right-associated machine retains the first result in its final phase.
The left-associated machine only retains the result used by that phase. -/
private def flattenBind {A B C : Type} (p : Lowered A) (next : A → Lowered B)
    (last : B → Lowered C) :
    (p.bind fun a => (next a).bind last).Control → ((p.bind next).bind last).Control
  | .inl x => .inl (.inl x)
  | .inr ⟨a, .inl y⟩ => .inl (.inr ⟨a, y⟩)
  | .inr ⟨_, .inr z⟩ => .inr z

private theorem flattenBind_inspect {A B C : Type} (p : Lowered A)
    (next : A → Lowered B) (last : B → Lowered C)
    (x : (p.bind fun a => (next a).bind last).Control) :
    ((p.bind next).bind last).machine.inspect (flattenBind p next last x) =
      ((p.bind fun a => (next a).bind last).machine.inspect x).map id
        (Round.map (flattenBind p next last)) := by
  rcases x with x | ⟨a, y | ⟨b, z⟩⟩
  · cases view : p.machine.inspect x with
    | inl a =>
      simp [flattenBind, Lowered.bind, Machine.bind, view, round_map_pure]
      exact (round_map_pure (.inr ⟨a, .inl (next a).entry⟩) (flattenBind p next last)).symm
    | inr r =>
      simp [flattenBind, Lowered.bind, Machine.bind, view, round_map_map]
      exact (round_map_map r Sum.inl (flattenBind p next last)).symm
  · cases view : (next a).machine.inspect y with
    | inl b =>
      simp [flattenBind, Lowered.bind, Machine.bind, Machine.indexed, view, round_map_pure]
      exact (round_map_pure (.inr ⟨a, .inr ⟨b, (last b).entry⟩⟩) (flattenBind p next last)).symm
    | inr r =>
      simp [flattenBind, Lowered.bind, Machine.bind, Machine.indexed, view, round_map_map]
      exact (round_map_map r (fun v => .inr ⟨a, .inl v⟩) (flattenBind p next last)).symm
  · cases view : (last b).machine.inspect z with
    | inl c => simp [flattenBind, Lowered.bind, Machine.bind, Machine.indexed, view]
    | inr r =>
      simp [flattenBind, Lowered.bind, Machine.bind, Machine.indexed, view, round_map_map]
      exact (round_map_map r (fun v => .inr ⟨a, .inr ⟨b, v⟩⟩) (flattenBind p next last)).symm

/-- A control map whose inspection exposes exactly the mapped transitions
gives store-uniform simulation in both directions. -/
private theorem simulates_map {A : Type} (p q : Lowered A) (f : p.Control → q.Control)
    (inspect : ∀ x, q.machine.inspect (f x) = (p.machine.inspect x).map id (Round.map f))
    (start : f p.entry = q.entry) : p.MutuallySimulates q := by
  let forward : Machine.WeakSimulation.{0, 0, 0, 0, 0} p.machine q.machine := {
    Rank := Unit
    decrease := fun _ _ => False
    wellFounded := ⟨fun x => .intro x (fun _ h => h.elim)⟩
    relates := fun _ x y => f x = y
    step := by
      rintro _ x _ next label s t rfl hs hr
      have move : q.machine.Steps (f x) label (f next) := by
        cases view : p.machine.inspect x with
        | inl _ => simp only [Machine.Steps, view] at hs
        | inr round =>
          have source : round.step label next := by simpa only [Machine.Steps, view] using hs
          rw [Machine.Steps, inspect, view]
          exact ⟨next, source, rfl⟩
      exact ⟨(), f next, [(label, (f next, t))], .cons move hr (.nil _),
        List.append_nil _, rfl, by simp⟩
    returns := by
      rintro _ x _ a rfl returned s
      exact ⟨f x, [], .nil _, rfl, (inspect x).trans (congrArg _ returned)⟩ }
  let backward : Machine.WeakSimulation.{0, 0, 0, 0, 0} q.machine p.machine := {
    Rank := Unit
    decrease := fun _ _ => False
    wellFounded := ⟨fun x => .intro x (fun _ h => h.elim)⟩
    relates := fun _ y x => f x = y
    step := by
      rintro _ _ x next label s t rfl hs hr
      rw [Machine.Steps, inspect] at hs
      cases view : p.machine.inspect x with
      | inl _ => simp [view] at hs
      | inr round =>
        obtain ⟨z, hz, hz'⟩ : ∃ z, round.step label z ∧ f z = next := by
          simpa [view, Round.map] using hs
        have move : p.machine.Steps x label z := by simpa only [Machine.Steps, view] using hz
        exact ⟨(), z, [(label, (z, t))], .cons move hr (.nil _), List.append_nil _, hz',
          by simp⟩
    returns := by
      rintro _ _ x a rfl returned s
      rw [inspect] at returned
      cases view : p.machine.inspect x with
      | inr _ => simp [view] at returned
      | inl b =>
        have eq : b = a := by simpa [view] using returned
        exact ⟨x, [], .nil _, rfl, eq ▸ view⟩ }
  exact ⟨⟨forward, (), start⟩, ⟨backward, (), start⟩⟩

private theorem mutual_bind_assoc {A B C : Type} (p : Lowered A) (next : A → Lowered B)
    (last : B → Lowered C) :
    ((p.bind next).bind last).MutuallySimulates (p.bind fun a => (next a).bind last) := by
  have h := simulates_map _ _ (flattenBind p next last) (flattenBind_inspect p next last) rfl
  exact ⟨h.2, h.1⟩

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat} {β : BoundCtx SCType n}
  {A B C D : SCType}

theorem equivalent_bindLet {a : LetIter.LocallyNameless.Tm ν Instr n}
    {b c : LetIter.LocallyNameless.Tm ν Instr (n + 1)}
    (ha : HasType Instr Γ β a A) (hb : HasType Instr Γ (.snoc β A) b B)
    (hc : HasType Instr Γ (.snoc β B) c C) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lowerNative (.let₁ (.let₁ ha hb) hc) γ ρ).MutuallySimulates
      (lowerNative (.let₁ ha (.let₁ hb hc.underBinder)) γ ρ) := by
  simp only [lowerNative, lowerNative_underBinder]
  exact mutual_bind_assoc _ _ _

theorem equivalent_bindLetPair {e : LetIter.LocallyNameless.Tm ν Instr n}
    {c : LetIter.LocallyNameless.Tm ν Instr (n + 2)}
    {d : LetIter.LocallyNameless.Tm ν Instr (n + 1)}
    (he : HasType Instr Γ β e (product A B))
    (hc : HasType Instr Γ (.snoc (.snoc β A) B) c C) (hd : HasType Instr Γ (.snoc β C) d D)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lowerNative (.let₁ (.let₂ he hc) hd) γ ρ).MutuallySimulates
      (lowerNative (.let₂ he (.let₁ hc (hd.underBinder.underBinder))) γ ρ) := by
  have under (ab : value A × value B) (c : value C) :
      lowerNative ((hd.underBinder (X := A)).underBinder (X := B)) γ
        (((ρ, ab.1), ab.2), c) = lowerNative hd γ (ρ, c) :=
    (lowerNative_underBinder (X := B) (hd.underBinder (X := A)) γ (ρ, ab.1) ab.2 c).trans
      (lowerNative_underBinder (X := A) hd γ ρ ab.1 c)
  let p : Lowered (value A × value B) := lowerNative he γ ρ
  let next (ab : value A × value B) := lowerNative hc γ ((ρ, ab.1), ab.2)
  let last (c : value C) := lowerNative hd γ (ρ, c)
  let extended (ab : value A × value B) (c : value C) :=
    lowerNative ((hd.underBinder (X := A)).underBinder (X := B)) γ (((ρ, ab.1), ab.2), c)
  have h : (fun ab => (next ab).bind (extended ab)) = fun ab => (next ab).bind last :=
    funext fun ab => congrArg ((next ab).bind) (funext (under ab))
  change ((p.bind next).bind last).MutuallySimulates (p.bind fun ab => (next ab).bind (extended ab))
  exact (congrArg (fun k => ((p.bind next).bind last).MutuallySimulates (p.bind k)) h).mpr
    (mutual_bind_assoc p next last)

theorem equivalent_bindLetCase {e : LetIter.LocallyNameless.Tm ν Instr n}
    {l r d : LetIter.LocallyNameless.Tm ν Instr (n + 1)}
    (he : HasType Instr Γ β e (coprod A B))
    (hl : HasType Instr Γ (.snoc β A) l C) (hr : HasType Instr Γ (.snoc β B) r C)
    (hd : HasType Instr Γ (.snoc β C) d D) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lowerNative (.let₁ (.case he hl hr) hd) γ ρ).MutuallySimulates
      (lowerNative (.case he (.let₁ hl hd.underBinder) (.let₁ hr hd.underBinder)) γ ρ) := by
  simp only [lowerNative, lowerNative_underBinder]
  let p : Lowered (value A ⊕ value B) := lowerNative he γ ρ
  let next : value A ⊕ value B → Lowered (value C) := fun
    | .inl a => lowerNative hl γ (ρ, a)
    | .inr b => lowerNative hr γ (ρ, b)
  let last : value C → Lowered (value D) := fun c => lowerNative hd γ (ρ, c)
  have h : (fun e => (next e).bind last) = (fun
      | .inl a => (lowerNative hl γ (ρ, a)).bind last
      | .inr b => (lowerNative hr γ (ρ, b)).bind last) :=
    funext fun e => by cases e <;> rfl
  exact (congrArg (fun k => ((p.bind next).bind last).MutuallySimulates (p.bind k)) h).mp
    (mutual_bind_assoc p next last)

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native
