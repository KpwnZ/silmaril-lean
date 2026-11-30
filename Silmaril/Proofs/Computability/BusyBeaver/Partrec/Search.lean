module

public import Silmaril.Computability.BusyBeaver.Partrec.Defs
import Silmaril.Proofs.Computability.BusyBeaver.Partrec.Recursion

public section

namespace Silmaril.Computability.BusyBeaver.PartrecCompiler.Source.Proofs

open Turing.ToPartrec

private def searchNext (f : Code) (xs : List Nat) : Part (List Nat ⊕ List Nat) :=
  (f.eval xs).map fun v =>
    let ys := (xs.headI + 1) :: xs.tail
    if v.headI = 0 then .inl ys else .inr ys

private theorem searchLoop_eval (f : Code) (xs : List Nat) :
    (Code.fix (.cons f (.cons .succ .tail))).eval xs = (PFun.fix (searchNext f)) xs := by
  rw [Code.fix_eval]
  apply congrArg (fun k : List Nat →. List Nat ⊕ List Nat => k.fix xs)
  funext v
  simp only [eval_cons, Code.succ_eval, Code.tail_eval,
    Part.pure_eq_some, Part.bind_some, Part.map_bind, List.headI_cons,
    List.tail_cons, Part.map_some]
  exact Part.bind_some_eq_map _ _

private theorem search_mem (f : Code) (v : List Nat) (p : Nat → Part Nat)
    (hf : ∀ k, f.eval (k :: v) = (p k).map (fun x => [x])) (n : Nat) (xs : List Nat) :
    xs ∈ (PFun.fix (searchNext f)) (n :: v) ↔
      ∃ k, xs = (n + k + 1) :: v ∧ 0 ∈ p (n + k) ∧
        ∀ j < k, ∃ x ∈ p (n + j), x ≠ 0 := by
  have hinl (i : Nat) (ws : List Nat) :
      Sum.inl ws ∈ searchNext f (i :: v) ↔ ws = (i + 1) :: v ∧ 0 ∈ p i := by
    simp only [searchNext, hf, Part.map_map, Function.comp_apply, List.headI_cons,
      List.tail_cons, Part.mem_map_iff]
    constructor
    · rintro ⟨x, hx, he⟩
      by_cases h : x = 0
      · subst x
        have eq : (Sum.inl ((i + 1) :: v) : List Nat ⊕ List Nat) = Sum.inl ws := by
          simpa using he
        exact ⟨(Sum.inl.inj eq).symm, hx⟩
      · simp [h] at he
    · rintro ⟨rfl, hx⟩
      exact ⟨0, hx, by simp⟩
  have hinr (i : Nat) (ws : List Nat) :
      Sum.inr ws ∈ searchNext f (i :: v) ↔ ws = (i + 1) :: v ∧ ∃ x ∈ p i, x ≠ 0 := by
    simp only [searchNext, hf, Part.map_map, Function.comp_apply, List.headI_cons,
      List.tail_cons, Part.mem_map_iff]
    constructor
    · rintro ⟨x, hx, he⟩
      by_cases h : x = 0
      · simp [h] at he
      · have eq : (Sum.inr ((i + 1) :: v) : List Nat ⊕ List Nat) = Sum.inr ws := by
          simpa [h] using he
        exact ⟨(Sum.inr.inj eq).symm, x, hx, h⟩
    · rintro ⟨rfl, x, hx, h⟩
      exact ⟨x, hx, by simp [h]⟩
  constructor
  · intro h
    suffices ∀ i, n :: v = i :: v → ∃ k, xs = (i + k + 1) :: v ∧ 0 ∈ p (i + k) ∧
        ∀ j < k, ∃ x ∈ p (i + j), x ≠ 0 from this _ rfl
    refine PFun.fixInduction h (fun s hs ih => ?_)
    rintro i rfl
    rcases PFun.mem_fix_iff.mp hs with left | ⟨w, hw, _⟩
    · obtain ⟨rfl, hz⟩ := (hinl i xs).mp left
      exact ⟨0, rfl, hz, fun j hj => (Nat.not_lt_zero j hj).elim⟩
    · obtain ⟨rfl, witness⟩ := (hinr i w).mp hw
      obtain ⟨k, he, hz, hprev⟩ := ih _ hw (i + 1) rfl
      have hk : i + 1 + k = i + (k + 1) := by omega
      refine ⟨k + 1, by rwa [← hk], by rwa [← hk], ?_⟩
      rintro (_ | j) hj
      · exact witness
      · have hh : i + 1 + j = i + (j + 1) := by omega
        rw [← hh]
        exact hprev j (by omega)
  · rintro ⟨k, he, hz, hprev⟩
    induction k generalizing n with
    | zero =>
      exact PFun.mem_fix_iff.mpr (Or.inl ((hinl n xs).mpr ⟨he, hz⟩))
    | succ k ih =>
      have hk : n + 1 + k = n + (k + 1) := by omega
      refine PFun.mem_fix_iff.mpr (Or.inr ⟨(n + 1) :: v,
        (hinr n _).mpr ⟨rfl, hprev 0 (by omega)⟩, ?_⟩)
      refine ih (n + 1) (by rwa [hk]) (by rwa [hk]) (fun j hj => ?_)
      have hh : n + 1 + j = n + (j + 1) := by omega
      rw [hh]
      exact hprev (j + 1) (by omega)

theorem rfind_eval (f : Code) (v : List Nat) (p : Nat → Part Nat)
    (hf : ∀ i, f.eval (i :: v) = (p i).map (fun x => [x])) :
    (Code.rfind f).eval v =
      (Nat.rfind fun i => (p i).map (fun x => decide (x = 0))).map (fun x => [x]) := by
  let test : Nat →. Bool := fun i => (p i).map (fun x => decide (x = 0))
  change _ = (Nat.rfind test).map _
  simp only [Code.rfind, eval_comp, Code.zero'_eval, Part.pure_eq_some,
    Part.bind_some, Code.pred_eval, searchLoop_eval]
  apply Part.ext
  intro xs
  simp only [Part.mem_bind_iff, Part.mem_some_iff, Part.mem_map_iff, Nat.mem_rfind,
    search_mem f v p hf, Nat.zero_add]
  have ht (i : Nat) : true ∈ test i ↔ 0 ∈ p i := by simp [test]
  have hf' (i : Nat) : false ∈ test i ↔ ∃ x ∈ p i, x ≠ 0 := by simp [test]
  simp only [ht, hf']
  constructor
  · rintro ⟨w, ⟨k, rfl, hk, hm⟩, rfl⟩
    exact ⟨k, ⟨hk, fun {i} hi => hm i hi⟩, rfl⟩
  · rintro ⟨k, ⟨hk, hm⟩, rfl⟩
    exact ⟨(k + 1) :: v, ⟨k, rfl, hk, fun i hi => hm hi⟩, rfl⟩

end Silmaril.Computability.BusyBeaver.PartrecCompiler.Source.Proofs
