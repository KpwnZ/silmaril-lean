module

public import Silmaril.Prelude.Tokens.Dual.Defs
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Omega

public section
namespace Silmaril.Proofs.Prelude.Tokens.Dual

open Silmaril

universe u
variable {τ : Type u}

/-! ## Push: token count, byte span, and list -/

theorem tokenCount_push (tree : KDTree τ) (v : τ) (w : Nat) :
    (tree.push v w).tokenCount = tree.tokenCount + 1 := by
  cases tree with
  | empty => rfl
  | node => simp only [KDTree.push]; split <;> rfl

theorem byteSpan_push (tree : KDTree τ) (v : τ) (w : Nat) :
    (tree.push v w).byteSpan = tree.byteSpan + w := by
  cases tree with
  | empty => simp [KDTree.push, KDTree.byteSpan]
  | node => simp only [KDTree.push]; split <;> rfl

theorem toList_push (tree : KDTree τ) (v : τ) (w : Nat) :
    (tree.push v w).toList = tree.toList ++ [(v, w)] := by
  induction tree with
  | empty => rfl
  | node t b l val wval r _ rIH =>
    simp only [KDTree.push]
    split
    · simp [KDTree.toList, List.append_assoc]
    · simp only [KDTree.toList]; rw [rIH]; simp [List.append_assoc]

/-! ## ofList: list round-trip and append -/

private theorem foldl_toList (items : List (τ × Nat)) (acc : KDTree τ) :
    (items.foldl (fun t p => t.push p.1 p.2) acc).toList = acc.toList ++ items := by
  induction items generalizing acc with
  | nil => simp
  | cons p items ih =>
    simp only [List.foldl_cons]
    rw [ih, toList_push]; simp [List.append_assoc]

theorem toList_ofList (items : List (τ × Nat)) : (KDTree.ofList items).toList = items := by
  simp [KDTree.ofList, foldl_toList, KDTree.toList]

theorem ofList_append (items : List (τ × Nat)) (v : τ) (w : Nat) :
    KDTree.ofList (items ++ [(v, w)]) = (KDTree.ofList items).push v w := by
  simp [KDTree.ofList, List.foldl_append]

/-! ## Canonicality -/

theorem canonical_ofList (items : List (τ × Nat)) : (KDTree.ofList items).Canonical := by
  simp [KDTree.Canonical, toList_ofList]

theorem canonical_push {tree : KDTree τ} (h : tree.Canonical) (v : τ) (w : Nat) :
    (tree.push v w).Canonical := by
  show tree.push v w = KDTree.ofList (tree.push v w).toList
  rw [toList_push, ofList_append]
  exact congrArg (·.push v w) h

/-! ## WellCounted -/

theorem wc_push {tree : KDTree τ} (ok : tree.WellCounted) (v : τ) (w : Nat) :
    (tree.push v w).WellCounted := by
  induction tree with
  | empty => exact ⟨rfl, by simp [KDTree.byteSpan], trivial, trivial⟩
  | node t b l val wval r _ rIH =>
    simp only [KDTree.push]
    split
    · -- perfect case: entire old tree becomes left child
      -- new node: (t+1) (b+w) (node t b l val wval r) v w empty
      -- WellCounted needs: t+1 = t+1+0, b+w = b+w+0, ok, trivial
      unfold KDTree.WellCounted
      simp only [KDTree.tokenCount, KDTree.byteSpan]
      exact ⟨by omega, by omega, ok, trivial⟩
    · -- non-perfect case: recurse right
      obtain ⟨ht, hb, hleft, hright⟩ := ok
      have htc := tokenCount_push r v w
      have hbc := byteSpan_push r v w
      -- new node: (t+1) (b+w) l val wval (r.push v w)
      unfold KDTree.WellCounted
      simp only [KDTree.tokenCount, KDTree.byteSpan, htc, hbc]
      exact ⟨by omega, by omega, hleft, rIH hright⟩

private theorem wc_foldl (items : List (τ × Nat)) (acc : KDTree τ)
    (h : acc.WellCounted) : (items.foldl (fun t p => t.push p.1 p.2) acc).WellCounted := by
  induction items generalizing acc with
  | nil => exact h
  | cons p items ih => exact ih _ (wc_push h p.1 p.2)

theorem wc_ofList (items : List (τ × Nat)) : (KDTree.ofList items).WellCounted :=
  wc_foldl items KDTree.empty (by simp [KDTree.WellCounted])

theorem canonical_wc {tree : KDTree τ} (h : tree.Canonical) : tree.WellCounted := by
  rw [h]; exact wc_ofList _

/-! ## tokenCount and byteSpan from WellCounted -/

theorem tokenCount_eq_of_wc {tree : KDTree τ} (ok : tree.WellCounted) :
    tree.tokenCount = tree.toList.length := by
  induction tree with
  | empty => rfl
  | node t b l v w r lIH rIH =>
    obtain ⟨ht, _, hleft, hright⟩ := ok
    simp only [KDTree.tokenCount, KDTree.toList, List.length_append, List.length_singleton]
    have h1 := lIH hleft
    have h2 := rIH hright
    omega

private theorem natList_sum_append (xs ys : List Nat) :
    (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons h t ih => simp [ih, Nat.add_assoc]

theorem byteSpan_eq_of_wc {tree : KDTree τ} (ok : tree.WellCounted) :
    tree.byteSpan = (tree.toList.map (·.2)).sum := by
  induction tree with
  | empty => rfl
  | node t b l v w r lIH rIH =>
    obtain ⟨_, hb, hleft, hright⟩ := ok
    have hl := lIH hleft
    have hr := rIH hright
    simp only [KDTree.byteSpan, KDTree.toList, List.map_append, List.map_singleton]
    -- goal: b = (l.toList.map (·.2) ++ [w] ++ r.toList.map (·.2)).sum
    rw [show (l.toList.map (·.2) ++ [w] ++ r.toList.map (·.2)) =
            (l.toList.map (·.2) ++ ([w] ++ r.toList.map (·.2))) from List.append_assoc _ _ _]
    rw [natList_sum_append (l.toList.map (·.2)), natList_sum_append [w]]
    have hw : ([w] : List Nat).sum = w := by simp [List.sum]
    omega

/-! ## getByToken? correctness -/

theorem getByToken?_eq_of_wc {tree : KDTree τ} (ok : tree.WellCounted) (i : Nat) :
    tree.getByToken? i = tree.toList[i]? := by
  induction tree generalizing i with
  | empty => rfl
  | node t b l v w r lIH rIH =>
    obtain ⟨_, _, hleft, hright⟩ := ok
    simp only [KDTree.getByToken?, KDTree.toList, tokenCount_eq_of_wc hleft]
    -- Restructure list so getElem?_append splits at l.toList.length
    rw [List.append_assoc, List.singleton_append]
    simp only [List.getElem?_append]
    split
    · exact lIH hleft i
    · rw [List.getElem?_cons]
      split <;> split <;> simp_all [rIH hright, beq_iff_eq] <;> omega

/-! ## getByByte? correctness (the nontrivial byte-index law) -/

/-- Scanning at an offset ≥ the total byte span yields `none`. -/
theorem listGetByByte?_none (items : List (τ × Nat)) (offset : Nat)
    (h : (items.map (·.2)).sum ≤ offset) :
    KDTokens.listGetByByte? items offset = none := by
  induction items generalizing offset with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨v, w⟩ := p
    simp only [KDTokens.listGetByByte?, List.map_cons, List.sum_cons] at *
    split
    · omega
    · exact ih (offset - w) (by omega)

/-- Scanning within the byte span yields `some _`. -/
theorem listGetByByte?_some_of_lt (items : List (τ × Nat)) (offset : Nat)
    (h : offset < (items.map (·.2)).sum) :
    ∃ p, KDTokens.listGetByByte? items offset = some p := by
  induction items generalizing offset with
  | nil => simp at h
  | cons p rest ih =>
    obtain ⟨v, w⟩ := p
    simp only [KDTokens.listGetByByte?, List.map_cons, List.sum_cons] at *
    split
    · exact ⟨_, rfl⟩
    · exact ih (offset - w) (by omega)

/-- `listGetByByte?` on a concatenation. -/
theorem listGetByByte?_append (xs ys : List (τ × Nat)) (offset : Nat) :
    KDTokens.listGetByByte? (xs ++ ys) offset =
      let r := KDTokens.listGetByByte? xs offset
      if r.isSome then r
      else KDTokens.listGetByByte? ys (offset - (xs.map (·.2)).sum) := by
  induction xs generalizing offset with
  | nil => simp [KDTokens.listGetByByte?]
  | cons p rest ih =>
    obtain ⟨v, w⟩ := p
    simp only [List.cons_append, KDTokens.listGetByByte?, List.map_cons, List.sum_cons]
    cases Classical.em (0 < w ∧ offset < w) with
    | inl h => simp [h]
    | inr h =>
      simp only [h, ite_false]
      rw [ih]
      cases Classical.em ((KDTokens.listGetByByte? rest (offset - w)).isSome) with
      | inl h2 => simp [h2]
      | inr h2 =>
        simp only [h2, Bool.false_eq_true, ite_false]
        congr 1; omega

/-- **Byte-index law**: `getByByte?` equals `listGetByByte?` on the denotation. -/
theorem getByByte?_eq_of_wc {tree : KDTree τ} (ok : tree.WellCounted) (offset : Nat) :
    tree.getByByte? offset = KDTokens.listGetByByte? tree.toList offset := by
  induction tree generalizing offset with
  | empty => rfl
  | node t b l v w r lIH rIH =>
    obtain ⟨_, _, hleft, hright⟩ := ok
    simp only [KDTree.getByByte?, KDTree.toList]
    rw [byteSpan_eq_of_wc hleft]
    simp only [lIH hleft, rIH hright]
    rw [show l.toList ++ [(v, w)] ++ r.toList = l.toList ++ ([(v, w)] ++ r.toList) from
          List.append_assoc _ _ _]
    rw [listGetByByte?_append]
    simp only [KDTokens.listGetByByte?]
    set s := (l.toList.map (·.2)).sum
    set rl := KDTokens.listGetByByte? l.toList offset
    cases Classical.em (offset < s) with
    | inl hlt =>
      obtain ⟨p, hp⟩ := listGetByByte?_some_of_lt l.toList offset hlt
      simp only [hlt, ite_true, show rl = some p from hp, Option.isSome]
    | inr hlt =>
      have hge : s ≤ offset := Nat.le_of_not_lt hlt
      have hnone : rl = none := listGetByByte?_none l.toList offset hge
      simp only [hlt, ite_false, hnone, Option.isSome, Bool.false_eq_true, ite_false]
      have key : (0 < w ∧ offset < s + w) = (0 < w ∧ offset - s < w) :=
        propext ⟨fun ⟨hw, hlt⟩ => ⟨hw, by omega⟩, fun ⟨hw, hlt⟩ => ⟨hw, by omega⟩⟩
      rw [key]

end Silmaril.Proofs.Prelude.Tokens.Dual
