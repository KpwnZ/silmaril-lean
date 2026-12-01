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
    · simp only [KDTree.toList]
      rw [rIH]
      simp [List.append_assoc]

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
    · exact ⟨by simp [KDTree.tokenCount]; omega,
               by simp [KDTree.byteSpan]; omega,
               ok, trivial⟩
    · obtain ⟨ht, hb, hleft, hright⟩ := ok
      exact ⟨by rw [tokenCount_push]; simp [KDTree.tokenCount]; omega,
               by rw [byteSpan_push]; simp [KDTree.byteSpan]; omega,
               hleft, rIH hright⟩

private theorem wc_foldl (items : List (τ × Nat)) (acc : KDTree τ)
    (h : acc.WellCounted) : (items.foldl (fun t p => t.push p.1 p.2) acc).WellCounted := by
  induction items generalizing acc with
  | nil => exact h
  | cons p items ih => exact ih (wc_push h p.1 p.2)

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
    simp only [KDTree.toList, List.map_append, List.map_singleton]
    rw [natList_sum_append, natList_sum_append]
    simp only [List.sum_singleton]
    rw [hb, lIH hleft, rIH hright]

/-! ## getByToken? correctness -/

theorem getByToken?_eq_of_wc {tree : KDTree τ} (ok : tree.WellCounted) (i : Nat) :
    tree.getByToken? i = tree.toList[i]? := by
  induction tree generalizing i with
  | empty => rfl
  | node t b l v w r lIH rIH =>
    obtain ⟨_, _, hleft, hright⟩ := ok
    simp only [KDTree.getByToken?, KDTree.toList, tokenCount_eq_of_wc hleft,
               List.getElem?_append]
    split
    · exact lIH hleft i
    · rw [show ([(v, w)] ++ r.toList)[i - l.toList.length]? =
              ((v, w) :: r.toList)[i - l.toList.length]? from rfl]
      rw [List.getElem?_cons]
      split <;> split <;> simp_all [rIH hright, beq_iff_eq] <;> omega

/-! ## getByByte? correctness (the nontrivial byte-index law)

We prove `getByByte? tree offset = listGetByByte? tree.toList offset` for any
well-counted tree.  The key list lemmas are:

1. `listGetByByte?_none` — scanning past the byte span yields `none`.
2. `listGetByByte?_some_of_lt` — scanning within the byte span yields `some _`.
3. `listGetByByte?_append` — scan decomposition at a list split point.

From these we deduce `getByByte?_eq_of_wc` by structural induction, using
`byteSpan_eq_of_wc` to relate cached spans to the list sums. -/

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
    · exact ih (by omega)

/-- Scanning within the byte span yields `some _`.
The positive-width tokens partition `[0, sum)`, so every offset in range is covered. -/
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
    · -- ¬(0 < w ∧ offset < w): either w = 0 or w ≤ offset
      apply ih; omega

/-- `listGetByByte?` on a concatenation: if `xs` returns something, that result stands;
otherwise the scan continues on `ys` with the offset shifted by `xs`'s byte span. -/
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
    split
    · simp
    · rw [ih]; split
      · simp
      · congr 1; omega

/-- **Byte-index law**: `getByByte?` equals `listGetByByte?` on the denotation. -/
theorem getByByte?_eq_of_wc {tree : KDTree τ} (ok : tree.WellCounted) (offset : Nat) :
    tree.getByByte? offset = KDTokens.listGetByByte? tree.toList offset := by
  induction tree generalizing offset with
  | empty => rfl
  | node t b l v w r lIH rIH =>
    obtain ⟨_, _, hleft, hright⟩ := ok
    -- Substitute IHs and cached byte-span equality
    simp only [KDTree.getByByte?, KDTree.toList, byteSpan_eq_of_wc hleft,
               lIH hleft, rIH hright]
    -- Goal: (if offset < s then rl else if 0 < w ∧ offset < s+w then some (v,w) else rr)
    --     = listGetByByte? (l.toList ++ [(v,w)] ++ r.toList) offset
    -- where s = l.toList.sum, rl = listGetByByte? l.toList offset, rr = listGetByByte? r.toList (...)
    rw [show l.toList ++ [(v, w)] ++ r.toList = l.toList ++ ([(v, w)] ++ r.toList) from
          List.append_assoc _ _ _]
    rw [listGetByByte?_append]
    simp only [KDTokens.listGetByByte?]
    -- Let s := sum of l.toList widths, rl := scan of l.toList at offset
    set s := (l.toList.map (·.2)).sum
    set rl := KDTokens.listGetByByte? l.toList offset
    if hlt : offset < s then
      -- offset < s: rl is some (every offset in [0,s) is covered)
      obtain ⟨p, hp⟩ := listGetByByte?_some_of_lt l.toList offset hlt
      simp only [hlt, ite_true, show rl = some p from hp, Option.isSome]
    else
      -- offset ≥ s: rl is none (offset past the left byte span)
      have hge : s ≤ offset := Nat.le_of_not_lt hlt
      have hnone : rl = none := listGetByByte?_none l.toList offset hge
      simp only [hlt, ite_false, hnone, Option.isSome,
                 Bool.false_eq_true, ite_false]
      -- Both sides now have: if 0 < w ∧ ... then some (v,w) else rr
      -- Conditions differ: LHS uses (offset < s+w), RHS uses (offset-s < w)
      -- These are equivalent when s ≤ offset: replace one with the other and get rfl.
      have key : (0 < w ∧ offset < s + w) = (0 < w ∧ offset - s < w) :=
        propext ⟨fun ⟨hw, hlt⟩ => ⟨hw, by omega⟩, fun ⟨hw, hlt⟩ => ⟨hw, by omega⟩⟩
      rw [key]

end Silmaril.Proofs.Prelude.Tokens.Dual
