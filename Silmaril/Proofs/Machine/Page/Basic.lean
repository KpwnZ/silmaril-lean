module

public import Silmaril.Machine.Page.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! # Compressed kernel pages: core proofs

Proofs for `Silmaril.Machine.Page.Thms`.

## Contents

* `read_uniform` — `uniform b` reads `b` at every index.
* `mkBranch_read_eq` — `mkBranch l r` reads identically to `branch l r`.
* `read_mkBranch_left` / `right` — corollaries of `mkBranch_read_eq`.
* `read_update_eq` — read-after-write at the updated index returns the written value.
* `read_update_ne` — read-after-write at a different index is unchanged.
* `read_not` / `read_xor` / `read_and` / `read_or` — logical ops are pointwise.
* `compose_read` — decompose/recompose is a semantic identity.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.Page

open Silmaril.Machine.Page

/-! ### Arithmetic helpers -/

/-- `2^(h+1) = 2^h + 2^h`. -/
private lemma two_pow_succ (h : Nat) : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring

/-- The right-half offset `i - 2^h` is in range when `2^h ≤ i < 2^(h+1)`. -/
private lemma sub_lt_two_pow {h i : Nat}
    (hge : 2 ^ h ≤ i) (hlt : i < 2 ^ (h + 1)) : i - 2 ^ h < 2 ^ h := by
  have := two_pow_succ h; omega

/-! ### Basic read lemmas -/

@[simp] theorem read_uniform {h : Nat} (b : UInt8) (i : Nat) :
    (Page.uniform b : Page h).read i = b := rfl

/-- `mkBranch l r` reads byte-for-byte identically to `branch l r`. -/
private lemma mkBranch_read_eq {h : Nat} (l r : Page h) (i : Nat) :
    (Page.mkBranch l r).read i = (Page.branch l r).read i := by
  -- We use `cases` so that `simp only [Page.mkBranch]` fires AFTER the
  -- constructors are known (a plain `simp only` before `match` is a no-op
  -- for abstract `l`/`r` and would leave the if-then-else unexposed).
  cases l with
  | uniform bl =>
    cases r with
    | uniform br =>
      simp only [Page.mkBranch]
      split_ifs with hb
      · have : bl = br := eq_of_beq hb
        subst this; simp [Page.read]
      · rfl
    | branch _ _ => rfl
  | branch _ _ => rfl

/-- Reading `mkBranch l r` with index `i < 2^h` reads from `l`. -/
theorem read_mkBranch_left {h : Nat} (l r : Page h) (i : Nat) (hi : i < 2 ^ h) :
    (Page.mkBranch l r).read i = l.read i := by
  -- After mkBranch_read_eq the goal is (branch l r).read i = l.read i.
  -- simp [Page.read, hi] unfolds the branch case and uses hi to close the if.
  rw [mkBranch_read_eq]; simp [Page.read, hi]

/-- Reading `mkBranch l r` with index `2^h ≤ i` reads from `r`. -/
theorem read_mkBranch_right {h : Nat} (l r : Page h) (i : Nat) (hge : 2 ^ h ≤ i) :
    (Page.mkBranch l r).read i = r.read (i - 2 ^ h) := by
  rw [mkBranch_read_eq]
  simp only [Page.read]
  split_ifs with hlt
  · exact absurd hlt (Nat.not_lt.mpr hge)
  · rfl

/-! ### Read-after-update -/

/-- The updated byte reads back correctly. -/
theorem read_update_eq : ∀ {h : Nat} (p : Page h) (i : Nat), i < 2 ^ h →
    ∀ (v : UInt8), (p.update i v).read i = v := by
  intro h
  induction h with
  | zero =>
    intro p i hi v
    simp only [Nat.pow_zero] at hi
    -- i < 1 so i = 0
    have hi0 : i = 0 := by omega
    subst hi0
    cases p with
    -- Page.read is not needed explicitly: @[simp] read_uniform handles uniform reads.
    | uniform b => simp [Page.update]
  | succ h ih =>
    intro p i hi v
    cases p with
    | uniform b =>
      simp only [Page.update]
      split_ifs with hlt
      · rw [read_mkBranch_left _ _ _ hlt]
        exact ih (.uniform b) i hlt v
      · have hge : 2 ^ h ≤ i := Nat.le_of_not_lt hlt
        rw [read_mkBranch_right _ _ _ hge]
        have hsub : i - 2 ^ h < 2 ^ h := sub_lt_two_pow hge hi
        exact ih (.uniform b) (i - 2 ^ h) hsub v
    | branch l r =>
      simp only [Page.update]
      split_ifs with hlt
      · rw [read_mkBranch_left _ _ _ hlt]
        exact ih l i hlt v
      · have hge : 2 ^ h ≤ i := Nat.le_of_not_lt hlt
        rw [read_mkBranch_right _ _ _ hge]
        have hsub : i - 2 ^ h < 2 ^ h := sub_lt_two_pow hge hi
        exact ih r (i - 2 ^ h) hsub v

/-- A different in-bounds byte is unchanged by an update. -/
theorem read_update_ne : ∀ {h : Nat} (p : Page h) (i j : Nat),
    i < 2 ^ h → j < 2 ^ h → i ≠ j → ∀ (v : UInt8),
    (p.update i v).read j = p.read j := by
  intro h
  induction h with
  | zero =>
    intro p i j hi hj _ v
    simp only [Nat.pow_zero] at hi hj
    -- i < 1 and j < 1, so i = j = 0, contradicting i ≠ j
    omega
  | succ h ih =>
    intro p i j hi hj hij v
    by_cases hlt_i : i < 2 ^ h
    · by_cases hlt_j : j < 2 ^ h
      · -- both in left half: update goes left, read goes left
        cases p with
        | uniform b =>
          simp only [Page.update, ite_eq_left hlt_i]
          rw [read_mkBranch_left _ _ _ hlt_j]
          exact ih (.uniform b) i j hlt_i hlt_j hij v
        | branch l r =>
          simp only [Page.update, ite_eq_left hlt_i]
          rw [read_mkBranch_left _ _ _ hlt_j]
          rw [ih l i j hlt_i hlt_j hij v]
          simp only [Page.read, ite_eq_left hlt_j]
      · -- i in left, j in right: they can't interfere
        have hge_j : 2 ^ h ≤ j := Nat.le_of_not_lt hlt_j
        cases p with
        | uniform b =>
          simp only [Page.update, ite_eq_left hlt_i]
          rw [read_mkBranch_right _ _ _ hge_j]
          simp [Page.read]
        | branch l r =>
          simp only [Page.update, ite_eq_left hlt_i]
          rw [read_mkBranch_right _ _ _ hge_j]
          simp only [Page.read, ite_eq_right (Nat.not_lt.mpr hge_j)]
    · have hge_i : 2 ^ h ≤ i := Nat.le_of_not_lt hlt_i
      by_cases hlt_j : j < 2 ^ h
      · -- i in right, j in left: they can't interfere
        cases p with
        | uniform b =>
          simp only [Page.update, ite_eq_right hlt_i]
          rw [read_mkBranch_left _ _ _ hlt_j]
          simp [Page.read]
        | branch l r =>
          simp only [Page.update, ite_eq_right hlt_i]
          rw [read_mkBranch_left _ _ _ hlt_j]
          simp only [Page.read, ite_eq_left hlt_j]
      · -- both in right half: update goes right, read goes right
        have hge_j : 2 ^ h ≤ j := Nat.le_of_not_lt hlt_j
        have hsub_i : i - 2 ^ h < 2 ^ h := sub_lt_two_pow hge_i hi
        have hsub_j : j - 2 ^ h < 2 ^ h := sub_lt_two_pow hge_j hj
        have hsub_ne : i - 2 ^ h ≠ j - 2 ^ h := by omega
        cases p with
        | uniform b =>
          simp only [Page.update, ite_eq_right hlt_i]
          rw [read_mkBranch_right _ _ _ hge_j]
          rw [ih (.uniform b) (i - 2 ^ h) (j - 2 ^ h) hsub_i hsub_j hsub_ne v]
          simp [Page.read]
        | branch l r =>
          simp only [Page.update, ite_eq_right hlt_i]
          rw [read_mkBranch_right _ _ _ hge_j]
          rw [ih r (i - 2 ^ h) (j - 2 ^ h) hsub_i hsub_j hsub_ne v]
          simp only [Page.read, ite_eq_right (Nat.not_lt.mpr hge_j)]

/-! ### Logical operation pointwise lemmas -/

/-- NOT is pointwise. -/
theorem read_not : ∀ {h : Nat} (p : Page h) (i : Nat), p.not.read i = ~~~(p.read i) := by
  intro h
  induction h with
  | zero =>
    intro p i; cases p with | uniform b => simp [Page.not, Page.read]
  | succ h ih =>
    intro p i
    cases p with
    | uniform b => simp [Page.not, Page.read]
    | branch l r =>
      simp only [Page.not]
      -- Goal: (mkBranch l.not r.not).read i = ~~~((branch l r).read i)
      simp only [Page.read]
      -- Goal: (mkBranch l.not r.not).read i = ~~~(if i < 2^h then l.read i else r.read (i - 2^h))
      split_ifs with hlt
      · rw [read_mkBranch_left _ _ _ hlt]; exact ih l i
      · rw [read_mkBranch_right _ _ _ (Nat.le_of_not_lt hlt)]; exact ih r (i - 2 ^ h)

/-- XOR is pointwise. -/
theorem read_xor : ∀ {h : Nat} (p q : Page h) (i : Nat),
    (Page.xor p q).read i = p.read i ^^^ q.read i := by
  intro h
  induction h with
  | zero =>
    intro p q i
    cases p with | uniform a => cases q with | uniform b =>
      simp [Page.xor, Page.read]
  | succ h ih =>
    intro p q i
    cases p with
    | uniform a =>
      cases q with
      | uniform b => simp [Page.xor, Page.read]
      | branch ql qr =>
        simp only [Page.xor, Page.read]
        split_ifs with hlt
        · rw [read_mkBranch_left _ _ _ hlt]; exact ih (.uniform a) ql i
        · rw [read_mkBranch_right _ _ _ (Nat.le_of_not_lt hlt)]
          exact ih (.uniform a) qr (i - 2 ^ h)
    | branch pl pr =>
      cases q with
      | uniform b =>
        simp only [Page.xor, Page.read]
        split_ifs with hlt
        · rw [read_mkBranch_left _ _ _ hlt]; exact ih pl (.uniform b) i
        · rw [read_mkBranch_right _ _ _ (Nat.le_of_not_lt hlt)]
          exact ih pr (.uniform b) (i - 2 ^ h)
      | branch ql qr =>
        simp only [Page.xor, Page.read]
        split_ifs with hlt
        · rw [read_mkBranch_left _ _ _ hlt]; exact ih pl ql i
        · rw [read_mkBranch_right _ _ _ (Nat.le_of_not_lt hlt)]
          exact ih pr qr (i - 2 ^ h)

/-- AND is pointwise. -/
theorem read_and : ∀ {h : Nat} (p q : Page h) (i : Nat),
    (Page.and p q).read i = p.read i &&& q.read i := by
  intro h
  induction h with
  | zero =>
    intro p q i
    cases p with | uniform a => cases q with | uniform b => simp [Page.and, Page.read]
  | succ h ih =>
    intro p q i
    cases p with
    | uniform a =>
      cases q with
      | uniform b => simp [Page.and, Page.read]
      | branch ql qr =>
        simp only [Page.and, Page.read]
        split_ifs with hlt
        · rw [read_mkBranch_left _ _ _ hlt]; exact ih (.uniform a) ql i
        · rw [read_mkBranch_right _ _ _ (Nat.le_of_not_lt hlt)]
          exact ih (.uniform a) qr (i - 2 ^ h)
    | branch pl pr =>
      cases q with
      | uniform b =>
        simp only [Page.and, Page.read]
        split_ifs with hlt
        · rw [read_mkBranch_left _ _ _ hlt]; exact ih pl (.uniform b) i
        · rw [read_mkBranch_right _ _ _ (Nat.le_of_not_lt hlt)]
          exact ih pr (.uniform b) (i - 2 ^ h)
      | branch ql qr =>
        simp only [Page.and, Page.read]
        split_ifs with hlt
        · rw [read_mkBranch_left _ _ _ hlt]; exact ih pl ql i
        · rw [read_mkBranch_right _ _ _ (Nat.le_of_not_lt hlt)]
          exact ih pr qr (i - 2 ^ h)

/-- OR is pointwise. -/
theorem read_or : ∀ {h : Nat} (p q : Page h) (i : Nat),
    (Page.or p q).read i = p.read i ||| q.read i := by
  intro h
  induction h with
  | zero =>
    intro p q i
    cases p with | uniform a => cases q with | uniform b => simp [Page.or, Page.read]
  | succ h ih =>
    intro p q i
    cases p with
    | uniform a =>
      cases q with
      | uniform b => simp [Page.or, Page.read]
      | branch ql qr =>
        simp only [Page.or, Page.read]
        split_ifs with hlt
        · rw [read_mkBranch_left _ _ _ hlt]; exact ih (.uniform a) ql i
        · rw [read_mkBranch_right _ _ _ (Nat.le_of_not_lt hlt)]
          exact ih (.uniform a) qr (i - 2 ^ h)
    | branch pl pr =>
      cases q with
      | uniform b =>
        simp only [Page.or, Page.read]
        split_ifs with hlt
        · rw [read_mkBranch_left _ _ _ hlt]; exact ih pl (.uniform b) i
        · rw [read_mkBranch_right _ _ _ (Nat.le_of_not_lt hlt)]
          exact ih pr (.uniform b) (i - 2 ^ h)
      | branch ql qr =>
        simp only [Page.or, Page.read]
        split_ifs with hlt
        · rw [read_mkBranch_left _ _ _ hlt]; exact ih pl ql i
        · rw [read_mkBranch_right _ _ _ (Nat.le_of_not_lt hlt)]
          exact ih pr qr (i - 2 ^ h)

/-! ### Decompose / recompose semantic roundtrip -/

/-- `left` reads as the left half of a `Page (h + 1)`. -/
theorem read_left {h : Nat} (p : Page (h + 1)) (i : Nat) (hi : i < 2 ^ h) :
    p.left.read i = p.read i := by
  cases p with
  | uniform b => simp [Page.left, Page.read]
  | branch l r => simp [Page.left, Page.read, ite_eq_left hi]

/-- `right` reads as the right half of a `Page (h + 1)`. -/
theorem read_right {h : Nat} (p : Page (h + 1)) (i : Nat) (hge : 2 ^ h ≤ i) :
    p.right.read (i - 2 ^ h) = p.read i := by
  cases p with
  | uniform b => simp [Page.right, Page.read]
  | branch l r => simp [Page.right, Page.read, ite_eq_right (Nat.not_lt.mpr hge)]

/-- Decomposing and recomposing is a semantic identity: every byte is preserved. -/
theorem compose_read {h : Nat} (p : Page (h + 1)) (i : Nat) (_ : i < 2 ^ (h + 1)) :
    (Page.compose p.left p.right).read i = p.read i := by
  unfold Page.compose
  by_cases hlt : i < 2 ^ h
  · rw [read_mkBranch_left _ _ _ hlt, read_left p i hlt]
  · have hge : 2 ^ h ≤ i := Nat.le_of_not_lt hlt
    rw [read_mkBranch_right _ _ _ hge, read_right p i hge]

end Silmaril.Proofs.Machine.Page
