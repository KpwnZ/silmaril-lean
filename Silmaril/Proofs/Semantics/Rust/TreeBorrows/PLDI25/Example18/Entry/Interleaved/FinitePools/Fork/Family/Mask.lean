module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Defs

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry.Interleaved.FinitePools (Footprint)
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family

theorem mask_length (plans : Plans) (pool : Pool) :
    (mask plans pool).threads.length = pool.threads.length := List.length_mapIdx

private theorem mask_lookup (plans : Plans) (p : Pool) (i : Nat) :
    (mask plans p).threads[i]? =
      p.threads[i]?.map (fun t => if (pendingAt plans i).isSome then .inr (.val []) else t) :=
  List.getElem?_mapIdx

theorem mask_visible {plans : Plans} (p : Pool) {i : Nat} (visible : pendingAt plans i = none) :
    (mask plans p).threads[i]? = p.threads[i]? := by
  simp [mask_lookup, visible]

theorem mask_hidden {plans : Plans} {p : Pool} {i : Nat} (plan : Plan)
    (pending : pendingAt plans i = some plan) (bound : i < p.threads.length) :
    (mask plans p).threads[i]? = some (.inr (.val [])) := by
  rw [mask_lookup, pending, List.getElem?_eq_some_iff.mpr ⟨bound, rfl⟩]
  rfl

theorem visible_of_running {plans : Plans} {p : Pool} {i : Nat} {e : Source.Expr}
    (found : (mask plans p).threads[i]? = some (.inl e)) : pendingAt plans i = none := by
  cases pending : pendingAt plans i with
  | none => rfl
  | some plan =>
    have bound := (mask_length plans p) ▸ (List.getElem?_eq_some_iff.mp found).1
    rw [mask_hidden plan pending bound] at found
    cases found

theorem mask_replace {plans : Plans} (p : Pool) {i : Nat} (visible : pendingAt plans i = none)
    (next : Thread) (state : Sparse.State) :
    (mask plans p).replace i next state = mask plans (p.replace i next state) := by
  suffices threadList : ((mask plans p).threads.set i next) = (mask plans (p.replace i next state)).threads by
    exact congrArg (fun ts => (⟨ts, state⟩ : Pool)) threadList
  apply List.ext_getElem?
  intro j
  by_cases selected : i = j
  · subst j
    by_cases bound : i < p.threads.length
    · rw [List.getElem?_set_self ((mask_length plans p).symm ▸ bound),
        mask_visible _ visible, Concurrent.Pool.replace, List.getElem?_set_self bound]
    · have past : p.threads.length ≤ i := by omega
      have left : ((mask plans p).threads.set i next).length ≤ i := by simpa [mask_length] using past
      have right : (mask plans (p.replace i next state)).threads.length ≤ i := by
        simpa [mask_length, Concurrent.Pool.replace] using past
      exact (List.getElem?_eq_none left).trans (List.getElem?_eq_none right).symm
  · rw [List.getElem?_set_ne selected, mask_lookup, mask_lookup, Concurrent.Pool.replace,
      List.getElem?_set_ne selected]

theorem at_pending_iff {plans : Plans} {j : Nat} {plan : Plan} :
    pendingAt plans (j + 1) = some plan ↔ plans[j]? = some (some plan) := by
  change plans[j]?.join = some plan ↔ _
  cases atIndex : plans[j]? with
  | none => simp
  | some entry => cases entry <;> simp

theorem clear_selected {plans : Plans} {j : Nat} (bound : j < plans.length) :
    pendingAt (plans.set j none) (j + 1) = none := by
  simp [pendingAt, List.getElem?_set_self bound]

theorem clear_other (plans : Plans) {j i : Nat} (apart : i ≠ j + 1) :
    pendingAt (plans.set j none) i = pendingAt plans i := by
  cases i with
  | zero => rfl
  | succ i =>
    simp [pendingAt, List.getElem?_set_ne (show j ≠ i from fun eq => apart (congrArg Nat.succ eq.symm))]

theorem mask_clear_other (plans : Plans) (p : Pool) {j i : Nat} (apart : i ≠ j + 1) :
    (mask (plans.set j none) p).threads[i]? = (mask plans p).threads[i]? := by
  rw [mask_lookup, mask_lookup, clear_other plans apart]

theorem consume_length (plans : Plans) (j : Nat) :
    (consume plans j).length = plans.length + 1 := by simp [consume]

theorem consume_selected {plans : Plans} {j : Nat} (bound : j < plans.length) :
    (consume plans j)[j]? = some none := by
  rw [consume, List.getElem?_append_left (by simpa using bound), List.getElem?_set_self bound]

theorem consume_child (plans : Plans) (j : Nat) :
    (consume plans j)[plans.length]? = some none := by
  rw [consume, List.getElem?_append_right (by simp)]
  simp

theorem consume_other (plans : Plans) {j k : Nat} (apart : k ≠ j) (old : k < plans.length) :
    (consume plans j)[k]? = plans[k]? := by
  rw [consume, List.getElem?_append_left (by simpa using old), List.getElem?_set_ne apart.symm]

theorem consume_pending_other {plans : Plans} {j k : Nat} {plan : Plan}
    (found : (consume plans j)[k]? = some (some plan)) :
    k ≠ j ∧ plans[k]? = some (some plan) := by
  have bound := (List.getElem?_eq_some_iff.mp found).1
  rw [consume_length] at bound
  by_cases child : k = plans.length
  · subst k
    rw [consume_child] at found
    cases found
  have old : k < plans.length := by omega
  by_cases selected : k = j
  · subst k
    rw [consume_selected old] at found
    cases found
  exact ⟨selected, (consume_other plans selected old).symm.trans found⟩

/-- Appending an ordinary certificate cell leaves every old mask index
alone and exposes the child. -/
theorem mask_append_child {plans : Plans} {p : Pool} (length : p.threads.length = plans.length + 1)
    (j : Nat) (next : Thread) (child : Source.Expr) :
    mask (consume plans j) (replaceAndAppend p (j + 1) next p.state [child]) =
      replaceAndAppend (mask (plans.set j none) p) (j + 1) next p.state [child] := by
  have appendMask (q : Pool) (len : q.threads.length = plans.length + 1) :
      (mask (consume plans j) ⟨q.threads ++ [asThread child], q.state⟩).threads =
        (mask (plans.set j none) q).threads ++ [asThread child] := by
    apply List.ext_getElem?
    intro i
    by_cases old : i < q.threads.length
    · rw [mask_lookup, List.getElem?_append_left old,
        List.getElem?_append_left ((mask_length _ q).symm ▸ old), mask_lookup]
      have same : pendingAt (consume plans j) i = pendingAt (plans.set j none) i := by
        cases i with
        | zero => rfl
        | succ k =>
          have bound : k < (plans.set j none).length := by simp; omega
          simp only [pendingAt, consume, List.getElem?_append_left bound]
      rw [same]
    · by_cases atChild : i = q.threads.length
      · have shown : pendingAt (consume plans j) i = none := by
          rw [atChild, len]
          simp [pendingAt, consume_child]
        rw [mask_visible _ shown, List.getElem?_append_right (by omega),
          List.getElem?_append_right (by rw [mask_length]; omega), mask_length, atChild]
      · have past : q.threads.length + 1 ≤ i := by omega
        have left : (mask (consume plans j) ⟨q.threads ++ [asThread child], q.state⟩).threads.length ≤ i := by
          simpa [mask_length] using past
        have right : ((mask (plans.set j none) q).threads ++ [asThread child]).length ≤ i := by
          simpa [mask_length] using past
        exact (List.getElem?_eq_none left).trans (List.getElem?_eq_none right).symm
  have visible : pendingAt (plans.set j none) (j + 1) = none := by
    by_cases bound : j < plans.length
    · exact clear_selected bound
    · have past : (plans.set j none).length ≤ j := by simpa using Nat.le_of_not_gt bound
      simp [pendingAt, List.getElem?_eq_none past]
  have commutes := mask_replace (p := p) visible next p.state
  have oldLength : (p.replace (j + 1) next p.state).threads.length = plans.length + 1 :=
    List.length_set.trans length
  have threads : (mask (consume plans j) (replaceAndAppend p (j + 1) next p.state [child])).threads =
      ((mask (plans.set j none) p).replace (j + 1) next p.state).threads ++ [asThread child] := by
    rw [commutes]
    exact appendMask _ oldLength
  exact congrArg (fun ts => (⟨ts, p.state⟩ : Pool)) threads

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family
