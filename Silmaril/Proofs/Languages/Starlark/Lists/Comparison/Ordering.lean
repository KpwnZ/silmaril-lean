module

public import Silmaril.Languages.Starlark.Lists.Comparison.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.Comparison.Agreement

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.Comparison

open Silmaril.Languages
open Silmaril.Languages.Starlark (OrderOp)
open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Comparison

theorem lexicographic_equal_prefix {α : Type} (op : OrderOp)
    (equal order : α → α → Except Error Bool) (xs ys leftTail rightTail : List α)
    (lengths : xs.length = ys.length)
    (prefixEqual : ∀ pair ∈ xs.zip ys, equal pair.1 pair.2 = .ok true) :
    lexicographic op equal order (xs ++ leftTail) (ys ++ rightTail) =
      lexicographic op equal order leftTail rightTail := by
  induction xs generalizing ys with
  | nil =>
    have empty : ys = [] := List.length_eq_zero_iff.mp lengths.symm
    subst ys
    rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at lengths
    | cons y ys =>
      have head := prefixEqual (x, y) (by simp)
      have tail : ∀ pair ∈ xs.zip ys, equal pair.1 pair.2 = .ok true :=
        fun pair member => prefixEqual pair (by simp [member])
      simpa [lexicographic, head] using ih ys (by simpa using lengths) tail

theorem lexicographic_iff {α : Type} (op : OrderOp)
    {equalRule orderRule : α → α → Except Error Bool → Prop}
    {equal order : α → α → Except Error Bool}
    (eqAgree : ∀ x y out, equalRule x y out ↔ equal x y = out)
    (orderAgree : ∀ x y out, orderRule x y out ↔ order x y = out)
    (xs ys : List α) (out : Except Error Bool) :
    Lexicographic op equalRule orderRule xs ys out ↔ lexicographic op equal order xs ys = out := by
  constructor
  · intro ran
    induction ran with
    | sameLength | shorter | longer => rfl
    | failed ran => simp [lexicographic, (eqAgree ..).mp ran]
    | firstDifference eqRan orderRan =>
      simpa [lexicographic, (eqAgree ..).mp eqRan] using (orderAgree ..).mp orderRan
    | continued ran _ ih => simpa [lexicographic, (eqAgree ..).mp ran] using ih
  · intro ran
    subst out
    induction xs generalizing ys with
    | nil =>
      cases ys with
      | nil => exact .sameLength
      | cons y ys => exact .shorter y ys
    | cons x xs ih =>
      cases ys with
      | nil => exact .longer x xs
      | cons y ys =>
        rw [lexicographic]
        cases checked : equal x y with
        | error error => exact .failed ((eqAgree ..).mpr checked)
        | ok flag =>
          cases flag with
          | false => exact .firstDifference ((eqAgree ..).mpr checked) ((orderAgree ..).mpr rfl)
          | true => exact .continued ((eqAgree ..).mpr checked) (ih ys)

theorem orderedAt_iff (heap : Heap) (op : OrderOp) (depth : Nat) (left right : Value)
    (out : Except Error Bool) :
    OrderedAt heap op depth left right out ↔ orderedAt heap op depth left right = out := by
  induction depth generalizing left right out with
  | zero => rfl
  | succ depth ih =>
    rw [OrderedAt, orderedAt]
    cases Pair.ofValues left right with
    | sequences kind a b =>
      cases readLeft : kind.elements heap a with
      | error error => simp [readLeft, bind, Except.bind]
      | ok xs =>
        cases readRight : kind.elements heap b with
        | error error => simp [readLeft, readRight, bind, Except.bind]
        | ok ys =>
          simpa only [readLeft, readRight, bind, Except.bind] using
            lexicographic_iff op (equalAt_iff heap depth) ih xs ys out
    | _ => rfl

theorem tests_iff_evaluate (heap : Heap) (left right : Value) (op : ComparisonOp)
    (out : Except Error Bool) :
    Tests heap left right op out ↔ evaluate heap op left right = out := by
  have eq := equalAt_iff heap defaultDepth left right
  have mem := containsAt_iff heap defaultDepth left right
  constructor
  · intro runs
    cases runs with
    | eq runs => exact (eq _).mp runs
    | ne runs => simp only [evaluate, (eq _).mp runs]
    | mem runs => exact (mem _).mp runs
    | notMem runs => simp only [evaluate, (mem _).mp runs]
    | ordered ran => exact (orderedAt_iff ..).mp ran
  · intro runs
    subst out
    cases op with
    | eq => exact .eq ((eq _).mpr rfl)
    | ne => exact .ne ((eq _).mpr rfl)
    | mem => exact .mem ((mem _).mpr rfl)
    | notMem => exact .notMem ((mem _).mpr rfl)
    | ordered op => exact .ordered ((orderedAt_iff heap op defaultDepth left right _).mpr rfl)

end Silmaril.Proofs.Languages.Starlark.Lists.Comparison
