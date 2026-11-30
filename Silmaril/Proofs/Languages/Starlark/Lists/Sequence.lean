module

public import Silmaril.Languages.Starlark.Lists.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists

open Silmaril.Languages.Starlark.Lists

theorem checkedRepeatCount_ok_bound {size : Nat} {count : Int} {copies : Nat}
    (checked : checkedRepeatCount size count = .ok copies) :
    size * copies ≤ sequenceSizeLimit := by
  unfold checkedRepeatCount at checked
  split at checked
  · simp_all
  · split at checked
    · cases checked
    · unfold checkSequenceSize at checked
      split at checked
      · cases checked
        assumption
      · cases checked

theorem repeatFields_length {α : Type} (fields : List α) (copies : Nat) :
    (repeatFields fields copies).length = fields.length * copies := by
  induction copies with
  | zero => simp [repeatFields]
  | succ n ih =>
    change (fields ++ repeatFields fields n).length = _
    simp [ih, Nat.mul_succ, Nat.add_comm]

theorem concatenateContainers_of_fields {elements : Address → Meaning (List Value)}
    (pack : List Value → Meaning Value) (left right : Address) (state : State) (lhs rhs : List Value)
    (readLeft : elements left state = .ok lhs state) (readRight : elements right state = .ok rhs state) :
    concatenateContainers elements pack left right state =
      if lhs.length + rhs.length ≤ sequenceSizeLimit then pack (lhs ++ rhs) state
      else .error (.sequenceSizeLimit (lhs.length + rhs.length)) state := by
  by_cases bounded : lhs.length + rhs.length ≤ sequenceSizeLimit <;>
    simp [concatenateContainers, bind, EStateM.bind, readLeft, readRight, checkSequenceSize, bounded,
      fromExcept, pure, EStateM.pure, throw, MonadExcept.throw]
  rfl

theorem repeatContainer_of_fields {elements : Address → Meaning (List Value)}
    (pack : List Value → Meaning Value) (address : Address) (count : Int) (state : State) (fields : List Value)
    (read : elements address state = .ok fields state) :
    repeatContainer elements pack address count state =
      match checkedRepeatCount fields.length count with
      | .ok copies => pack (repeatFields fields copies) state
      | .error error => .error error state := by
  cases checked : checkedRepeatCount fields.length count <;>
    simp [repeatContainer, bind, EStateM.bind, read, checked, fromExcept, pure, EStateM.pure,
      throw, MonadExcept.throw]
  rfl

end Silmaril.Proofs.Languages.Starlark.Lists
