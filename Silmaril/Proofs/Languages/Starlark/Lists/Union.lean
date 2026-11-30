module

public import Silmaril.Languages.Starlark.Lists.Comparison.Thms
public import Silmaril.Languages.Starlark.Lists.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.Dictionary

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Comparison (UniqueKeyCodes uniqueKeyCodes_putEntry)

private theorem findEntry_putEntry_other (code : Key) (entry : Entry) (entries : List Entry)
    (different : entry.keyCode ≠ code) :
    findEntry code (putEntry entry entries) = findEntry code entries := by
  induction entries with
  | nil => simp [findEntry, putEntry, beq_iff_eq, different]
  | cons first rest ih =>
    by_cases replaced : first.keyCode = entry.keyCode
    · simp [findEntry, putEntry, beq_iff_eq, replaced, different]
    · simp [findEntry] at ih
      simp [findEntry, putEntry, beq_iff_eq, replaced, List.find?_cons, ih]

private theorem findEntry_putEntry_same (entry : Entry) (entries : List Entry) :
    findEntry entry.keyCode (putEntry entry entries) =
      some ((findEntry entry.keyCode entries).elim entry fun old => { old with value := entry.value }) := by
  induction entries with
  | nil => simp [findEntry, putEntry]
  | cons first rest ih =>
    by_cases same : first.keyCode = entry.keyCode
    · simp [findEntry, putEntry, same]
    · simp [findEntry] at ih
      simp [findEntry, putEntry, beq_iff_eq, same, ih]

theorem unionEntries_unique (left right : List Entry) (unique : UniqueKeyCodes left) :
    UniqueKeyCodes (unionEntries left right) := by
  induction right generalizing left with
  | nil => exact unique
  | cons entry rest ih =>
    exact ih _ (uniqueKeyCodes_putEntry entry left unique)

theorem unionEntries_keys (left right : List Entry) (unique : UniqueKeyCodes right) :
    (unionEntries left right).map Entry.key =
      left.map Entry.key ++ (right.filter fun entry => (findEntry entry.keyCode left).isNone).map Entry.key := by
  induction right generalizing left with
  | nil => simp [unionEntries]
  | cons entry rest ih =>
    obtain ⟨different, tailUnique⟩ := List.pairwise_cons.mp unique
    have filtered :
        (rest.filter fun row => (findEntry row.keyCode (putEntry entry left)).isNone) =
          rest.filter fun row => (findEntry row.keyCode left).isNone :=
      List.filter_congr fun row present => by
        rw [findEntry_putEntry_other _ _ _ (different row present)]
    change (unionEntries (putEntry entry left) rest).map Entry.key = _
    rw [ih _ tailUnique, filtered, putEntry_keys]
    cases found : findEntry entry.keyCode left <;> simp [found, List.append_assoc]

theorem findEntry_unionEntries (code : Key) (left right : List Entry) (unique : UniqueKeyCodes right) :
    findEntry code (unionEntries left right) =
      match findEntry code right with
      | none => findEntry code left
      | some entry => some ((findEntry code left).elim entry fun old => { old with value := entry.value }) := by
  induction right generalizing left with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨different, tailUnique⟩ := List.pairwise_cons.mp unique
    change findEntry code (unionEntries (putEntry entry left) rest) = _
    rw [ih _ tailUnique]
    by_cases atHead : entry.keyCode = code
    · subst code
      have missing : findEntry entry.keyCode rest = none :=
        List.find?_eq_none.mpr fun row present same =>
          different row present (beq_iff_eq.mp same).symm
      rw [missing, findEntry_putEntry_same]
      simp [findEntry]
    · rw [findEntry_putEntry_other _ _ _ atHead]
      simp [findEntry, beq_iff_eq, atHead]

theorem unionDict_of_entries (state : State) (left right : Address) (lhs rhs : List Entry)
    (leftRead : dictEntries left state = .ok lhs state) (rightRead : dictEntries right state = .ok rhs state) :
    unionDict left right state =
      .ok (.dict state.heap.size) { state with heap := state.heap.push ⟨.dict (unionEntries lhs rhs), false⟩ } := by
  simp [unionDict, bind, EStateM.bind, leftRead, rightRead, allocateDict]

theorem unionDictInPlace_of_entries (state : State) (left right : Address) (lhs rhs : List Entry)
    (frozen : Bool) (leftCell : state.heap[left]? = some ⟨.dict lhs, frozen⟩)
    (rightRead : dictEntries right state = .ok rhs state) :
    unionDictInPlace left right state =
      if frozen then .error (.frozen left) state
      else if state.iterators.contains left then .error (.activeIteration left) state
      else .ok (.dict left) { state with heap := state.heap.setIfInBounds left ⟨.dict (unionEntries lhs rhs), false⟩ } := by
  cases frozen <;> by_cases active : left ∈ state.iterators <;>
    simp [unionDictInPlace, editCell, getCell, leftCell, rightRead, active,
      bind, EStateM.bind, Contents.sameMutableKind, Outcome.resume, pure, EStateM.pure]

end Silmaril.Proofs.Languages.Starlark.Lists
