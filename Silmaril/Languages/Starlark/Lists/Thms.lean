module

public import Silmaril.Languages.Starlark.Lists.Denotation.Defs
public import Silmaril.Languages.Starlark.Lists.Comparison.Thms
public import Silmaril.Languages.Starlark.Lists.Freeze.Defs
public import Silmaril.Languages.Starlark.Lists.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.Dictionary
import Silmaril.Proofs.Languages.Starlark.Lists.Eval
import Silmaril.Proofs.Languages.Starlark.Lists.Freeze
import Silmaril.Proofs.Languages.Starlark.Lists.Range
import Silmaril.Proofs.Languages.Starlark.Lists.Sequence
import Silmaril.Proofs.Languages.Starlark.Lists.Union

public section

namespace Silmaril.Languages.Starlark.Lists

/-- Evaluation agrees with the denotation on both success and failure states. -/
theorem eval_iff_denote {α : Type} (code : Code α) (state : State) (out : Outcome α) :
    Eval state code out ↔ denote code state = out :=
  ⟨Proofs.Languages.Starlark.Lists.denote_eq_of_eval,
    fun h => h ▸ Proofs.Languages.Starlark.Lists.eval_denote code state⟩

/-- A slice offset maps through its offset descriptor before the original range. -/
theorem RangeValue.slice_atOffset (span offsets : RangeValue) (index : Int) :
    (span.slice offsets).atOffset index = span.atOffset (offsets.atOffset index) := by
  simp only [RangeValue.atOffset, RangeValue.slice, Int.add_mul, Int.mul_assoc, Int.add_assoc]

/-- Congruence and bounds select exactly the integers exposed by valid range offsets. -/
theorem RangeValue.contains_iff (span : RangeValue) (value : Int) :
    span.contains value = true ↔ ∃ offset : Nat, offset < span.length ∧ span.atOffset offset = value :=
  Proofs.Languages.Starlark.Lists.range_contains_iff span value

/-- Freezing is the unique pointwise update prescribed by live graph reachability. -/
theorem freezes_iff_freeze (heap : Heap) (roots : List Address) (after : Heap) :
    Freezes heap roots after ↔ heap.freeze roots = after :=
  ⟨Proofs.Languages.Starlark.Lists.eq_freeze_of_freezes,
    fun h => h ▸ Proofs.Languages.Starlark.Lists.freezes_freeze heap roots⟩

/-- Scalar key encodings agree exactly with language equality, independently of the store. -/
theorem scalar_key_eq_iff_eq (s t : State) (left right : Starlark.Value) :
    s.keyOf (.scalar left) = t.keyOf (.scalar right) ↔
      Starlark.applyBinary .eq left right = .ok (.bool true) :=
  Proofs.Languages.Starlark.Lists.scalar_key_eq_iff_eq s t left right

/-- The equality test used by dictionary lookup agrees with scalar language equality. -/
theorem scalar_key_match_iff_eq {s t : State} {left right : Starlark.Value} {a b : Key}
    (first : s.keyOf (.scalar left) = .ok a) (second : t.keyOf (.scalar right) = .ok b) :
    (a == b) = true ↔ Starlark.applyBinary .eq left right = .ok (.bool true) := by
  simpa only [first, second, Except.ok.injEq, beq_iff_eq] using scalar_key_eq_iff_eq s t left right

/-- An update preserves iteration order and an insertion adds its key at the end. -/
theorem putEntry_keys (entry : Entry) (entries : List Entry) :
    (putEntry entry entries).map Entry.key =
      if (findEntry entry.keyCode entries).isSome then entries.map Entry.key
      else entries.map Entry.key ++ [entry.key] :=
  Proofs.Languages.Starlark.Lists.putEntry_keys entry entries

/-- Freezing preserves key eligibility and the canonical encoding of every key. -/
theorem keyOf_freeze (state : State) (roots : List Value) (value : Value) :
    (state.freeze roots).keyOf value = state.keyOf value :=
  Proofs.Languages.Starlark.Lists.keyOf_freeze state roots value

/-- A frozen cell rejects an edit without inspecting the edit result. -/
theorem editCell_frozen (state : State) (address : Address)
    (edit : Contents → Except Error Contents) {cell : Cell}
    (found : state.heap[address]? = some cell) (frozen : cell.frozen = true) :
    editCell address edit state = .error (.frozen address) state :=
  Proofs.Languages.Starlark.Lists.editCell_frozen state address edit found frozen

/-- Successful count checking bounds the number of result units before copying. -/
theorem checkedRepeatCount_ok_bound {size : Nat} {count : Int} {copies : Nat}
    (checked : checkedRepeatCount size count = .ok copies) :
    size * copies ≤ sequenceSizeLimit :=
  Proofs.Languages.Starlark.Lists.checkedRepeatCount_ok_bound checked

theorem repeatFields_length {α : Type} (fields : List α) (copies : Nat) :
    (repeatFields fields copies).length = fields.length * copies :=
  Proofs.Languages.Starlark.Lists.repeatFields_length fields copies

/-- Concatenation passes the original ordered values to the allocator on
success. An excessive size leaves the reached state untouched. -/
theorem concatenateContainers_of_fields {elements : Address → Meaning (List Value)}
    (pack : List Value → Meaning Value) (left right : Address) (state : State) (lhs rhs : List Value)
    (readLeft : elements left state = .ok lhs state) (readRight : elements right state = .ok rhs state) :
    concatenateContainers elements pack left right state =
      if lhs.length + rhs.length ≤ sequenceSizeLimit then pack (lhs ++ rhs) state
      else .error (.sequenceSizeLimit (lhs.length + rhs.length)) state :=
  Proofs.Languages.Starlark.Lists.concatenateContainers_of_fields pack left right state lhs rhs readLeft readRight

/-- Repetition checks the count before calling the allocator. The copied
fields are the same values from the reached heap, including references. -/
theorem repeatContainer_of_fields {elements : Address → Meaning (List Value)}
    (pack : List Value → Meaning Value) (address : Address) (count : Int) (state : State) (fields : List Value)
    (read : elements address state = .ok fields state) :
    repeatContainer elements pack address count state =
      match checkedRepeatCount fields.length count with
      | .ok copies => pack (repeatFields fields copies) state
      | .error error => .error error state :=
  Proofs.Languages.Starlark.Lists.repeatContainer_of_fields pack address count state fields read

theorem unionEntries_unique (left right : List Entry) (unique : Comparison.UniqueKeyCodes left) :
    Comparison.UniqueKeyCodes (unionEntries left right) :=
  Proofs.Languages.Starlark.Lists.unionEntries_unique left right unique

/-- Union retains every left key in order, then appends right keys absent from the left. -/
theorem unionEntries_keys (left right : List Entry) (unique : Comparison.UniqueKeyCodes right) :
    (unionEntries left right).map Entry.key =
      left.map Entry.key ++ (right.filter fun entry => (findEntry entry.keyCode left).isNone).map Entry.key :=
  Proofs.Languages.Starlark.Lists.unionEntries_keys left right unique

/-- A right hit supplies the value. An overlapping left entry supplies the stored key and code. -/
theorem findEntry_unionEntries (code : Key) (left right : List Entry)
    (unique : Comparison.UniqueKeyCodes right) :
    findEntry code (unionEntries left right) =
      match findEntry code right with
      | none => findEntry code left
      | some entry => some ((findEntry code left).elim entry fun old => { old with value := entry.value }) :=
  Proofs.Languages.Starlark.Lists.findEntry_unionEntries code left right unique

/-- Ordinary union appends a mutable dictionary cell and retains the old heap. -/
theorem unionDict_of_entries (state : State) (left right : Address) (lhs rhs : List Entry)
    (leftRead : dictEntries left state = .ok lhs state) (rightRead : dictEntries right state = .ok rhs state) :
    unionDict left right state =
      .ok (.dict state.heap.size) { state with heap := state.heap.push ⟨.dict (unionEntries lhs rhs), false⟩ } :=
  Proofs.Languages.Starlark.Lists.unionDict_of_entries state left right lhs rhs leftRead rightRead

/-- In-place union checks the left guards and only edits that cell on success. -/
theorem unionDictInPlace_of_entries (state : State) (left right : Address) (lhs rhs : List Entry)
    (frozen : Bool) (leftCell : state.heap[left]? = some ⟨.dict lhs, frozen⟩)
    (rightRead : dictEntries right state = .ok rhs state) :
    unionDictInPlace left right state =
      if frozen then .error (.frozen left) state
      else if state.iterators.contains left then .error (.activeIteration left) state
      else .ok (.dict left) { state with heap := state.heap.setIfInBounds left ⟨.dict (unionEntries lhs rhs), false⟩ } :=
  Proofs.Languages.Starlark.Lists.unionDictInPlace_of_entries state left right lhs rhs frozen leftCell rightRead

end Silmaril.Languages.Starlark.Lists
