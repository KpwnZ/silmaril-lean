module

public import Silmaril.Servers.Redis.Data.Hash.CountedDeadlines.Defs
import all Silmaril.Servers.Redis.Data.Hash.Defs

public section

namespace Silmaril.Proofs.Servers.Redis.Data.Hash.CountedDeadlines

open Silmaril.Servers.Redis (Bytes Key)
open Silmaril.Servers.Redis.Data hiding Command step
open Silmaril.Servers.Redis.Data.Hash (Field)
open Silmaril.Servers.Redis.Data.Hash.CountedDeadlines
open Silmaril.Servers.Redis.Data.Hash.Deadlines
  (Binding Fields Slot expireField persistField readField runFields)

private theorem get_erase (fields : Fields) (field other : Bytes) :
    (fields.erase field).get other = if other = field then none else fields.get other := by
  by_cases same : other = field
  · subst other
    simp [Fields.get, Fields.erase]
    exact fun _ _ _ different => Ne.symm different
  · have pred : (fun e : Bytes × Binding =>
          decide (decide (field ≠ e.1) = true ∧ (e.1 == other) = true)) =
        (fun e => e.1 == other) := by
      funext entry
      by_cases equal : entry.1 = other
      · simp [equal, Ne.symm same]
      · simp [equal]
    simp only [Fields.get, Fields.erase, List.find?_filter, pred, ite_eq_right (by exact same)]

private theorem get_put (fields : Fields) (field other : Bytes) (binding : Binding) :
    (fields.put field binding).get other =
      if other = field then some binding else fields.get other := by
  by_cases same : other = field
  · simp [Fields.get, Fields.put, same]
  · simpa [Fields.get, Fields.put, same, Ne.symm same] using
      get_erase fields field other

private theorem read_frame (now : Nat) (fields : Fields) (field other : Bytes)
    (different : other ≠ field) : (readField now fields field).2.get other = fields.get other := by
  cases found : fields.get field with
  | none => simp [readField, found]
  | some binding =>
    cases expired : binding.expired now <;> simp [readField, found, expired, get_erase, different]

private theorem expire_frame (now : Nat) (time : Timestamp) (fields : Fields) (field other : Bytes)
    (different : other ≠ field) :
    (expireField now time.val time.property .always fields field).2.get other = fields.get other := by
  unfold expireField
  split
  · rfl
  · simp only [Hash.Deadlines.Condition.allows, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split <;> simp [get_erase, get_put, different]

private theorem persist_frame (now : Nat) (fields : Fields) (field other : Bytes)
    (different : other ≠ field) : (persistField now fields field).2.get other = fields.get other := by
  unfold persistField
  split
  · rfl
  · split
    · rfl
    · split <;> simp [get_put, different]

private theorem get_frame (now : Nat) (option : GetOption) (fields : Fields)
    (field other : Bytes) (different : other ≠ field) :
    (getField now option fields field).2.get other = fields.get other := by
  have read := read_frame now fields field other different
  unfold getField
  cases reply : (readField now fields field).1 <;>
    simp only [reply] <;> try exact read
  cases option with
  | persist => exact (persist_frame now _ field other different).trans read
  | pxat time => exact (expire_frame now time _ field other different).trans read

private theorem run_frame (visit : Fields → Bytes → Reply × Fields) (other : Bytes)
    (frame : ∀ fields field, other ≠ field → (visit fields field).2.get other = fields.get other)
    (fields : Fields) (selected : List Bytes) (absent : other ∉ selected) :
    (runFields visit fields selected).2.get other = fields.get other := by
  induction selected generalizing fields with
  | nil => rfl
  | cons field more ih =>
    simp only [List.mem_cons, not_or] at absent
    exact (ih _ absent.2).trans (frame fields field absent.1)

private theorem check_frame (now : Nat) (expectPresent : Bool) (fields : Fields)
    (requested : List Field) (other : Bytes) (absent : other ∉ requested.map Prod.fst) :
    (precheck now expectPresent fields requested).2.get other = fields.get other := by
  induction requested generalizing fields with
  | nil => rfl
  | cons entry more ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    simp only [precheck]
    split
    · exact (ih _ absent.2).trans (read_frame now fields entry.1 other absent.1)
    · exact read_frame now fields entry.1 other absent.1

private theorem set_frame (now : Nat) (option : SetOption) (fields : Fields) (requested : List Field)
    (other : Bytes) (absent : other ∉ requested.map Prod.fst) :
    (requested.foldl (setField now option) fields).get other = fields.get other := by
  induction requested generalizing fields with
  | nil => rfl
  | cons entry more ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    simp only [List.foldl_cons, ih _ absent.2, setField]
    cases option with
    | keepTTL => simp [get_put, absent.1]
    | pxat time => rw [expire_frame now time _ _ _ absent.1, get_put, ite_eq_right absent.1]

theorem step_field_frame (now : Nat) (slot : Slot) (command : Command)
    (other : Bytes) (absent : other ∉ command.selects) :
    (step now slot command).2.get other = slot.get other := by
  cases slot with
  | other => rfl
  | hash fields =>
    cases command with
    | hgetex option first more =>
      exact run_frame _ other (fun f name => get_frame now option f name other) fields _ absent
    | hsetex condition option first more =>
      change other ∉ (first :: more).map Prod.fst at absent
      have checked : (checkCondition now condition fields (first :: more)).2.get other =
          fields.get other := by
        cases condition
        · rfl
        · exact check_frame now false fields _ other absent
        · exact check_frame now true fields _ other absent
      simp only [step]
      split
      · exact (set_frame now option _ _ other absent).trans checked
      · exact checked

private theorem read_live (now : Nat) (fields : Fields) (field : Bytes) :
    (readField now fields field).1 = (liveValue now fields field).elim .null .bulk := by
  cases found : fields.get field with
  | none => simp [readField, liveValue, found]
  | some binding =>
    cases expired : binding.expired now <;> simp [readField, liveValue, found, expired]

private theorem read_preserves_live (now : Nat) (fields : Fields) (field other : Bytes) :
    liveValue now (readField now fields field).2 other = liveValue now fields other := by
  unfold liveValue
  by_cases same : other = field
  · subst other
    cases found : fields.get field with
    | none => simp [readField, found]
    | some binding =>
      cases expired : binding.expired now <;> simp [readField, found, expired, get_erase]
  · rw [read_frame now fields field other same]

private theorem precheck_original (now : Nat) (expectPresent : Bool) (fields : Fields)
    (requested : List Field) :
    (precheck now expectPresent fields requested).1 =
      requested.all (fun entry => (liveValue now fields entry.1).isSome == expectPresent) := by
  induction requested generalizing fields with
  | nil => rfl
  | cons entry more ih =>
    have present : isBulk (readField now fields entry.1).1 =
        (liveValue now fields entry.1).isSome := by
      rw [read_live]
      cases liveValue now fields entry.1 <;> rfl
    simp only [precheck, List.all_cons]
    rw [present]
    cases ((liveValue now fields entry.1).isSome == expectPresent)
    · simp
    · simp [ih, read_preserves_live]

theorem check_original (now : Nat) (condition : Hash.Counted.Condition) (fields : Fields)
    (requested : List Field) :
    (checkCondition now condition fields requested).1 =
      match condition with
      | .unconditional => true
      | .fnx => requested.all fun entry => (liveValue now fields entry.1).isNone
      | .fxx => requested.all fun entry => (liveValue now fields entry.1).isSome := by
  cases condition with
  | unconditional => rfl
  | fnx => simp [checkCondition, precheck_original, Option.not_isSome]
  | fxx => simp [checkCondition, precheck_original]

theorem hgetex_duplicate_immediate (now : Nat) (time : Timestamp) (fields : Fields)
    (field : Bytes) (binding : Binding) (found : fields.get field = some binding)
    (live : binding.expired now = false) (past : time.val ≤ now) :
    step now (.hash fields) (.hgetex (.pxat time) field [field]) =
      (.ok (.array [.bulk binding.value, .null]), .hash (fields.erase field)) := by
  simp [step, runFields, getField, readField, found, live, expireField, past,
    Hash.Deadlines.Condition.allows, get_erase]

end Silmaril.Proofs.Servers.Redis.Data.Hash.CountedDeadlines
