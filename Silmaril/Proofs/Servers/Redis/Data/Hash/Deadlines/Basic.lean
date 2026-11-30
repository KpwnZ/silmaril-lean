module

public import Silmaril.Servers.Redis.Data.Hash.Deadlines.Defs
import all Silmaril.Servers.Redis.Data.Hash.Defs

public section

namespace Silmaril.Proofs.Servers.Redis.Data.Hash.Deadlines

open Silmaril.Servers.Redis (Bytes Key)
open Silmaril.Servers.Redis.Data hiding step
open Silmaril.Servers.Redis.Data.Hash.Deadlines

private theorem getField_map (entries : List (Bytes × Binding)) (field : Bytes) :
    Hash.getField (entries.map fun (name, binding) => (name, binding.value)) field =
      ((entries.find? fun entry => entry.1 == field).map Prod.snd).map Binding.value := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    simp only [Hash.getField, List.map_cons, List.find?_cons] at ih ⊢
    by_cases same : (entry.1 == field) = true
    · simp only [same, Option.map_some]
    · simpa only [same, ↓reduceIte] using ih

private theorem erase_get_self (fields : Fields) (field : Bytes) :
    (fields.erase field).get field = none := by
  unfold Fields.erase Fields.get
  have missing : (fields.entries.filter (fun entry => decide (field ≠ entry.1))).find?
      (fun entry => entry.1 == field) = none := by
    apply List.find?_eq_none.mpr
    intro entry member
    have different := of_decide_eq_true (List.mem_filter.mp member).2
    exact fun equal => different (beq_iff_eq.mp equal).symm
  rw [missing]
  rfl

theorem hget_expired (now : Nat) (fields : Fields) (field : Bytes) (binding : Binding)
    (found : fields.get field = some binding) (expired : binding.expired now = true) :
    let (response, next) := step now (.hash fields) (.hget field)
    response = .ok .null ∧ next.get field = none := by
  simp [step, readField, found, expired, Slot.get, erase_get_self]

theorem expire_duplicate_deletion (now deadline : Nat) (bound : deadline ≤ maxDeadline)
    (condition : Condition) (fields : Fields) (field : Bytes) (binding : Binding)
    (found : fields.get field = some binding) (allowed : condition.allows binding.deadline deadline = true)
    (past : deadline ≤ now) :
    runFields (expireField now deadline bound condition) fields [field, field] =
      ([.integer 2, .integer (-2)], fields.erase field) := by
  simp [runFields, expireField, found, allowed, past, erase_get_self]

private theorem hgetOnHash (now : Nat) (fields : Fields) (field : Bytes)
    (live : ∀ binding, fields.get field = some binding → binding.expired now = false) :
    readField now fields field =
      ((Hash.getField fields.plainEntries field).elim Reply.null Reply.bulk, fields) := by
  rw [Fields.plainEntries, getField_map]
  change readField now fields field = (((fields.get field).map Binding.value).elim _ _, fields)
  cases found : fields.get field with
  | none => simp [readField, found]
  | some binding => simp [readField, found, live binding found]

theorem hget_agrees (now : Nat) (slot : Slot) (store : Store) (key : Key) (field : Bytes)
    (live : ∀ binding, slot.get field = some binding → binding.expired now = false) :
    (let (response, next) := step now slot (.hget field)
     response.map (fun reply => (Hash.ReplySpec.exact reply, next.install store key))) =
      Hash.execute (slot.install store key) (.hget key field) := by
  cases slot with
  | other value nonHash =>
    cases value with
    | hash value => exact (nonHash value rfl).elim
    | string bytes | list head tail | memberSet members | sortedSet entries | array slots =>
      simp [step, Hash.execute, Hash.readHash, Hash.lookup, Slot.install, Store.write,
        Slot.project, Except.map, bind, Except.bind]
  | hash fields =>
    change (∀ binding, fields.get field = some binding → binding.expired now = false) at live
    simp only [step, hgetOnHash now fields field live, Hash.execute, Hash.readHash, Hash.lookup]
    simp only [Slot.install, Store.write, Slot.project]
    by_cases empty : fields.plainEntries = []
    · simp [empty, Hash.entries, Hash.fieldReply, Hash.getField, bind, Except.bind,
        pure, Except.pure, Except.map]
    · simp [empty, Hash.entries, Hash.fieldReply, bind, Except.bind,
        pure, Except.pure, Except.map]

end Silmaril.Proofs.Servers.Redis.Data.Hash.Deadlines
