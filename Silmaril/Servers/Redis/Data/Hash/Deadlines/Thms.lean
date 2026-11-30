module

public import Silmaril.Servers.Redis.Data.Hash.Deadlines.Defs
import Silmaril.Proofs.Servers.Redis.Data.Hash.Deadlines.Basic

public section

namespace Silmaril.Servers.Redis.Data.Hash.Deadlines

/-- HGET never returns the value of a stored stale field and removes it. -/
theorem hget_expired (now : Nat) (fields : Fields) (field : Bytes) (binding : Binding)
    (found : fields.get field = some binding) (expired : binding.expired now = true) :
    let (response, next) := step now (.hash fields) (.hget field)
    response = .ok .null ∧ next.get field = none :=
  Proofs.Servers.Redis.Data.Hash.Deadlines.hget_expired now fields field binding found expired

/-- All four TTL queries hide stale deadlines without collecting them. -/
theorem ttl_expired (now : Nat) (base : TimeBase) (unit : TimeUnit) (fields : Fields)
    (field : Bytes) (binding : Binding) (deadline : Deadline)
    (found : fields.get field = some binding) (timed : binding.deadline = some deadline)
    (expired : deadline.val < now) :
    ttlField now base unit fields field = .integer (-2) := by
  simp [ttlField, found, timed, expired]

theorem ttl_preserves_slot (now : Nat) (slot : Slot) (base : TimeBase) (unit : TimeUnit)
    (first : Bytes) (more : List Bytes) :
    (step now slot (.ttl base unit first more)).2 = slot := by
  cases slot <;> rfl

/-- An admitted immediate deletion reports 2 on its first slot and -2 on
the repeated slot. -/
theorem expire_duplicate_deletion (now deadline : Nat) (bound : deadline ≤ maxDeadline)
    (condition : Condition) (fields : Fields) (field : Bytes) (binding : Binding)
    (found : fields.get field = some binding) (allowed : condition.allows binding.deadline deadline = true)
    (past : deadline ≤ now) :
    runFields (expireField now deadline bound condition) fields [field, field] =
      ([.integer 2, .integer (-2)], fields.erase field) :=
  Proofs.Servers.Redis.Data.Hash.Deadlines.expire_duplicate_deletion
    now deadline bound condition fields field binding found allowed past

/-- Installing the outcome in the shared store affects only the selected key. -/
theorem step_key_frame (now : Nat) (slot : Slot) (command : Command)
    (store : Store) (key other : Key) (different : other ≠ key) :
    (step now slot command).2.install store key other = store other := by
  simp [Slot.install, Store.write, different]

/-- When the selected field needs no cleanup, replies and projected stores
agree with the existing HGET handler, including absence and wrong type. -/
theorem hget_agrees (now : Nat) (slot : Slot) (store : Store) (key : Key) (field : Bytes)
    (live : ∀ binding, slot.get field = some binding → binding.expired now = false) :
    (let (response, next) := step now slot (.hget field)
     response.map (fun reply => (Hash.ReplySpec.exact reply, next.install store key))) =
      Hash.execute (slot.install store key) (.hget key field) :=
  Proofs.Servers.Redis.Data.Hash.Deadlines.hget_agrees now slot store key field live

end Silmaril.Servers.Redis.Data.Hash.Deadlines
