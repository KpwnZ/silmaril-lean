module

public import Silmaril.Servers.Redis.Data.Stream.Defs
import Silmaril.Proofs.Servers.Redis.Data.Stream.Basic

public section

namespace Silmaril.Servers.Redis.Data.Stream

theorem Value.valid_empty : Value.empty.Valid := by simp [Value.Valid, Value.empty]

theorem Value.valid_append {value : Value} {entry : Entry} (h : value.Valid)
    (nonzero : compare ID.min entry.id = .lt)
    (advance : compare value.lastGenerated entry.id = .lt) : (value.append entry).Valid :=
  Proofs.Servers.Redis.Data.Stream.valid_append h nonzero advance

theorem Value.valid_erase {value : Value} (h : value.Valid) (ids : List ID) :
    (value.erase ids).Valid :=
  ⟨h.1.filter _, fun item hm => h.2 item (List.mem_filter.mp hm).1⟩

theorem Value.erase_lastGenerated (value : Value) (ids : List ID) :
    (value.erase ids).lastGenerated = value.lastGenerated := rfl

theorem error_preserves_store {store next : Store} {command : Command} {reason : Error}
    (h : step store command = (.error reason, next)) : next = store := by
  cases hx : execute store command with
  | error _ => simpa [step, hx] using (congrArg Prod.snd h).symm
  | ok result => obtain ⟨reply, updated⟩ := result; simp [step, hx] at h

end Silmaril.Servers.Redis.Data.Stream
