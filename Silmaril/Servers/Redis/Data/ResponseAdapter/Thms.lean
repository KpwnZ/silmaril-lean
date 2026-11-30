module

public import Silmaril.Servers.Redis.Data.ResponseAdapter.Defs

public section

namespace Silmaril.Servers.Redis.Data.ResponseAdapter

theorem mapError_injective {Local Shared : Type} {error : Local → Shared}
    (injective : Function.Injective error) :
    Function.Injective (Except.mapError (α := Reply) error) := by
  intro a b eq
  cases a <;> cases b <;> simp_all [Except.mapError]
  exact injective eq

theorem atomic_iff {Req Local Shared : Type} {error : Local → Shared}
    (injective : Function.Injective error) (step : State.Atomic Store Req (Except Local Reply))
    (store next : Store) (request : Req) (reply : Except Local Reply) :
    atomic error step store request (reply.mapError error) next ↔ step store request reply next :=
  ⟨fun ⟨_, h, same⟩ => mapError_injective injective same ▸ h, fun h => ⟨reply, h, rfl⟩⟩

end Silmaril.Servers.Redis.Data.ResponseAdapter
