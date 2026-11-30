module

public import Silmaril.Servers.Redis.Data.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Data.ResponseAdapter

/-- Change only the handler error vocabulary. Successful replies, including nested
arrays, and the entire next store pass through the relation unchanged. -/
def atomic {Req Local Shared : Type} (error : Local → Shared)
    (step : State.Atomic Store Req (Except Local Reply)) :
    State.Atomic Store Req (Except Shared Reply) :=
  fun store request reply next =>
    ∃ original, step store request original next ∧ original.mapError error = reply

end Silmaril.Servers.Redis.Data.ResponseAdapter
