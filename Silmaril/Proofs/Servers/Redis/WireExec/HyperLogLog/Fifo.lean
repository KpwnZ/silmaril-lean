module

public import Silmaril.Servers.Redis.WireExec.HyperLogLog.Defs
import Silmaril.Servers.Redis.WireHistory.HyperLogLog.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.WireExec.HyperLogLog

open Silmaril.Servers Silmaril.Servers.Redis
open WireExec.HyperLogLog (Request Response)
open WireHistory.HyperLogLog (pfaddStep)

theorem pfadd_slot_iff (limits : Data.Limits) (sparseMaxBytes : Nat) (initial final : Data.Store)
    (front suffix : List (State.Op Request Response))
    (id : Nat) (request : Data.HyperLogLog.Command) (reply : Response) :
    State.Legal (WireHistory.HyperLogLog.atomic limits sparseMaxBytes) initial (front ++ ⟨id, .inr request, reply⟩ :: suffix) final ↔
      ∃ before after, State.Legal (WireHistory.HyperLogLog.atomic limits sparseMaxBytes) initial front before ∧
        pfaddStep limits sparseMaxBytes before request = some (reply, after) ∧
        State.Legal (WireHistory.HyperLogLog.atomic limits sparseMaxBytes) after suffix final := by
  induction front generalizing initial with
  | nil =>
    simp [State.Legal, ← WireHistory.HyperLogLog.pfadd_response_iff,
      WireHistory.HyperLogLog.observedStep_eq]
  | cons op front ih =>
    constructor
    · rintro ⟨next, step, run⟩
      obtain ⟨before, after, lead, pfadd, tail⟩ := (ih next).mp run
      exact ⟨before, after, ⟨next, step, lead⟩, pfadd, tail⟩
    · rintro ⟨before, after, ⟨next, step, lead⟩, pfadd, tail⟩
      exact ⟨next, step, (ih next).mpr ⟨before, after, lead, pfadd, tail⟩⟩

end Silmaril.Proofs.Servers.Redis.WireExec.HyperLogLog
