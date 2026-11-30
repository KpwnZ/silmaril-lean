module

public import Silmaril.Servers.Redis.WireExec.Foundation.Defs
import Silmaril.Servers.Redis.WireExec.Thms
import Silmaril.Servers.Redis.WireHistory.Foundation.Thms

public section

namespace Silmaril.Servers.Redis.WireExec.Foundation

open Data (Limits)
open Data.AdmissibleHistory (Completed Outcome)
open Data.TypedExec (ActionReply)

theorem decodeClient_iff (log : ClientLog) (decoded : Decoded) :
    decodeClient log = some decoded ↔ Decodes log.client log.bytes log.layout decoded :=
  decodeClientWith_iff WireHistory.Foundation.decodeLog_iff log decoded

/-- A fixed schedule yields the same identified outer log, concrete replies and
entire final store as the typed singleton/FIFO handler. -/
theorem wireReplay_iff (limits : Limits) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → FrameReply) (choices : List Nat) (outcome : Outcome Action ActionReply)
    {history : Completed Action ActionReply} (clean : complete clients reply = some history) :
    wireReplay limits initial clients reply choices outcome ↔
      Data.AdmissibleHistory.replay (atomic limits) initial (history, choices) outcome := by
  simp [wireReplay, wireReplayWith, clean, atomic, WireHistory.Foundation.observedStep_eq]

theorem wireOutcomes_iff (limits : Limits) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → FrameReply) (outcome : Outcome Action ActionReply)
    {history : Completed Action ActionReply} (clean : complete clients reply = some history) :
    (∃ choices, wireReplay limits initial clients reply choices outcome) ↔
      Data.AdmissibleHistory.admissible (atomic limits) initial history outcome :=
  wireOutcomesWith_iff _ _ (WireHistory.Foundation.observedStep_eq limits)
    initial clients reply outcome clean

end Silmaril.Servers.Redis.WireExec.Foundation
