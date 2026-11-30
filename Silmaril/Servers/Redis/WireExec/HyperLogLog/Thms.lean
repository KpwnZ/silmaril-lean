module

public import Silmaril.Servers.Redis.WireExec.HyperLogLog.Defs
import Silmaril.Proofs.Servers.Redis.WireExec.HyperLogLog.Fifo
import Silmaril.Servers.Redis.WireExec.Thms
import Silmaril.Servers.Redis.WireHistory.HyperLogLog.Thms

public section

namespace Silmaril.Servers.Redis.WireExec.HyperLogLog

open Data (Limits)
open WireHistory (Slot)
open Data.AdmissibleHistory (Completed Outcome)

theorem decodeClient_iff (log : ClientLog) (decoded : Decoded) :
    decodeClient log = some decoded ↔ Decodes log.client log.bytes log.layout decoded :=
  decodeClientWith_iff WireHistory.HyperLogLog.decodeLog_iff log decoded

theorem complete_iff (clients : List ClientLog) (reply : Nat → FrameReply)
    (history : Completed Action ActionReply) :
    complete clients reply = some history ↔
      Clean clients reply ∧ ∃ calls,
        List.Forall₂ (fun log actions => ∃ decoded,
          Decodes log.client log.bytes log.layout decoded ∧ actions = decoded.calls log.client)
          clients calls ∧ history = ⟨calls.flatten, FrameReply.actionReply ∘ reply⟩ :=
  completeWith_iff WireHistory.HyperLogLog.decodeLog_iff clients reply history

/-- A fixed schedule yields the same identified outer log, concrete replies and
entire final store as the typed singleton/FIFO handler. -/
theorem wireReplay_iff (limits : Limits) (sparseMaxBytes : Nat) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → FrameReply) (choices : List Nat) (outcome : Outcome Action ActionReply)
    {history : Completed Action ActionReply} (clean : complete clients reply = some history) :
    wireReplay limits sparseMaxBytes initial clients reply choices outcome ↔
      Data.AdmissibleHistory.replay (atomic limits sparseMaxBytes) initial (history, choices) outcome := by
  simp [wireReplay, wireReplayWith, clean, atomic, WireHistory.HyperLogLog.observedStep_eq]

theorem wireOutcomes_iff (limits : Limits) (sparseMaxBytes : Nat) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → FrameReply) (outcome : Outcome Action ActionReply)
    {history : Completed Action ActionReply} (clean : complete clients reply = some history) :
    (∃ choices, wireReplay limits sparseMaxBytes initial clients reply choices outcome) ↔
      Data.AdmissibleHistory.admissible (atomic limits sparseMaxBytes) initial history outcome :=
  wireOutcomesWith_iff _ _ (WireHistory.HyperLogLog.observedStep_eq limits sparseMaxBytes)
    initial clients reply outcome clean

/-- Expand a replayed EXEC from a decoded client log into its contiguous typed
handler segment, with the framed occurrence IDs, concrete replies and final store. -/
theorem replay_exec {limits : Limits} {sparseMaxBytes : Nat} {initial final : Data.Store} {clients : List ClientLog}
    {reply : Nat → FrameReply} {choices : List Nat} {front back : List (State.Op Action ActionReply)}
    {batch : Batch Request} {replies : List Response} {log : ClientLog}
    {beforeSlots queuedSlots afterSlots : List Slot} {unbatchedBefore unbatchedAfter : History Request}
    (member : log ∈ clients)
    (layout : log.layout = .transaction beforeSlots batch.multi queuedSlots batch.exec afterSlots)
    (source : Decodes log.client log.bytes
      (.transaction beforeSlots batch.multi queuedSlots batch.exec afterSlots)
      ⟨unbatchedBefore, some batch, unbatchedAfter⟩)
    (h : wireReplay limits sparseMaxBytes initial clients reply choices
      (front ++ ⟨batch.exec.id, .exec batch.fifo, .exec replies⟩ :: back, final)) :
    reply batch.multi.id = .multiOK ∧ (∀ slot ∈ queuedSlots, reply slot.id = .queued) ∧
      reply batch.exec.id = .exec replies ∧
      ∃ before after, State.Legal (atomic limits sparseMaxBytes) initial front before ∧
        (batch.occurrences replies).map Prod.fst = queuedSlots.map Slot.id ∧
        ((batch.occurrences replies).map Prod.snd).map State.Op.req = batch.fifo ∧
        ((batch.occurrences replies).map Prod.snd).map State.Op.resp = replies ∧
        State.Legal (WireHistory.HyperLogLog.atomic limits sparseMaxBytes) before
          ((batch.occurrences replies).map Prod.snd) after ∧
        State.Legal (atomic limits sparseMaxBytes) after back final :=
  replay_execWith WireHistory.HyperLogLog.decodeLog_iff (WireHistory.HyperLogLog.observedStep_eq limits sparseMaxBytes)
    member layout source h

/-- In the expanded FIFO, PFADD validates against the store left by the preceding slots.
Its exact local result determines the reply and the store passed to the suffix. -/
theorem pfadd_slot_iff (limits : Limits) (sparseMaxBytes : Nat) (initial final : Data.Store)
    (front suffix : List (State.Op Request Response))
    (id : Nat) (request : Data.HyperLogLog.Command) (reply : Response) :
    State.Legal (WireHistory.HyperLogLog.atomic limits sparseMaxBytes) initial
      (front ++ ⟨id, .inr request, reply⟩ :: suffix) final ↔
      ∃ before after, State.Legal (WireHistory.HyperLogLog.atomic limits sparseMaxBytes) initial front before ∧
        WireHistory.HyperLogLog.pfaddStep limits sparseMaxBytes before request = some (reply, after) ∧
        State.Legal (WireHistory.HyperLogLog.atomic limits sparseMaxBytes) after suffix final :=
  Proofs.Servers.Redis.WireExec.HyperLogLog.pfadd_slot_iff limits sparseMaxBytes initial final front suffix id request reply

end Silmaril.Servers.Redis.WireExec.HyperLogLog
