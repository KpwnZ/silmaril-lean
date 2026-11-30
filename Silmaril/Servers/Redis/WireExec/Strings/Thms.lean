module

public import Silmaril.Servers.Redis.WireExec.Strings.Defs
import Silmaril.Servers.Redis.WireExec.Thms
import Silmaril.Servers.Redis.WireHistory.Strings.Thms

public section

namespace Silmaril.Servers.Redis.WireExec.Strings

open WireHistory (Slot)
open Data (Limits Response)
open Data.AdmissibleHistory (Completed Outcome)
open Data.TypedExec (ActionReply)

theorem decodePrefix_iff (client : Nat) (bytes : Bytes) (slots : List Slot)
    (calls : History Request) (rest : Bytes) :
    decodePrefix client bytes slots = some (calls, rest) ↔
      CommandPrefix client bytes slots calls rest :=
  decodePrefixWith_iff WireHistory.Strings.decodeLog_iff client bytes slots calls rest

theorem decodeClient_iff (log : ClientLog) (decoded : Decoded) :
    decodeClient log = some decoded ↔ Decodes log.client log.bytes log.layout decoded :=
  decodeClientWith_iff WireHistory.Strings.decodeLog_iff log decoded

/-- Admitted frames keep their occurrence IDs and both event positions in byte order. -/
theorem prefix_slots {client : Nat} {bytes rest : Bytes} {slots : List Slot}
    {calls : History Request} (h : CommandPrefix client bytes slots calls rest) :
    calls.map (fun call => (⟨call.id, call.invoked, call.returned⟩ : Slot)) = slots :=
  prefix_slotsWith WireHistory.Strings.decodeLog_iff h

/-- The finite clean-log premises give the exact outer history and its recorded replies. -/
theorem complete_iff (clients : List ClientLog) (reply : Nat → FrameReply)
    (history : Completed Action ActionReply) :
    complete clients reply = some history ↔
      Clean clients reply ∧ ∃ calls,
        List.Forall₂ (fun log actions => ∃ decoded,
          Decodes log.client log.bytes log.layout decoded ∧ actions = decoded.calls log.client)
          clients calls ∧ history = ⟨calls.flatten, FrameReply.actionReply ∘ reply⟩ :=
  completeWith_iff WireHistory.Strings.decodeLog_iff clients reply history

/-- Each choice list yields exactly the identified typed outer log and full final
store allowed by the typed EXEC replay. -/
theorem wireReplay_iff (limits : Limits) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → FrameReply) (choices : List Nat) (outcome : Outcome Action ActionReply)
    {history : Completed Action ActionReply} (clean : complete clients reply = some history) :
    wireReplay limits initial clients reply choices outcome ↔
      Data.AdmissibleHistory.replay (atomic limits) initial (history, choices) outcome := by
  simp [wireReplay, wireReplayWith, clean, atomic, WireHistory.Strings.observedStep_eq]

theorem wireOutcomes_iff (limits : Limits) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → FrameReply) (outcome : Outcome Action ActionReply)
    {history : Completed Action ActionReply} (clean : complete clients reply = some history) :
    (∃ choices, wireReplay limits initial clients reply choices outcome) ↔
      Data.AdmissibleHistory.admissible (atomic limits) initial history outcome :=
  wireOutcomesWith_iff _ _ (WireHistory.Strings.observedStep_eq limits) initial clients reply outcome clean

/-- Expand a replayed EXEC from a decoded client log into its contiguous typed
handler segment, with the framed occurrence IDs, concrete replies and final store. -/
theorem replay_exec {limits : Limits} {initial final : Data.Store} {clients : List ClientLog}
    {reply : Nat → FrameReply} {choices : List Nat} {front back : List (State.Op Action ActionReply)}
    {batch : Batch} {replies : List Response} {log : ClientLog}
    {beforeSlots queuedSlots afterSlots : List Slot} {unbatchedBefore unbatchedAfter : History Request}
    (member : log ∈ clients)
    (layout : log.layout = .transaction beforeSlots batch.multi queuedSlots batch.exec afterSlots)
    (source : Decodes log.client log.bytes
      (.transaction beforeSlots batch.multi queuedSlots batch.exec afterSlots)
      ⟨unbatchedBefore, some batch, unbatchedAfter⟩)
    (h : wireReplay limits initial clients reply choices
      (front ++ ⟨batch.exec.id, .exec batch.fifo, .exec replies⟩ :: back, final)) :
    reply batch.multi.id = .multiOK ∧ (∀ slot ∈ queuedSlots, reply slot.id = .queued) ∧
      reply batch.exec.id = .exec replies ∧
      ∃ before after, State.Legal (atomic limits) initial front before ∧
        (batch.occurrences replies).map Prod.fst = queuedSlots.map Slot.id ∧
        ((batch.occurrences replies).map Prod.snd).map State.Op.req = batch.fifo ∧
        ((batch.occurrences replies).map Prod.snd).map State.Op.resp = replies ∧
        State.Legal (WireHistory.Strings.atomic limits) before
          ((batch.occurrences replies).map Prod.snd) after ∧
        State.Legal (atomic limits) after back final :=
  replay_execWith WireHistory.Strings.decodeLog_iff (WireHistory.Strings.observedStep_eq limits)
    member layout source h

end Silmaril.Servers.Redis.WireExec.Strings
