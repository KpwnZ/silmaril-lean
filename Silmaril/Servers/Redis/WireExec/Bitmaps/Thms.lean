module

public import Silmaril.Servers.Redis.WireExec.Bitmaps.Defs
import Silmaril.Servers.Redis.WireExec.Thms
import Silmaril.Proofs.Servers.Redis.WireExec.Bitmaps.Observer
import Silmaril.Servers.Redis.WireHistory.Bitmaps.Thms

public section

namespace Silmaril.Servers.Redis.WireExec.Bitmaps

open Data (Limits Response)
open WireHistory (Slot)
open Data.AdmissibleHistory (Completed Outcome serialLog)
open Data.TypedExec (ActionReply batchLog)

theorem decodeClient_iff (log : ClientLog) (decoded : Decoded) :
    decodeClient log = some decoded ↔ Decodes log.client log.bytes log.layout decoded :=
  decodeClientWith_iff WireHistory.Bitmaps.decodeLog_iff log decoded

theorem complete_iff (clients : List ClientLog) (reply : Nat → FrameReply)
    (history : Completed Action ActionReply) :
    complete clients reply = some history ↔
      Clean clients reply ∧ ∃ calls,
        List.Forall₂ (fun log actions => ∃ decoded,
          Decodes log.client log.bytes log.layout decoded ∧ actions = decoded.calls log.client)
          clients calls ∧ history = ⟨calls.flatten, FrameReply.actionReply ∘ reply⟩ :=
  completeWith_iff WireHistory.Bitmaps.decodeLog_iff clients reply history

/-- A fixed schedule yields the same identified outer log, concrete replies and
entire final store as the typed singleton/FIFO handler. -/
theorem wireReplay_iff (limits : Limits) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → FrameReply) (choices : List Nat) (outcome : Outcome Action ActionReply)
    {history : Completed Action ActionReply} (clean : complete clients reply = some history) :
    wireReplay limits initial clients reply choices outcome ↔
      Data.AdmissibleHistory.replay (atomic limits) initial (history, choices) outcome := by
  simp [wireReplay, wireReplayWith, clean, atomic, WireHistory.Bitmaps.observedStep_eq]

theorem wireOutcomes_iff (limits : Limits) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → FrameReply) (outcome : Outcome Action ActionReply)
    {history : Completed Action ActionReply} (clean : complete clients reply = some history) :
    (∃ choices, wireReplay limits initial clients reply choices outcome) ↔
      Data.AdmissibleHistory.admissible (atomic limits) initial history outcome :=
  wireOutcomesWith_iff _ _ (WireHistory.Bitmaps.observedStep_eq limits)
    initial clients reply outcome clean

/-- Expand a replayed EXEC from a decoded client log into its contiguous typed
handler segment, with the framed occurrence IDs, concrete replies and final store. -/
theorem replay_exec {limits : Limits} {initial final : Data.Store} {clients : List ClientLog}
    {reply : Nat → FrameReply} {choices : List Nat} {front back : List (State.Op Action ActionReply)}
    {batch : Batch Request} {replies : List Response} {log : ClientLog}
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
        State.Legal (WireHistory.Bitmaps.atomic limits) before
          ((batch.occurrences replies).map Prod.snd) after ∧
        State.Legal (atomic limits) after back final :=
  replay_execWith WireHistory.Bitmaps.decodeLog_iff (WireHistory.Bitmaps.observedStep_eq limits)
    member layout source h

/-- With one EXEC and one read-only observer as the two outer calls, the observer
reads either the entire initial store or the entire final store. The batch itself
connects exactly those stores through its typed FIFO and recorded replies. -/
theorem typed_observer_before_or_after {limits : Limits} {initial final : Data.Store}
    {history : Completed Action ActionReply} {choices : List Nat}
    {outer : List (State.Op Action ActionReply)} {client : Nat}
    {batch : Batch Request} {observer : Invocation Action}
    {read : Request} {observation : Response} {replies : List Response}
    (calls : history.calls = [batch.call client, observer])
    (reads : observer.command = .command read)
    (readReply : history.reply observer.id = .command observation)
    (execReply : history.reply batch.exec.id = .exec replies)
    (readOnly : ∀ store next, WireHistory.Bitmaps.atomic limits store read observation next → next = store)
    (h : Data.AdmissibleHistory.replay (atomic limits) initial (history, choices) (outer, final)) :
    State.Legal (WireHistory.Bitmaps.atomic limits) initial (batchLog batch.fifo replies) final ∧
      ((outer = serialLog history.reply [observer, batch.call client] ∧
        WireHistory.Bitmaps.atomic limits initial read observation initial) ∨
       (outer = serialLog history.reply [batch.call client, observer] ∧
        WireHistory.Bitmaps.atomic limits final read observation final)) :=
  Proofs.Servers.Redis.WireExec.Bitmaps.observer_before_or_after calls reads readReply execReply
    readOnly h


/-- With one EXEC and one read-only observer as the two outer calls, the observer
reads either the entire initial store or the entire final store. The batch itself
connects exactly those stores through its typed FIFO and recorded replies. -/
theorem observer_before_or_after {limits : Limits} {initial final : Data.Store}
    {history : Completed Action ActionReply} {choices : List Nat}
    {outer : List (State.Op Action ActionReply)} {client : Nat}
    {batch : Batch Request} {observer : Invocation Action}
    {read : Request} {observation : Response} {replies : List Response}
    (calls : history.calls = [batch.call client, observer])
    (reads : observer.command = .command read)
    (readReply : history.reply observer.id = .command observation)
    (execReply : history.reply batch.exec.id = .exec replies)
    (readOnly : ∀ store next, WireHistory.Bitmaps.atomic limits store read observation next → next = store)
    {clients : List ClientLog} {reply : Nat → FrameReply}
    (clean : complete clients reply = some history)
    (h : wireReplay limits initial clients reply choices (outer, final)) :
    State.Legal (WireHistory.Bitmaps.atomic limits) initial (batchLog batch.fifo replies) final ∧
      ((outer = serialLog history.reply [observer, batch.call client] ∧
        WireHistory.Bitmaps.atomic limits initial read observation initial) ∨
       (outer = serialLog history.reply [batch.call client, observer] ∧
        WireHistory.Bitmaps.atomic limits final read observation final)) :=
  typed_observer_before_or_after calls reads readReply execReply
    readOnly ((wireReplay_iff _ _ _ _ _ _ clean).mp h)

end Silmaril.Servers.Redis.WireExec.Bitmaps
