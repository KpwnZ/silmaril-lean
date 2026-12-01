module

public import Silmaril.Servers.Redis.WireExec.Clocked.Defs
public import Silmaril.Servers.Redis.WireHistory.Clocked.Overlap.Defs
import Silmaril.Proofs.Servers.Redis.WireExec.Clocked.Replay
import Silmaril.Servers.Redis.WireHistory.Clocked.Overlap.Thms

public section

namespace Silmaril.Servers.Redis.WireExec.Clocked

open Data (Limits)
open Data.ClockedStore (Database Error)
open WireHistory (Slot)
open WireHistory.Clocked (Schedule)

theorem decodeClient_iff (limits : Limits) (log : ClientLog) (decoded : Decoded Request) :
    decodeClient limits log = some decoded ↔ Decodes limits log.client log.bytes log.layout decoded :=
  Proofs.Servers.Redis.WireExec.Clocked.decodeClient_iff limits log decoded

/-- The transaction's decoded FIFO carries the exact queue slot IDs and positions. -/
theorem decoded_fifo_slots {limits : Limits} {client : Nat} {bytes : Bytes}
    {before queued after : List Slot} {batch : Batch Request} {front back : History Request}
    (h : Decodes limits client bytes (.transaction before batch.multi queued batch.exec after)
      ⟨front, some batch, back⟩) :
    batch.queued.map frameSlot = queued :=
  Proofs.Servers.Redis.WireExec.Clocked.decoded_fifo_slots h

theorem decodeHistoryWith_iff {Req : Type}
    {decode : ClientLog → Option (Decoded Req)} {decodes : Nat → Bytes → Layout → Decoded Req → Prop}
    (agrees : ∀ log decoded, decode log = some decoded ↔ decodes log.client log.bytes log.layout decoded)
    (clients : List ClientLog) (history : History (Action Req)) :
    decodeHistoryWith decode clients = some history ↔ FramedWith decodes clients history :=
  Proofs.Servers.Redis.WireExec.Clocked.decodeHistoryWith_iff agrees clients history

theorem framed_slots {Req : Type} {maxBulkLen : Nat} {parses : List Bytes → Req → Prop}
    {clients : List ClientLog} {history : History (Action Req)}
    (h : FramedWith (WireExec.DecodesWithAt maxBulkLen (WireHistory.DecodesWithAt maxBulkLen parses))
      clients history) :
    history.map frameSlot = clients.flatMap (fun log => log.layout.slots) :=
  Proofs.Servers.Redis.WireExec.Clocked.framed_slots h

theorem decodeHistory_iff (limits : Limits) (clients : List ClientLog) (history : History Action) :
    decodeHistory limits clients = some history ↔ Framed limits clients history :=
  Proofs.Servers.Redis.WireExec.Clocked.decodeHistory_iff limits clients history

theorem runBatch_iff (limits : Limits) (db final : Database) (fifo : History Request)
    (slots : List ExecutedSlot) :
    runBatch limits db fifo = (slots, final) ↔ BatchReplay limits db fifo slots final :=
  Proofs.Servers.Redis.WireExec.Clocked.runBatch_iff limits db final fifo slots

theorem batch_origins {limits : Limits} {db final : Database} {fifo : History Request}
    {slots : List ExecutedSlot} (h : BatchReplay limits db fifo slots final) :
    slots.map ExecutedSlot.origin = fifo :=
  Proofs.Servers.Redis.WireExec.Clocked.batch_origins h

theorem batch_snapshot {limits : Limits} {db final : Database} {fifo : History Request}
    {slots : List ExecutedSlot} (h : BatchReplay limits db fifo slots final) :
    final.now = db.now ∧ ∀ slot ∈ slots, slot.after.now = db.now :=
  Proofs.Servers.Redis.WireExec.Clocked.batch_snapshot h

theorem runStep_iff (limits : Limits) (s next : Session) (event : Input)
    (reply : Option (FrameReply Error)) (slots : List ExecutedSlot) :
    runStep limits s event = some (reply, slots, next) ↔ Atomic limits s event reply slots next :=
  Proofs.Servers.Redis.WireExec.Clocked.runStep_iff limits s next event reply slots

theorem run_iff (limits : Limits) (s final : Session) (events : List Input)
    (observations : List Observation) :
    run limits s events = some (observations, final) ↔ Replay limits s events observations final :=
  Proofs.Servers.Redis.WireExec.Clocked.run_iff limits s final events observations

/-- The intermediate session carries both retained data and the open queues. -/
theorem replay_append {limits : Limits} {start mid final : Session}
    {left right : List Input} {before after : List Observation}
    (first : Replay limits start left before mid) (suffix : Replay limits mid right after final) :
    Replay limits start (left ++ right) (before ++ after) final :=
  Proofs.Servers.Redis.WireExec.Clocked.replay_append first suffix

/-- The queue visible at EXEC comes from the preceding outer frame events for
that client. The batch accounts for every FIFO invocation, its reply and full
retained state, then the suffix continues with the queue closed. -/
theorem replay_exec_origins {limits : Limits} {start final : Session} {events : List Input}
    {before after : List Observation} {call : Invocation Action}
    {reply : Option (FrameReply Error)} {slots : List ExecutedSlot} {db : Database}
    (exec : call.command = .exec)
    (h : Replay limits start events (before ++ ⟨.call call, reply, slots, db⟩ :: after) final) :
    ∃ mid,
      Replay limits start (before.map Observation.event) before mid ∧
      (before.map Observation.event).foldl (queueFrame call.client)
        ((start.pending call.client).map List.reverse) = some (slots.map ExecutedSlot.origin) ∧
      BatchReplay limits mid.db (slots.map ExecutedSlot.origin) slots db ∧
      reply = some (.exec (slots.map ExecutedSlot.reply)) ∧
      db.now = mid.db.now ∧ (∀ slot ∈ slots, slot.after.now = mid.db.now) ∧
      Replay limits { (mid.setQueue call.client none) with db := db }
        (after.map Observation.event) after final :=
  Proofs.Servers.Redis.WireExec.Clocked.replay_exec_origins exec h

/-- Byte consumption and frame metadata come from the framed B2A grammar.
Execution agrees with the typed relation on the whole trace and final database. -/
theorem runWire_iff (limits : Limits) (db final : Database) (clients : List ClientLog)
    (schedule : Schedule) (observations : List Observation) :
    runWire limits db clients schedule = some (observations, final) ↔
      wireReplay limits db clients schedule observations final :=
  Proofs.Servers.Redis.WireExec.Clocked.runWire_iff limits db final clients schedule observations

/-- The scheduling seam accounts for every original slot and for the exact
placement of supplied advances and samples. Program order includes controls. -/
theorem wireReplay_order {limits : Limits} {db final : Database} {clients : List ClientLog}
    {schedule : Schedule} {observations : List Observation}
    (h : wireReplay limits db clients schedule observations final) :
    ∃ history order, Framed limits clients history ∧ SCOrder history order ∧
      observations.filterMap (WireHistory.Clocked.Event.call? ∘ Observation.event) = order ∧
      observations.map (WireHistory.Clocked.Event.map (fun _ => ()) ∘ Observation.event) =
        schedule.map (WireHistory.Clocked.Event.map fun _ => ()) ∧
      (order.map frameSlot).Perm (clients.flatMap fun log => log.layout.slots) :=
  Proofs.Servers.Redis.WireExec.Clocked.wireReplay_order h

/-- Expanding the batch in place gives a B2A typed replay with the same
handler IDs, exact replies, per-handler retained states and final database. -/
theorem wireReplay_project {limits : Limits} {db final : Database} {clients : List ClientLog}
    {schedule : Schedule} {observations : List Observation}
    (h : wireReplay limits db clients schedule observations final) :
    let projected := observations.flatMap Observation.execution
    WireHistory.Clocked.Replay limits db (projected.map WireHistory.Clocked.Observation.event)
      projected final := by
  obtain ⟨_, _, _, ending, _, _, _, hs, rfl⟩ := h
  exact Proofs.Servers.Redis.WireExec.Clocked.replay_project (final := ending) hs

/-- On the persistent Foundation fragment the projected FIFO handlers are legal
in the unclocked store. The unclocked log carries the original handler frame
IDs and responses, including those from inside EXEC. -/
theorem wireReplay_foundation {limits : Limits} {now : Lifetime.Millis} {store : Data.Store}
    {final : Database} {clients : List ClientLog} {schedule : Schedule} {observations : List Observation}
    {inputs : List WireHistory.Clocked.FoundationInput}
    (h : wireReplay limits (Database.ofStore now store) clients schedule observations final)
    (typed : (observations.flatMap Observation.execution).map WireHistory.Clocked.Observation.event =
      inputs.map WireHistory.Clocked.FoundationInput.toClocked) :
    let log := WireHistory.Clocked.foundationLog inputs (observations.flatMap Observation.execution)
    ∃ next, final = Database.ofStore final.now next ∧
      State.Legal (WireHistory.Foundation.observedStep limits) store log next ∧
      log.map (fun op => (op.id, op.req)) = (WireHistory.Clocked.foundationOrder inputs).schedule := by
  have replayed := wireReplay_project h
  change WireHistory.Clocked.Replay limits _ ((observations.flatMap Observation.execution).map
    WireHistory.Clocked.Observation.event) _ _ at replayed
  rw [typed] at replayed
  exact WireHistory.Clocked.replay_foundation replayed

end Silmaril.Servers.Redis.WireExec.Clocked

end
