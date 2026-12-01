module

public import Silmaril.Servers.Redis.ClockedSession.Wire.Defs
import Silmaril.Proofs.Servers.Redis.ClockedSession.Wire.Replay

public section

namespace Silmaril.Servers.Redis.ClockedSession.Wire

open Data (Limits)
open WireExec (ClientLog Decoded)

theorem decode_iff (limits : Limits) (argv : List Bytes) (request : Request) :
    decode limits argv = .ok request ↔ Parses limits argv request :=
  Proofs.Servers.Redis.ClockedSession.Wire.decode_iff limits argv request

theorem decodeClient_iff (limits : Limits) (log : ClientLog) (decoded : Decoded Request) :
    decodeClient limits log = some decoded ↔ Decodes limits log.client log.bytes log.layout decoded :=
  Proofs.Servers.Redis.ClockedSession.Wire.decodeClient_iff limits log decoded

/-- Exact bounded framing, including each administrative frame and its
occurrence metadata. -/
theorem decodeHistory_iff (limits : Limits) (clients : List ClientLog) (history : History Action) :
    decodeHistory limits clients = some history ↔ Framed limits clients history :=
  Proofs.Servers.Redis.ClockedSession.Wire.decodeHistory_iff limits clients history

/-- A tape retains every selected invocation and the positions and payloads of
all environment events. -/
theorem tape_iff (schedule : Schedule) (order : History Action) (events : List Input) :
    tape schedule order = some events ↔
      events.filterMap call? = order ∧ events.map shape = schedule.map shape :=
  Proofs.Servers.Redis.ClockedSession.Wire.tape_iff schedule order events

theorem execute_session (limits : Limits) (s : Server) (client : Nat) (command : ClockedSession.Command) :
    execute limits s client (.session command) =
      let result := s.command limits ⟨client, command⟩
      (.session result.1, result.2) := rfl

theorem execute_select_ok (limits : Limits) {s : Server} (wf : s.WellFormed)
    (client : Nat) (index : Int32) (nonneg : 0 ≤ index.toInt)
    (configured : index.toInt.toNat < s.session.dbCount) :
    execute limits s client (.session (.select index)) =
      (.session .ok, { s with session := s.session.select client index.toInt.toNat }) :=
  Proofs.Servers.Redis.ClockedSession.Wire.execute_select_ok limits wf client index nonneg configured

theorem runBatch_iff (limits : Limits) (client : Nat) (s final : Server) (fifo : History Request)
    (slots : List ExecutedSlot) :
    runBatch limits client s fifo = (slots, final) ↔ BatchReplay limits client s fifo slots final :=
  Proofs.Servers.Redis.ClockedSession.Wire.runBatch_iff limits client s final fifo slots

theorem batch_origins {limits : Limits} {client : Nat} {s final : Server} {fifo : History Request}
    {slots : List ExecutedSlot} (h : BatchReplay limits client s fifo slots final) :
    slots.map ExecutedSlot.origin = fifo :=
  Proofs.Servers.Redis.ClockedSession.Wire.batch_origins h

/-- Every FIFO slot and the final retained state use the EXEC-entry snapshot. -/
theorem batch_snapshot {limits : Limits} {client : Nat} {s final : Server} {fifo : History Request}
    {slots : List ExecutedSlot} (h : BatchReplay limits client s fifo slots final) :
    final.now = s.now ∧ ∀ slot ∈ slots, slot.after.now = s.now :=
  Proofs.Servers.Redis.ClockedSession.Wire.batch_snapshot h

theorem batch_other_connection {limits : Limits} {client other : Nat} {s final : Server}
    {fifo : History Request} {slots : List ExecutedSlot}
    (h : BatchReplay limits client s fifo slots final) (different : other ≠ client) :
    final.session.connections other = s.session.connections other ∧
    ∀ slot ∈ slots, slot.after.session.connections other = s.session.connections other :=
  Proofs.Servers.Redis.ClockedSession.Wire.batch_other_connection h different

theorem runStep_iff (limits : Limits) (s next : State) (event : Input)
    (reply : Option FrameReply) (slots : List ExecutedSlot) :
    runStep limits s event = some (reply, slots, next) ↔ Atomic limits s event reply slots next :=
  Proofs.Servers.Redis.ClockedSession.Wire.runStep_iff limits s next event reply slots

/-- Replay gives exact logical replies, slot states, outer states and final
state. -/
theorem run_iff (limits : Limits) (s final : State) (events : List Input)
    (observations : List Observation) :
    run limits s events = some (observations, final) ↔ Replay limits s events observations final :=
  Proofs.Servers.Redis.ClockedSession.Wire.run_iff limits s final events observations

/-- The pending queue is the chronological projection of this client's outer
frames. -/
theorem replay_queue {limits : Limits} {s final : State} {events : List Input}
    {observations : List Observation} (h : Replay limits s events observations final) (client : Nat) :
    (final.pending client).map List.reverse =
      events.foldl (queueFrame client) ((s.pending client).map List.reverse) :=
  Proofs.Servers.Redis.ClockedSession.Wire.replay_queue h client

/-- An EXEC in a typed replay expands into its exact FIFO at the prefix state. -/
theorem replay_exec_origins {limits : Limits} {s final : State} {events : List Input}
    {before after : List Observation} {call : Invocation Action} {reply slots next}
    (exec : call.command = .exec)
    (h : Replay limits s events (before ++ ⟨.call call, reply, slots, next⟩ :: after) final) :
    ∃ mid,
      Replay limits s (before.map Observation.event) before mid ∧
      (before.map Observation.event).foldl (queueFrame call.client)
        ((s.pending call.client).map List.reverse) = some (slots.map ExecutedSlot.origin) ∧
      BatchReplay limits call.client mid.server (slots.map ExecutedSlot.origin) slots next.server ∧
      reply = some (.exec (slots.map ExecutedSlot.reply)) ∧
      next.pending = (mid.setQueue call.client none).pending ∧
      Replay limits next (after.map Observation.event) after final :=
  Proofs.Servers.Redis.ClockedSession.Wire.replay_exec_origins exec h

theorem runWire_iff (limits : Limits) (s : Server) (clients : List ClientLog)
    (schedule : Schedule) (observations : List Observation) (final : State) :
    runWire limits s clients schedule = some (observations, final) ↔
      wireReplay limits s clients schedule observations final :=
  Proofs.Servers.Redis.ClockedSession.Wire.runWire_iff limits s clients schedule observations final

/-- The outer observations account for all framed IDs and metadata in the
supplied program order. -/
theorem wireReplay_order {limits : Limits} {s : Server} {clients : List ClientLog}
    {schedule : Schedule} {observations : List Observation} {final : State}
    (h : wireReplay limits s clients schedule observations final) :
    ∃ history order, Framed limits clients history ∧ SCOrder history order ∧
      observations.filterMap (call? ∘ Observation.event) = order ∧
      observations.map (shape ∘ Observation.event) = schedule.map shape ∧
      (order.map WireExec.Clocked.frameSlot).Perm (clients.flatMap fun log => log.layout.slots) :=
  Proofs.Servers.Redis.ClockedSession.Wire.wireReplay_order h

/-- At a framed EXEC, every slot comes from that connection's queue. The batch
uses one snapshot and preserves other clients' selections and open queues. -/
theorem wireReplay_exec {limits : Limits} {s : Server} {clients : List ClientLog}
    {schedule : Schedule} {final : State} {before after : List Observation}
    {call : Invocation Action} {reply : Option FrameReply} {slots : List ExecutedSlot} {next : State}
    (exec : call.command = .exec)
    (h : wireReplay limits s clients schedule (before ++ ⟨.call call, reply, slots, next⟩ :: after) final) :
    ∃ mid,
      Replay limits (.start s) (before.map Observation.event) before mid ∧
      (before.map Observation.event).foldl (queueFrame call.client) none =
        some (slots.map ExecutedSlot.origin) ∧
      (∀ slot ∈ slots, slot.origin.client = call.client) ∧
      BatchReplay limits call.client mid.server (slots.map ExecutedSlot.origin) slots next.server ∧
      next.server.now = mid.server.now ∧ (∀ slot ∈ slots, slot.after.now = mid.server.now) ∧
      reply = some (.exec (slots.map ExecutedSlot.reply)) ∧ next.pending call.client = none ∧
      (∀ other, other ≠ call.client →
        next.pending other = mid.pending other ∧
        next.server.session.connections other = mid.server.session.connections other) ∧
      Replay limits next (after.map Observation.event) after final :=
  Proofs.Servers.Redis.ClockedSession.Wire.wireReplay_exec exec h

/-- Every program-order replay of the framed calls with legal environment
events has an executable schedule that preserves their placement. -/
theorem wireReplay_complete {limits : Limits} {s : Server} {clients : List ClientLog}
    {history : History Action} {events : List Input} {observations : List Observation} {final : State}
    (framed : Framed limits clients history) (ordered : SCOrder history (events.filterMap call?))
    (replayed : Replay limits (.start s) events observations final) :
    ∃ schedule, schedule.map shape = events.map shape ∧
      runWire limits s clients schedule = some (observations, final) :=
  Proofs.Servers.Redis.ClockedSession.Wire.wireReplay_complete framed ordered replayed

end Silmaril.Servers.Redis.ClockedSession.Wire

end
