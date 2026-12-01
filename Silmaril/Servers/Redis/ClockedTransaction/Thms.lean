module

public import Silmaril.Servers.Redis.ClockedTransaction.Defs
import Silmaril.Proofs.Servers.Redis.ClockedTransaction.Replay

public section

namespace Silmaril.Servers.Redis.ClockedTransaction

open ClockedSession (Server)
open Data (Limits)

theorem runBatch_iff (limits : Limits) (client : Nat) (s final : Server)
    (fifo : History Handler) (slots : List ExecutedSlot) :
    runBatch limits client s fifo = (slots, final) ↔ BatchReplay limits client s fifo slots final :=
  Proofs.Servers.Redis.ClockedTransaction.runBatch_iff limits client s final fifo slots

theorem execute_now (limits : Limits) (s : Server) (client : Nat) (handler : Handler) :
    (execute limits s client handler).2.now = s.now :=
  Proofs.Servers.Redis.ClockedTransaction.execute_now limits s client handler

theorem execute_other_connection (limits : Limits) (s : Server) (client other : Nat)
    (handler : Handler) (different : other ≠ client) :
    (execute limits s client handler).2.session.connections other = s.session.connections other :=
  Proofs.Servers.Redis.ClockedTransaction.execute_other_connection limits s client other handler different

theorem execute_other_database (limits : Limits) (s : Server) (client db : Nat)
    (handler : Handler) (different : db ≠ (s.session.connections client).db) :
    (execute limits s client handler).2.database db = s.database db :=
  Proofs.Servers.Redis.ClockedTransaction.execute_other_database limits s client db handler different

/-- Slots carry the original invocations in FIFO order. -/
theorem batch_origins {limits : Limits} {client : Nat} {s final : Server} {fifo : History Handler}
    {slots : List ExecutedSlot} (h : BatchReplay limits client s fifo slots final) :
    slots.map ExecutedSlot.origin = fifo :=
  Proofs.Servers.Redis.ClockedTransaction.batch_origins h

/-- Each executed slot and the ending server share the batch-entry snapshot. -/
theorem batch_now {limits : Limits} {client : Nat} {s final : Server} {fifo : History Handler}
    {slots : List ExecutedSlot} (h : BatchReplay limits client s fifo slots final) :
    final.now = s.now ∧ ∀ slot ∈ slots, slot.after.now = s.now :=
  Proofs.Servers.Redis.ClockedTransaction.batch_now h

theorem batch_peer {limits : Limits} {client other : Nat} {s final : Server} {fifo : History Handler}
    {slots : List ExecutedSlot} (h : BatchReplay limits client s fifo slots final)
    (different : other ≠ client) :
    final.session.connections other = s.session.connections other ∧
      ∀ slot ∈ slots, slot.after.session.connections other = s.session.connections other :=
  Proofs.Servers.Redis.ClockedTransaction.batch_peer h different

theorem runStep_iff (limits : Limits) (s next : State) (event : Input)
    (reply : Option Reply) (slots : List ExecutedSlot) :
    runStep limits s event = some (reply, slots, next) ↔ Atomic limits s event reply slots next :=
  Proofs.Servers.Redis.ClockedTransaction.runStep_iff limits s next event reply slots

theorem run_iff (limits : Limits) (s final : State) (events : List Input)
    (log : List Observation) :
    run limits s events = some (log, final) ↔ Replay limits s events log final :=
  Proofs.Servers.Redis.ClockedTransaction.run_iff limits s final events log

theorem dispatch_exec (limits : Limits) (s : State) (call : Invocation Action)
    (rev : History Handler)
    (action : call.command = .exec) (queue : s.queues call.client = .multi rev false) :
    dispatch limits s call =
      let (slots, next) := runBatch limits call.client s.server rev.reverse
      (.exec (slots.map ExecutedSlot.reply), slots,
        ⟨next, fun client => if client = call.client then .idle else s.queues client⟩) :=
  Proofs.Servers.Redis.ClockedTransaction.dispatch_exec limits s call rev action queue

theorem dispatch_closes (limits : Limits) (s : State) (call : Invocation Action)
    (closes : Closes call.command) : (dispatch limits s call).2.2.queues call.client = .idle :=
  Proofs.Servers.Redis.ClockedTransaction.dispatch_closes limits s call closes

/-- Only a clean EXEC contributes batch slots. -/
theorem dispatch_no_batch (limits : Limits) (s : State) (call : Invocation Action)
    (notExecutes : execFIFO call.command (s.queues call.client) = none) :
    (dispatch limits s call).2.1 = [] :=
  Proofs.Servers.Redis.ClockedTransaction.dispatch_no_batch limits s call notExecutes

/-- Queue changes depend solely on the dispatch policy and the issuing frame. -/
theorem dispatch_queue (limits : Limits) (s : State) (call : Invocation Action) (client : Nat) :
    (dispatch limits s call).2.2.queues client = queueFrame client (s.queues client) (.call call) :=
  Proofs.Servers.Redis.ClockedTransaction.dispatch_queue limits s call client

/-- Folding the client queue policy over any prefix recovers its exact pending queue. -/
theorem replay_queue {limits : Limits} {s final : State} {events : List Input}
    {log : List Observation} (h : Replay limits s events log final) (client : Nat) :
    final.queues client = events.foldl (queueFrame client) (s.queues client) :=
  Proofs.Servers.Redis.ClockedTransaction.replay_queue h client

/-- A call preserves every other client’s selection and queue. -/
theorem dispatch_peer (limits : Limits) (s : State) (call : Invocation Action) (other : Nat)
    (different : other ≠ call.client) :
    (dispatch limits s call).2.2.queues other = s.queues other ∧
    (dispatch limits s call).2.2.server.session.connections other = s.server.session.connections other :=
  Proofs.Servers.Redis.ClockedTransaction.dispatch_peer limits s call other different

/-- DISCARD and EXEC paths without a batch have no store, clock or selection effect. -/
theorem dispatch_cold_close (limits : Limits) (s : State) (call : Invocation Action)
    (closes : Closes call.command) (noBatch : execFIFO call.command (s.queues call.client) = none) :
    (dispatch limits s call).2.1 = [] ∧ (dispatch limits s call).2.2.server = s.server :=
  Proofs.Servers.Redis.ClockedTransaction.dispatch_cold_close limits s call closes noBatch

/-- Starting idle, retained queue entries belong to their issuing client. -/
theorem replay_queue_owner {limits : Limits} {initial : Server} {final : State} {events : List Input}
    {log : List Observation} (h : Replay limits (.start initial) events log final) (client : Nat) :
    ∀ origin ∈ retainedOrigins (final.queues client), (origin : Invocation Handler).client = client :=
  Proofs.Servers.Redis.ClockedTransaction.replay_queue_owner h client

/-- An EXEC reached after any prefix uses precisely the queue recovered from that prefix. The fold includes all earlier EXEC, abort and DISCARD boundaries. -/
theorem exec_from_prefix {limits : Limits} {initial : Server} {prior : List Input}
    {log : List Observation} {mid : State} (h : Replay limits (.start initial) prior log mid)
    (call : Invocation Action) (action : call.command = .exec) (rev : History Handler)
    (clean : prior.foldl (queueFrame call.client) .idle = .multi rev false) :
    let (reply, slots, next) := dispatch limits mid call
    BatchReplay limits call.client mid.server rev.reverse slots next.server ∧
      slots.map ExecutedSlot.origin = rev.reverse ∧
      (∀ slot ∈ slots, slot.origin.client = call.client ∧ slot.after.now = mid.server.now) ∧
      reply = .exec (slots.map ExecutedSlot.reply) ∧ next.queues call.client = .idle ∧
      next.server.now = mid.server.now ∧
      (∀ other, other ≠ call.client → next.queues other = mid.queues other ∧
        next.server.session.connections other = mid.server.session.connections other) :=
  Proofs.Servers.Redis.ClockedTransaction.exec_from_prefix h call action rev clean

/-- The exact retained store and deadlines after a data handler come from B1, using the selection at this slot. -/
theorem execute_data (limits : Limits) {s : Server} (client : Nat)
    (command : Data.ClockedStore.Command) {db : Data.ClockedStore.Database}
    (selected : s.database (s.session.connections client).db = some db) :
    let (reply, next) := execute limits s client (.session (.session (.data command)))
    let (expected, after) := Data.ClockedStore.step limits db command
    (reply, next.database (s.session.connections client).db, next.session.connections) =
      (.session (.session (.data expected)), some after, s.session.connections) :=
  Proofs.Servers.Redis.ClockedTransaction.execute_data limits client command selected

theorem execute_select_ok (limits : Limits) {s : Server} (wf : s.WellFormed)
    (client : Nat) (index : Int32) (nonneg : 0 ≤ index.toInt)
    (configured : index.toInt.toNat < s.session.dbCount) :
    execute limits s client (.session (.session (.select index))) =
      (.session (.session .ok), { s with session := s.session.select client index.toInt.toNat }) :=
  Proofs.Servers.Redis.ClockedTransaction.execute_select_ok limits wf client index nonneg configured

theorem dispatch_dirty_command (limits : Limits) (s : State) (call : Invocation Action)
    (handler : Handler) (rev : History Handler)
    (action : call.command = .command handler) (dirty : s.queues call.client = .multi rev true) :
    let (reply, slots, next) := dispatch limits s call
    (reply, slots, next.server, next.queues call.client) = (.queued, [], s.server, .multi rev true) :=
  Proofs.Servers.Redis.ClockedTransaction.dispatch_dirty_command limits s call handler rev action dirty

theorem dispatch_dirty_exec (limits : Limits) (s : State) (call : Invocation Action)
    (rev : History Handler)
    (action : call.command = .exec) (dirty : s.queues call.client = .multi rev true) :
    let (reply, slots, next) := dispatch limits s call
    (reply, slots, next.server, next.queues call.client) =
      (.error (.execAbort .previousErrors), [], s.server, .idle) :=
  Proofs.Servers.Redis.ClockedTransaction.dispatch_dirty_exec limits s call rev action dirty

theorem dispatch_bad_exec (limits : Limits) (s : State) (call : Invocation Action)
    (action : call.command = .rejected (.session (.transaction (.wrongArity .exec)))) :
    let (reply, slots, next) := dispatch limits s call
    (reply, slots, next.server, next.queues call.client) =
      (.error (.execAbort .wrongArity), [], s.server, .idle) :=
  Proofs.Servers.Redis.ClockedTransaction.dispatch_bad_exec limits s call action

theorem execute_select_outOfRange (limits : Limits) (s : Server) (client : Nat) (index : Int32)
    (invalid : index.toInt < 0 ∨ s.session.dbCount ≤ index.toInt.toNat) :
    execute limits s client (.session (.session (.select index))) =
      (.session (.session (.error .databaseOutOfRange)), s) :=
  Proofs.Servers.Redis.ClockedTransaction.execute_select_outOfRange limits s client index invalid

end Silmaril.Servers.Redis.ClockedTransaction
