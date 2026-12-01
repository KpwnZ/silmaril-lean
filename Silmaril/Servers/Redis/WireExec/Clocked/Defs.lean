module

public import Silmaril.Servers.Redis.WireExec.Defs
public import Silmaril.Servers.Redis.WireHistory.Clocked.Defs

/-!
Clean MULTI/EXEC over the B2A clocked argv profile. Each completed client log has
at most one transaction, with any number of queued frames (including zero).
The schedule selects every frame in client order, including the administrative
frames, and supplies advances and reply-free samples between outer events.
MULTI and admission to the queue leave the database alone. EXEC runs the queued
handlers at its entry snapshot, threading retained data through every FIFO slot,
including errors after passive cleanup. Only outer events can advance or sample.
The supplied order respects client program order. Cross-client event positions
do not specify real-time precedence.

The pinned Redis 8.12.0 interpretation is ordinary standalone primary DB0 on
LP64, with the B2A limits and ordinary authenticated clients. It excludes WATCH,
dirty queues, scripts, modules, keyed callbacks, eviction, loading, replication,
and ACL changes. A rejected frame or B2A argv is outside the clean model. In
particular, a wrong-arity PEXPIRE is excluded, while PEXPIRE with a noninteger
argument of valid arity queues and produces a handler error at EXEC. The Redis
interpretation assumes ingress admission under the B2A LP64 bounds. While a
transaction is open, the Redis receive gate includes queued argument bytes
alongside buffered input when enforcing the client query-buffer limit.

Lean's rounded queries are total. Interpreting live TTL and EXPIRETIME in Redis
also requires that remaining and absolute milliseconds respectively are at most
INT64_MAX - 500 at the query's own input state. PTTL and PEXPIRETIME do not add 500.

[Dispatch and arity](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L4820-L4829)
[Receive gate](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L4172-L4188)
[Cached snapshot](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L1444-L1462)
[EXEC loop](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L185-L231)
[TTL and EXPIRETIME rounding](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/expire.c#L882-L904)
-/

@[expose] public section

namespace Silmaril.Servers.Redis.WireExec.Clocked

open Data (Limits)
open Data.ClockedStore (Database Error Response)
open WireHistory (Slot)
open WireHistory.Clocked (Schedule)

abbrev Request := Data.ClockedStore.Command

abbrev decodeClient (limits : Limits) :=
  decodeClientWithAt limits.maxBulkLen (ClockedArgv.decode limits)

abbrev Decodes (limits : Limits) :=
  DecodesWithAt limits.maxBulkLen (WireHistory.Clocked.Decodes limits)

inductive Action (Req : Type := Request) where
  | command (request : Req)
  | multi
  | enqueue (request : Req)
  | exec
  deriving DecidableEq, Repr

/-- The outer order includes each queue acknowledgment. -/
def frames {Req : Type} (client : Nat) (log : Decoded Req) : History (Action Req) :=
  log.before.map (Invocation.map .command) ++
    (log.batch.elim [] fun batch =>
      invoke client batch.multi .multi :: batch.queued.map (Invocation.map .enqueue) ++
        [invoke client batch.exec .exec]) ++
    log.after.map (Invocation.map .command)

def frameSlot {Req : Type} (call : Invocation Req) : Slot :=
  ⟨call.id, call.invoked, call.returned⟩

def ClientOrder (clients : List ClientLog) : Prop :=
  (clients.map ClientLog.client).Nodup ∧ ∀ log ∈ clients, log.inOrder

instance (clients : List ClientLog) : Decidable (ClientOrder clients) := by
  unfold ClientOrder ClientLog.inOrder
  infer_instance

def FramedWith {Req : Type} (decodes : Nat → Bytes → Layout → Decoded Req → Prop)
    (clients : List ClientLog) (history : History (Action Req)) : Prop :=
  ClientOrder clients ∧ ∃ logs,
    List.Forall₂ (fun log calls => ∃ decoded,
      decodes log.client log.bytes log.layout decoded ∧ calls = frames log.client decoded)
      clients logs ∧ history = logs.flatten

def decodeHistoryWith {Req : Type} (decode : ClientLog → Option (Decoded Req))
    (clients : List ClientLog) : Option (History (Action Req)) := do
  if ClientOrder clients then
    let logs ← clients.mapM fun log => (decode log).map (frames log.client)
    return logs.flatten
  else none

abbrev Framed (limits : Limits) := FramedWith (Decodes limits)
abbrev decodeHistory (limits : Limits) := decodeHistoryWith (decodeClient limits)

abbrev Input := WireHistory.Clocked.Event (Invocation Action)

/-- Install the selected order at the call positions. Each index was consumed
by the order selector, whereas advances and samples are kept verbatim. -/
def tape : Schedule → History Action → Option (List Input)
  | [], [] => some []
  | .call _ :: events, call :: calls => (tape events calls).map (WireHistory.Clocked.Event.call call :: ·)
  | .advance now :: events, calls => (tape events calls).map (WireHistory.Clocked.Event.advance now :: ·)
  | .sample key :: events, calls => (tape events calls).map (WireHistory.Clocked.Event.sample key :: ·)
  | _, _ => none

structure ExecutedSlot where
  origin : Invocation Request
  reply : Response
  after : Database

def ExecutedSlot.observation (slot : ExecutedSlot) : WireHistory.Clocked.Observation :=
  ⟨.call slot.origin, some slot.reply, slot.after⟩

/-- The FIFO relation has only handler steps. Each slot has the exact input
invocation, logical reply and retained database at that position. -/
inductive BatchReplay (limits : Limits) :
    Database → History Request → List ExecutedSlot → Database → Prop where
  | nil {db : Database} : BatchReplay limits db [] [] db
  | cons {db next final : Database} {origin : Invocation Request} {reply : Response}
      {fifo : History Request} {slots : List ExecutedSlot} : WireHistory.Clocked.Atomic limits db (.call origin) (some reply) next →
      BatchReplay limits next fifo slots final →
      BatchReplay limits db (origin :: fifo) (⟨origin, reply, next⟩ :: slots) final

def runBatch (limits : Limits) (db : Database) : History Request → List ExecutedSlot × Database
  | [] => ([], db)
  | origin :: fifo =>
    let (reply, next) := Data.ClockedStore.step limits db origin.command
    let (slots, final) := runBatch limits next fifo
    (⟨origin, reply, next⟩ :: slots, final)

structure Session where
  db : Database
  /-- Pending invocations in reverse arrival order. A closed queue is absent. -/
  pending : Nat → Option (History Request)

def Session.start (db : Database) : Session := ⟨db, fun _ => none⟩

def Session.setQueue (s : Session) (client : Nat) (queue : Option (History Request)) : Session :=
  { s with pending := fun c => if c = client then queue else s.pending c }

/-- Track the origins from outer frames in arrival order for one client. -/
def Action.queueCall {Req : Type} (client : Nat) (fifo : Option (History Req))
    (call : Invocation (Action Req)) : Option (History Req) :=
  if call.client = client then
    match call.command with
    | .multi => some []
    | .enqueue request => fifo.map (· ++ [call.map fun _ => request])
    | .exec => none
    | .command _ => fifo
  else fifo

def queueFrame (client : Nat) (fifo : Option (History Request)) : Input → Option (History Request)
  | .call call => Action.queueCall client fifo call
  | _ => fifo

structure Observation where
  event : Input
  reply : Option (FrameReply Error)
  slots : List ExecutedSlot
  after : Database

/-- Project onto B2A's typed clock tape, expanding each atomic EXEC into a
contiguous handler segment. MULTI and QUEUED contribute no handlers. -/
def Observation.execution (o : Observation) : List WireHistory.Clocked.Observation :=
  match o.event, o.reply with
  | .call call, some (.command reply) =>
    match call.command with
    | .command request => [⟨.call (call.map fun _ => request), some reply, o.after⟩]
    | _ => []
  | .call _, some (.exec _) => o.slots.map ExecutedSlot.observation
  | .advance now, _ => [⟨.advance now, none, o.after⟩]
  | .sample key, _ => [⟨.sample key, none, o.after⟩]
  | _, _ => []

/-- The extra Redis runtime precondition at a typed handler's input state. -/
def RoundingSafe (db : Database) : Request → Prop
  | .at key (.query .ttl) => ∀ entry ∈ db.visible key, ∀ deadline ∈ entry.deadline,
      deadline.val - db.now.val ≤ Lifetime.maxMillis - 500
  | .at key (.query .expiretime) => ∀ entry ∈ db.visible key, ∀ deadline ∈ entry.deadline,
      deadline.val ≤ Lifetime.maxMillis - 500
  | _ => True

/-- Apply the runtime rounding guard at every handler's own entry state,
including within EXEC, using the projected typed execution. -/
def RoundingSafeTrace (db : Database) : List WireHistory.Clocked.Observation → Prop
  | [] => True
  | o :: rest =>
    (match o.event with
     | .call call => RoundingSafe db call.command
     | _ => True) ∧ RoundingSafeTrace o.after rest

inductive Atomic (limits : Limits) :
    Session → Input → Option (FrameReply Error) → List ExecutedSlot → Session → Prop where
  | command {s : Session} {call request reply next} :
      call.command = .command request → s.pending call.client = none →
      WireHistory.Clocked.Atomic limits s.db (.call (call.map fun _ => request)) (some reply) next →
      Atomic limits s (.call call) (some (.command reply)) [] { s with db := next }
  | multi {s : Session} {call} :
      call.command = .multi → s.pending call.client = none →
      Atomic limits s (.call call) (some .multiOK) [] (s.setQueue call.client (some []))
  | enqueue {s : Session} {call request rev} :
      call.command = .enqueue request → s.pending call.client = some rev →
      Atomic limits s (.call call) (some .queued) []
        (s.setQueue call.client (some (call.map (fun _ => request) :: rev)))
  | exec {s : Session} {call rev slots next} :
      call.command = .exec → s.pending call.client = some rev →
      BatchReplay limits s.db rev.reverse slots next →
      Atomic limits s (.call call) (some (.exec (slots.map ExecutedSlot.reply))) slots
        { (s.setQueue call.client none) with db := next }
  | advance {s : Session} {now} :
      s.db.now.val ≤ now.val →
      Atomic limits s (.advance now) none [] { s with db := s.db.advance now }
  | sample {s : Session} {key} :
      Atomic limits s (.sample key) none [] { s with db := s.db.sample key }

def runStep (limits : Limits) (s : Session) :
    Input → Option (Option (FrameReply Error) × List ExecutedSlot × Session)
  | .call call =>
    match call.command, s.pending call.client with
    | .command request, none =>
      let (reply, next) := Data.ClockedStore.step limits s.db request
      some (some (.command reply), [], { s with db := next })
    | .multi, none => some (some .multiOK, [], s.setQueue call.client (some []))
    | .enqueue request, some rev =>
      some (some .queued, [], s.setQueue call.client (some (call.map (fun _ => request) :: rev)))
    | .exec, some rev =>
      let (slots, next) := runBatch limits s.db rev.reverse
      some (some (.exec (slots.map ExecutedSlot.reply)), slots, { (s.setQueue call.client none) with db := next })
    | _, _ => none
  | .advance now => if s.db.now.val ≤ now.val then some (none, [], { s with db := s.db.advance now }) else none
  | .sample key => some (none, [], { s with db := s.db.sample key })

inductive Replay (limits : Limits) : Session → List Input → List Observation → Session → Prop where
  | nil {s : Session} : Replay limits s [] [] s
  | cons {s next final : Session} {event : Input} {reply : Option (FrameReply Error)}
      {slots : List ExecutedSlot} {events : List Input} {observations : List Observation} :
      Atomic limits s event reply slots next → Replay limits next events observations final →
      Replay limits s (event :: events) (⟨event, reply, slots, next.db⟩ :: observations) final

def run (limits : Limits) (s : Session) : List Input → Option (List Observation × Session)
  | [] => some ([], s)
  | event :: events => do
    let (reply, slots, next) ← runStep limits s event
    let (observations, final) ← run limits next events
    return (⟨event, reply, slots, next.db⟩ :: observations, final)

def runWire (limits : Limits) (db : Database) (clients : List ClientLog)
    (schedule : Schedule) : Option (List Observation × Database) := do
  let history ← decodeHistory limits clients
  let order ← Trace.scSchedule? history (schedule.filterMap WireHistory.Clocked.Event.call?)
  let events ← tape schedule order
  let (observations, final) ← run limits (Session.start db) events
  return (observations, final.db)

def wireReplay (limits : Limits) (db : Database) (clients : List ClientLog)
    (schedule : Schedule) (observations : List Observation) (final : Database) : Prop :=
  ∃ history order events ending,
    Framed limits clients history ∧
    Trace.scSchedule? history (schedule.filterMap WireHistory.Clocked.Event.call?) = some order ∧
    tape schedule order = some events ∧
    Replay limits (Session.start db) events observations ending ∧ final = ending.db

end Silmaril.Servers.Redis.WireExec.Clocked

end
