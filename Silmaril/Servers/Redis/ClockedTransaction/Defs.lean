module

public import Silmaril.Servers.Redis.ClockedSession.Wire.Defs

/-!
Redis 8.12.0 standalone primary, fixed live ordinary clients and no watches.
The shared legacy dispatcher owns all queue transitions. Each EXEC uses one B3
snapshot and threads the database map and issuing client's selection through
its FIFO. Every slot retains the complete original invocation and post-state.

A tape supplies all outer commands, clock advances and active expiry samples.
There is no scheduling boundary inside EXEC. An admitted command may fail in its
handler, including during EXEC. These replies occupy their own positions.
-/

@[expose] public section

namespace Silmaril.Servers.Redis.ClockedTransaction

open Data (Limits)
open ClockedSession (Server)

inductive Handler where
  | session (request : ClockedSession.Wire.Request)
  | invalidRangeInteger
  | invalidScoreBound
  deriving DecidableEq, Repr

inductive HandlerReply where
  | session (reply : ClockedSession.Wire.HandlerReply)
  | invalidScoreBound
  deriving Repr

inductive Rejection where
  | session (reason : SessionTransaction.Rejection)
  | dataWrongArity (name : Bytes)
  deriving DecidableEq, Repr

def Rejection.aborts : Rejection → Bool
  | .session reason => reason.aborts
  | .dataWrongArity _ => false

abbrev Action := Transaction.Dispatch.Request Handler Rejection
abbrev Reply := Transaction.Dispatch.Response HandlerReply Rejection
abbrev Queue := Transaction.Dispatch.Queue (Invocation Handler)
abbrev Input := ClockedSession.Event (Invocation Action)

def retainedOrigins : Queue → History Handler
  | .idle => []
  | .multi rev _ => rev

structure State where
  server : Server
  queues : Nat → Queue

def State.start (server : Server) : State := ⟨server, fun _ => .idle⟩

def execute (limits : Limits) (s : Server) (client : Nat) : Handler → HandlerReply × Server
  | .session request =>
    let (reply, next) := ClockedSession.Wire.execute limits s client request
    (.session reply, next)
  | .invalidRangeInteger => (.session (.session (.data (.error (.data .integerOutOfRange)))), s)
  | .invalidScoreBound => (.invalidScoreBound, s)

structure ExecutedSlot where
  origin : Invocation Handler
  reply : HandlerReply
  after : Server

inductive BatchReplay (limits : Limits) (client : Nat) :
    Server → History Handler → List ExecutedSlot → Server → Prop where
  | nil {s} : BatchReplay limits client s [] [] s
  | cons {s next final origin reply fifo slots} :
      execute limits s client origin.command = (reply, next) →
      BatchReplay limits client next fifo slots final →
      BatchReplay limits client s (origin :: fifo) (⟨origin, reply, next⟩ :: slots) final

def runBatch (limits : Limits) (client : Nat) (s : Server) :
    History Handler → List ExecutedSlot × Server
  | [] => ([], s)
  | origin :: fifo =>
    let (reply, next) := execute limits s client origin.command
    let (slots, final) := runBatch limits client next fifo
    (⟨origin, reply, next⟩ :: slots, final)

/-- Only clean EXEC gets a FIFO, which may be empty. -/
def execFIFO : Action → Queue → Option (History Handler)
  | .exec, .multi rev false => some rev.reverse
  | _, _ => none

def toRequest (call : Invocation Action) : Transaction.Dispatch.Request (Invocation Handler) Rejection :=
  match call.command with
  | .command handler => .command (call.map fun _ => handler)
  | .multi => .multi
  | .exec => .exec
  | .discard => .discard
  | .rejected reason => .rejected reason

def dispatchUsing (limits : Limits) (s : State) (call : Invocation Action)
    (batch : Server → History Handler → List ExecutedSlot × Server) :
    Reply × List ExecutedSlot × State :=
  let runOne := fun (state : List ExecutedSlot × Server) (origin : Invocation Handler) =>
    let (reply, next) := execute limits state.2 call.client origin.command
    (reply, ([], next))
  let runQueued := fun (state : List ExecutedSlot × Server) fifo =>
    let (slots, next) := batch state.2 fifo
    (slots.map ExecutedSlot.reply, (slots, next))
  let result :=
    Transaction.Dispatch.stepWith runOne runQueued Rejection.aborts ([], s.server)
      (s.queues call.client) (toRequest call)
  (result.1, result.2.2.1,
    ⟨result.2.2.2, fun client => if client = call.client then result.2.1 else s.queues client⟩)

def dispatch (limits : Limits) (s : State) (call : Invocation Action) :
    Reply × List ExecutedSlot × State :=
  dispatchUsing limits s call (runBatch limits call.client)

/-- Replay one client's queue alone. The unit execution callbacks erase data
and replies while retaining the exact stateful dispatch policy and origins. -/
def queueFrame (client : Nat) (queue : Queue) : Input → Queue
  | .call call =>
    if client = call.client then
      (Transaction.Dispatch.stepWith (fun _ _ => ((), ())) (fun _ _ => ([], ()))
        Rejection.aborts () queue (toRequest call)).2.1
    else queue
  | _ => queue

/-- These calls end with the issuing queue idle, including idle control errors. -/
def Closes : Action → Prop
  | .exec | .discard => True
  | .rejected rejection => rejection.aborts = true
  | _ => False

structure Observation where
  event : Input
  reply : Option Reply
  slots : List ExecutedSlot
  after : State

/-- Supply an independently justified batch result precisely when the dispatcher
will consume one. The legacy controls determine all other responses. -/
inductive BatchResult (limits : Limits) (s : State) (call : Invocation Action) :
    List ExecutedSlot × Server → Prop where
  | other : execFIFO call.command (s.queues call.client) = none →
      BatchResult limits s call ([], s.server)
  | exec {fifo slots next} : execFIFO call.command (s.queues call.client) = some fifo →
      BatchReplay limits call.client s.server fifo slots next →
      BatchResult limits s call (slots, next)

inductive Atomic (limits : Limits) :
    State → Input → Option Reply → List ExecutedSlot → State → Prop where
  | call {s call batch reply slots next} :
      BatchResult limits s call batch →
      dispatchUsing limits s call (fun _ _ => batch) = (reply, slots, next) →
      Atomic limits s (.call call) (some reply) slots next
  | advance {s now} :
      s.server.now.val ≤ now.val →
      Atomic limits s (.advance now) none [] { s with server := { s.server with now } }
  | sample {s db key} :
      Atomic limits s (.sample db key) none [] { s with server := s.server.sample db key }

def runStep (limits : Limits) (s : State) : Input → Option (Option Reply × List ExecutedSlot × State)
  | .call call =>
    let (reply, slots, next) := dispatch limits s call
    some (some reply, slots, next)
  | .advance now =>
    if s.server.now.val ≤ now.val then some (none, [], { s with server := { s.server with now } })
    else none
  | .sample db key => some (none, [], { s with server := s.server.sample db key })

inductive Replay (limits : Limits) : State → List Input → List Observation → State → Prop where
  | nil {s} : Replay limits s [] [] s
  | cons {s next final event reply slots events observations} :
      Atomic limits s event reply slots next → Replay limits next events observations final →
      Replay limits s (event :: events) (⟨event, reply, slots, next⟩ :: observations) final

abbrev Outcome := List Observation × State

def run (limits : Limits) (s : State) : List Input → Option Outcome
  | [] => some ([], s)
  | event :: events => do
    let (reply, slots, next) ← runStep limits s event
    let (observations, final) ← run limits next events
    return (⟨event, reply, slots, next⟩ :: observations, final)

end Silmaril.Servers.Redis.ClockedTransaction

end
