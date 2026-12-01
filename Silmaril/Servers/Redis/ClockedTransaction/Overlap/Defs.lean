module

public import Silmaril.Servers.Redis.ClockedTransaction.Defs
public import Silmaril.Servers.Redis.ClockedSession.Overlap.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.ClockedTransaction.Overlap

open ClockedSession (Server)
open Lifetime (Millis)

namespace Clean

abbrev Input := ClockedSession.Wire.Input

def liftAction : ClockedSession.Wire.Action → Action
  | .command request | .enqueue request => .command (.session request)
  | .multi => .multi
  | .exec => .exec

def liftInput : Input → ClockedTransaction.Input
  | .call call => .call (call.map liftAction)
  | .advance now => .advance now
  | .sample db key => .sample db key

def liftSlot (slot : ClockedSession.Wire.ExecutedSlot) : ExecutedSlot :=
  ⟨slot.origin.map .session, .session slot.reply, slot.after⟩

def liftReply : ClockedSession.Wire.FrameReply → Reply
  | .ok => .ok
  | .immediate reply => .immediate (.session reply)
  | .queued => .queued
  | .exec replies => .exec (replies.map .session)
  | .error reason => .error (match reason with
    | .rejected reason => .rejected (.session reason)
    | .nestedMulti => .nestedMulti
    | .execWithoutMulti => .execWithoutMulti
    | .discardWithoutMulti => .discardWithoutMulti
    | .execAbort reason => .execAbort reason)

def liftQueue : Option (History ClockedSession.Wire.Request) → Queue
  | none => .idle
  | some rev => .multi (rev.map (Invocation.map .session)) false

def liftState (s : ClockedSession.Wire.State) : State :=
  ⟨s.server, fun client => liftQueue (s.pending client)⟩

def liftObservation (obs : ClockedSession.Wire.Observation) : Observation :=
  ⟨liftInput obs.event, obs.reply.map liftReply, obs.slots.map liftSlot, liftState obs.after⟩

/-- The flat B4 log keeps the B3 client, bytes and all administrative slots. -/
def liftClientLog (log : WireExec.ClientLog) : WireHistory.ClientLog :=
  ⟨log.client, log.bytes, log.layout.slots⟩

end Clean

namespace Legacy

abbrev Server := SessionTransaction.Server Store Redis.Command
abbrev Handler := SessionTransaction.Command Redis.Command
abbrev Action := Transaction.Dispatch.Request Handler SessionTransaction.Rejection
abbrev Reply := SessionTransaction.Response Redis.Reply
abbrev Position := Nat → Nat × Nat
abbrev Call := Nat × (Nat × Action)

def liftHandler : Handler → ClockedTransaction.Handler
  | .session command => .session (.session (ClockedSession.Overlap.liftCommand command))
  | .handlerError reason => .session (.handlerError reason)

def liftHandlerReply : SessionTransaction.Reply Redis.Reply → HandlerReply
  | .session reply => .session (.session (ClockedSession.Overlap.liftReply reply))
  | .handlerError reason => .session (.handlerError reason)

def liftRejection : SessionTransaction.Rejection → Rejection
  | .transaction (.wrongArity (.core name)) => .dataWrongArity name.token
  | reason => .session reason

def liftReply : Reply → ClockedTransaction.Reply
  | .ok => .ok
  | .immediate reply => .immediate (liftHandlerReply reply)
  | .queued => .queued
  | .exec replies => .exec (replies.map liftHandlerReply)
  | .error reason => .error (match reason with
    | .rejected reason => .rejected (liftRejection reason)
    | .nestedMulti => .nestedMulti
    | .execWithoutMulti => .execWithoutMulti
    | .discardWithoutMulti => .discardWithoutMulti
    | .execAbort reason => .execAbort reason)

def liftAction : Action → ClockedTransaction.Action
  | .command handler => .command (liftHandler handler)
  | .multi => .multi
  | .exec => .exec
  | .discard => .discard
  | .rejected reason => .rejected (liftRejection reason)

def toRequest (id : Nat) : Action → SessionTransaction.Request Redis.Command
  | .command handler => .command (id, handler)
  | .multi => .multi
  | .exec => .exec
  | .discard => .discard
  | .rejected reason => .rejected reason

def liftCall (position : Position) (call : Call) : Invocation ClockedTransaction.Action :=
  ⟨call.1, call.2.1, liftAction call.2.2, (position call.1).1, (position call.1).2⟩

def liftOrigin (position : Position) (client : Nat) (entry : SessionTransaction.Entry Redis.Command) :
    Invocation ClockedTransaction.Handler :=
  ⟨entry.1, client, liftHandler entry.2, (position entry.1).1, (position entry.1).2⟩

def liftQueue (position : Position) (client : Nat) :
    Transaction.Dispatch.Queue (SessionTransaction.Entry Redis.Command) → Queue
  | .idle => .idle
  | .multi rev dirty => .multi (rev.map (liftOrigin position client)) dirty

/-- Legacy stores embed as persistent entries. Extra frame positions are supplied
by the caller, uniformly for pending and new occurrences. -/
def liftState (position : Position) (now : Millis) (s : Server) : State :=
  ⟨ClockedSession.Overlap.ofSession now s.session, fun client => liftQueue position client (s.queues client)⟩

def schedule (calls : List Call) : List (Nat × SessionTransaction.ScheduledRequest Redis.Command) :=
  calls.map fun call => (call.1, call.2.1, toRequest call.1 call.2.2)

def tape (position : Position) (calls : List Call) : List ClockedTransaction.Input :=
  calls.map fun call => .call (liftCall position call)

def observedReplies (log : List Observation) : List (Nat × Nat × Option ClockedTransaction.Reply) :=
  log.filterMap fun obs => match obs.event with
    | .call call => some (call.id, call.client, obs.reply)
    | _ => none

end Legacy
end Silmaril.Servers.Redis.ClockedTransaction.Overlap
