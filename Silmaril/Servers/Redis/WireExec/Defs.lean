module

public import Silmaril.Servers.Redis.WireHistory.Defs
public import Silmaril.Servers.Redis.Data.TypedExec.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireExec

open WireHistory (Request Slot)
open Data (Limits)
open Data.AdmissibleHistory (Completed Outcome)
open Data.TypedExec (Action ActionReply)

/-- Observations at completed request frames. EXEC carries concrete handler replies,
including errors and arrays at their original positions. -/
inductive FrameReply (HandlerError : Type := Data.Error) where
  | multiOK
  | queued
  | command (reply : Except HandlerError Data.Reply)
  | exec (replies : List (Except HandlerError Data.Reply))

/-- The projection is used only at scheduled IDs, where completion checks the reply tag. -/
def FrameReply.actionReply {HandlerError : Type} :
    FrameReply HandlerError → ActionReply (Except HandlerError Data.Reply)
  | .command reply => .command reply
  | .exec replies => .exec replies
  | .multiOK | .queued => .command (.ok .null)

inductive Control where
  | multi | exec

def Control.token : Control → Bytes
  | .multi => ListArgv.ascii "MULTI"
  | .exec => ListArgv.ascii "EXEC"

def Control.read (control : Control) (bytes : Bytes) : Option Bytes :=
  match Wire.readFrame bytes with
  | .ok ([word], rest) => if foldName word = control.token then some rest else none
  | _ => none

/-- Slots bound frame reads. A client may have a single completed transaction, with
admitted unbatched commands before and after it, or only unbatched commands. -/
inductive Layout where
  | commands (slots : List Slot)
  | transaction (before : List Slot) (multi : Slot) (queued : List Slot)
      (exec : Slot) (after : List Slot)

def Layout.slots : Layout → List Slot
  | .commands slots => slots
  | .transaction before multi queued exec after => before ++ (multi :: queued) ++ (exec :: after)

def FrameReply.isCommand {HandlerError : Type} : FrameReply HandlerError → Bool
  | .command _ => true
  | _ => false

def FrameReply.isMultiOK {HandlerError : Type} : FrameReply HandlerError → Bool
  | .multiOK => true
  | _ => false

def FrameReply.isQueued {HandlerError : Type} : FrameReply HandlerError → Bool
  | .queued => true
  | _ => false

def FrameReply.isExec {HandlerError : Type} (size : Nat) : FrameReply HandlerError → Bool
  | .exec replies => replies.length == size
  | _ => false

def Layout.acceptsReplies {HandlerError : Type} (reply : Nat → FrameReply HandlerError) : Layout → Bool
  | .commands slots => slots.all fun slot => (reply slot.id).isCommand
  | .transaction before multi queued exec after =>
    (reply multi.id).isMultiOK &&
      queued.all (fun slot => (reply slot.id).isQueued) &&
      (reply exec.id).isExec queued.length &&
      (before ++ after).all (fun slot => (reply slot.id).isCommand)

structure ClientLog where
  client : Nat
  bytes : Bytes
  layout : Layout

def invoke {Req : Type} (client : Nat) (slot : Slot) (request : Req) : Invocation Req :=
  ⟨slot.id, client, request, slot.invoked, slot.returned⟩

structure Batch (Req : Type := Request) where
  multi : Slot
  queued : History Req
  exec : Slot

def Batch.fifo {Req : Type} (batch : Batch Req) : List Req :=
  batch.queued.map Invocation.command

/-- The outer occurrence is the EXEC frame. The MULTI and queued frame metadata
remain available in the decoded batch. -/
def Batch.call {Req : Type} (client : Nat) (batch : Batch Req) : Invocation (Action Req) :=
  invoke client batch.exec (.exec batch.fifo)

/-- Pair each original queued frame ID with its EXEC-local operation. -/
def Batch.occurrences {Req Resp : Type} (batch : Batch Req) (replies : List Resp) :
    List (Nat × State.Op Req Resp) :=
  (batch.queued.map Invocation.id).zip (Data.TypedExec.batchLog batch.fifo replies)

structure Decoded (Req : Type := Request) where
  before : History Req
  batch : Option (Batch Req)
  after : History Req

def Decoded.calls {Req : Type} (client : Nat) (log : Decoded Req) : History (Action Req) :=
  log.before.map (Invocation.map .command) ++
    (log.batch.map (Batch.call client)).toList ++ log.after.map (Invocation.map .command)

/-- Read a bounded prefix using the supplied argv router. -/
def decodePrefixWith {Req Err : Type} (decodeArgv : List Bytes → Except Err Req)
    (client : Nat) (bytes : Bytes) : List Slot → Option (History Req × Bytes)
  | [] => some ([], bytes)
  | slot :: slots =>
    match Wire.readFrame bytes with
    | .ok (argv, rest) => do
      let request ← (decodeArgv argv).toOption
      let (calls, suffix) ← decodePrefixWith decodeArgv client rest slots
      return (invoke client slot request :: calls, suffix)
    | .error _ => none

abbrev decodePrefix := decodePrefixWith WireHistory.decode

/-- A bounded prefix consists of an exact framed log followed by an arbitrary suffix. -/
def CommandPrefixWith {Req : Type} (frames : Nat → Bytes → List Slot → History Req → Prop)
    (client : Nat) (bytes : Bytes) (slots : List Slot) (calls : History Req) (rest : Bytes) : Prop :=
  ∃ framed, frames client framed slots calls ∧ bytes = framed ++ rest

abbrev CommandPrefix := CommandPrefixWith WireHistory.Decodes

def Control.Prefix (control : Control) (bytes rest : Bytes) : Prop :=
  ∃ frame word, Wire.Frame frame [word] ∧ foldName word = control.token ∧ bytes = frame ++ rest

/-- Consume the specified bounded layout and require an empty final suffix. -/
def decodeClientWith {Req Err : Type} (decodeArgv : List Bytes → Except Err Req)
    (log : ClientLog) : Option (Decoded Req) := do
  match log.layout with
  | .commands slots =>
    let calls ← WireHistory.decodeLogWith decodeArgv log.client log.bytes slots
    return ⟨calls, none, []⟩
  | .transaction before multi queued exec after =>
    let (front, atMulti) ← decodePrefixWith decodeArgv log.client log.bytes before
    let atQueue ← Control.multi.read atMulti
    let (fifo, atExec) ← decodePrefixWith decodeArgv log.client atQueue queued
    let atAfter ← Control.exec.read atExec
    let back ← WireHistory.decodeLogWith decodeArgv log.client atAfter after
    return ⟨front, some ⟨multi, fifo, exec⟩, back⟩

abbrev decodeClient := decodeClientWith WireHistory.decode

inductive DecodesWith {Req : Type} (frames : Nat → Bytes → List Slot → History Req → Prop)
    (client : Nat) (bytes : Bytes) : Layout → Decoded Req → Prop where
  | commands {slots calls} : frames client bytes slots calls →
      DecodesWith frames client bytes (.commands slots) ⟨calls, none, []⟩
  | transaction {before multi queued exec after front fifo back atMulti atQueue atExec atAfter} :
      CommandPrefixWith frames client bytes before front atMulti →
      Control.multi.Prefix atMulti atQueue →
      CommandPrefixWith frames client atQueue queued fifo atExec →
      Control.exec.Prefix atExec atAfter →
      frames client atAfter after back →
      DecodesWith frames client bytes (.transaction before multi queued exec after)
        ⟨front, some ⟨multi, fifo, exec⟩, back⟩

abbrev Decodes := DecodesWith WireHistory.Decodes

namespace Decodes
export DecodesWith (commands transaction)
end Decodes

/-- Include administrative frames when validating occurrence IDs and event positions. -/
def frameHistory (clients : List ClientLog) : History Unit :=
  clients.flatMap fun log => log.layout.slots.map fun slot => invoke log.client slot ()

def ClientLog.inOrder (log : ClientLog) : Prop :=
  log.layout.slots.Pairwise fun first second =>
    first.invoked < second.invoked ∧ first.returned < second.returned

/-- The finite metadata and reply premises for a clean completed log. Byte grammar
is checked separately by the decoder. -/
def Clean {HandlerError : Type} (clients : List ClientLog) (reply : Nat → FrameReply HandlerError) : Prop :=
  (clients.map ClientLog.client).Nodup ∧ (frameHistory clients).Valid ∧
    ∀ log ∈ clients, log.inOrder ∧ log.layout.acceptsReplies reply = true

instance {HandlerError : Type} (clients : List ClientLog) (reply : Nat → FrameReply HandlerError) : Decidable (Clean clients reply) := by
  unfold Clean History.Valid ClientLog.inOrder
  infer_instance

/-- Replay only unbatched commands and EXEC. The queue acknowledgments have no
handler execution, and every EXEC takes the store at its outer schedule position. -/
def completeWith {Req Err HandlerError : Type} (decodeArgv : List Bytes → Except Err Req)
    (clients : List ClientLog) (reply : Nat → FrameReply HandlerError) :
    Option (Completed (Action Req) (ActionReply (Except HandlerError Data.Reply))) := do
  if Clean clients reply then
    let calls ← clients.mapM fun log => (decodeClientWith decodeArgv log).map (Decoded.calls log.client)
    return ⟨calls.flatten, FrameReply.actionReply ∘ reply⟩
  else none

abbrev complete := completeWith (HandlerError := Data.Error) WireHistory.decode

/-- Use the router's concrete handler observations at singleton and EXEC slots. -/
def observedAtomic (limits : Limits) : State.Atomic Data.Store Action ActionReply :=
  Data.TypedExec.atomicWith (WireHistory.observedStep limits)

def wireReplayWith {Req Err HandlerError : Type} (decodeArgv : List Bytes → Except Err Req)
    (step : State.Atomic Data.Store Req (Except HandlerError Data.Reply))
    (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → FrameReply HandlerError) (choices : List Nat)
    (outcome : Outcome (Action Req) (ActionReply (Except HandlerError Data.Reply))) : Prop :=
  ∃ history, completeWith decodeArgv clients reply = some history ∧
    Data.AdmissibleHistory.replay (Data.TypedExec.atomicWith step) initial (history, choices) outcome

def wireReplay (limits : Limits) : Data.Store → List ClientLog →
    (Nat → FrameReply) → List Nat → Outcome Action ActionReply → Prop :=
  wireReplayWith WireHistory.decode (WireHistory.observedStep limits)

end Silmaril.Servers.Redis.WireExec

end
