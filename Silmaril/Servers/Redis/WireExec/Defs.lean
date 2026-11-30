module

public import Silmaril.Servers.Redis.WireHistory.Defs
public import Silmaril.Servers.Redis.Data.TypedExec.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireExec

open WireHistory (Request Slot)
open Data (Limits Response)
open Data.AdmissibleHistory (Completed Outcome)
open Data.TypedExec (Action ActionReply)

/-- Observations at completed request frames. EXEC carries concrete handler replies,
including errors and arrays at their original positions. -/
inductive FrameReply where
  | multiOK
  | queued
  | command (reply : Response)
  | exec (replies : List Response)

/-- The projection is used only at scheduled IDs, where completion checks the reply tag. -/
def FrameReply.actionReply : FrameReply → ActionReply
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

def FrameReply.isCommand : FrameReply → Bool
  | .command _ => true
  | _ => false

def FrameReply.isMultiOK : FrameReply → Bool
  | .multiOK => true
  | _ => false

def FrameReply.isQueued : FrameReply → Bool
  | .queued => true
  | _ => false

def FrameReply.isExec (size : Nat) : FrameReply → Bool
  | .exec replies => replies.length == size
  | _ => false

def Layout.acceptsReplies (reply : Nat → FrameReply) : Layout → Bool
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

structure Batch where
  multi : Slot
  queued : History Request
  exec : Slot

def Batch.fifo (batch : Batch) : List Request :=
  batch.queued.map Invocation.command

/-- The outer occurrence is the EXEC frame. The MULTI and queued frame metadata
remain available in the decoded batch. -/
def Batch.call (client : Nat) (batch : Batch) : Invocation Action :=
  invoke client batch.exec (.exec batch.fifo)

/-- Pair each original queued frame ID with its EXEC-local operation. -/
def Batch.occurrences (batch : Batch) (replies : List Response) :
    List (Nat × State.Op Request Response) :=
  (batch.queued.map Invocation.id).zip (Data.TypedExec.batchLog batch.fifo replies)

structure Decoded where
  before : History Request
  batch : Option Batch
  after : History Request

def Decoded.calls (client : Nat) (log : Decoded) : History Action :=
  log.before.map (Invocation.map .command) ++
    (log.batch.map (Batch.call client)).toList ++ log.after.map (Invocation.map .command)

/-- Read a bounded prefix of admitted frames using the existing list/hash/set router. -/
def decodePrefix (client : Nat) (bytes : Bytes) : List Slot → Option (History Request × Bytes)
  | [] => some ([], bytes)
  | slot :: slots => do
    match WireHistory.decodeFrame bytes with
    | .ok (.ok request, rest) =>
      let (calls, suffix) ← decodePrefix client rest slots
      return (invoke client slot request :: calls, suffix)
    | _ => none

/-- The grammar of the prefix is the existing exact framed log grammar with an arbitrary suffix. -/
def CommandPrefix (client : Nat) (bytes : Bytes) (slots : List Slot)
    (calls : History Request) (rest : Bytes) : Prop :=
  ∃ frames, WireHistory.Decodes client frames slots calls ∧ bytes = frames ++ rest

def Control.Prefix (control : Control) (bytes rest : Bytes) : Prop :=
  ∃ frame word, Wire.Frame frame [word] ∧ foldName word = control.token ∧ bytes = frame ++ rest

/-- Consume the specified bounded layout and require an empty final suffix. -/
def decodeClient (log : ClientLog) : Option Decoded := do
  match log.layout with
  | .commands slots =>
    let calls ← WireHistory.decodeLog log.client log.bytes slots
    return ⟨calls, none, []⟩
  | .transaction before multi queued exec after =>
    let (front, atMulti) ← decodePrefix log.client log.bytes before
    let atQueue ← Control.multi.read atMulti
    let (fifo, atExec) ← decodePrefix log.client atQueue queued
    let atAfter ← Control.exec.read atExec
    let back ← WireHistory.decodeLog log.client atAfter after
    return ⟨front, some ⟨multi, fifo, exec⟩, back⟩

inductive Decodes (client : Nat) (bytes : Bytes) : Layout → Decoded → Prop where
  | commands {slots calls} : WireHistory.Decodes client bytes slots calls →
      Decodes client bytes (.commands slots) ⟨calls, none, []⟩
  | transaction {before multi queued exec after front fifo back atMulti atQueue atExec atAfter} :
      CommandPrefix client bytes before front atMulti →
      Control.multi.Prefix atMulti atQueue →
      CommandPrefix client atQueue queued fifo atExec →
      Control.exec.Prefix atExec atAfter →
      WireHistory.Decodes client atAfter after back →
      Decodes client bytes (.transaction before multi queued exec after)
        ⟨front, some ⟨multi, fifo, exec⟩, back⟩

/-- Include administrative frames when validating occurrence IDs and event positions. -/
def frameHistory (clients : List ClientLog) : History Unit :=
  clients.flatMap fun log => log.layout.slots.map fun slot => invoke log.client slot ()

def ClientLog.inOrder (log : ClientLog) : Prop :=
  log.layout.slots.Pairwise fun first second =>
    first.invoked < second.invoked ∧ first.returned < second.returned

/-- The finite metadata and reply premises for a clean completed log. Byte grammar
is checked separately by the decoder. -/
def Clean (clients : List ClientLog) (reply : Nat → FrameReply) : Prop :=
  (clients.map ClientLog.client).Nodup ∧ (frameHistory clients).Valid ∧
    ∀ log ∈ clients, log.inOrder ∧ log.layout.acceptsReplies reply = true

instance (clients : List ClientLog) (reply : Nat → FrameReply) : Decidable (Clean clients reply) := by
  unfold Clean History.Valid ClientLog.inOrder
  infer_instance

/-- Replay only unbatched commands and EXEC. The queue acknowledgments have no
handler execution, and every EXEC takes the store at its outer schedule position. -/
def complete (clients : List ClientLog) (reply : Nat → FrameReply) :
    Option (Completed Action ActionReply) := do
  if Clean clients reply then
    let calls ← clients.mapM fun log => (decodeClient log).map (Decoded.calls log.client)
    return ⟨calls.flatten, FrameReply.actionReply ∘ reply⟩
  else none

/-- Use the router's concrete handler observations at singleton and EXEC slots. -/
def observedAtomic (limits : Limits) : State.Atomic Data.Store Action ActionReply :=
  fun initial action reply final =>
    match action, reply with
    | .command request, .command response =>
      WireHistory.observedStep limits initial request response final
    | .exec fifo, .exec replies =>
      fifo.length = replies.length ∧
        State.Legal (WireHistory.observedStep limits) initial (Data.TypedExec.batchLog fifo replies) final
    | _, _ => False

def wireReplay (limits : Limits) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → FrameReply) (choices : List Nat) (outcome : Outcome Action ActionReply) : Prop :=
  ∃ history, complete clients reply = some history ∧
    Data.AdmissibleHistory.replay (observedAtomic limits) initial (history, choices) outcome

end Silmaril.Servers.Redis.WireExec

end
