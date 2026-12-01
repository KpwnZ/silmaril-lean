module

public import Silmaril.Servers.Redis.ClockedSession.Defs
public import Silmaril.Servers.Redis.SessionTransaction.Defs
public import Silmaril.Servers.Redis.WireExec.Clocked.Defs

/-!
Bounded inline and positive RESP2 frames for the B2 clocked argv grammar plus
SELECT, PING and ECHO. A completed client log contains unbatched commands or
one completed clean MULTI/EXEC with any finite FIFO (including empty), with
unbatched commands allowed on either side. IDs are global. A supplied order
includes every outer frame, advance and explicit (DB, key) sample. Frame
positions specify program order on each connection. The supplied schedule
fixes the order across connections and supplies the clock snapshots.

Correct-arity SELECT with a malformed integer or signed-32 overflow is
admitted and yields a handler error when executed. A signed-32 SELECT is
range-checked against the configured databases when executed. PING's excess
arguments are a handler error on the pinned command-table route. Wrong-arity
SELECT and ECHO are outside clean admission, as are unsupported/malformed
frames, WATCH, DISCARD, dirty queues, subscribed clients and cluster dispatch.

The ordinary standalone Redis interpretation starts from a well-formed server
and inherits B2 ingress and signed
rounding premises at each handler's own input database, including in EXEC.
Ingress includes buffered and queued argv bytes, and the finite queue count
must be representable in Redis. Time, DB samples and other client events
occur only between outer frames. The model gives logical replies and retained
state with supplied samples. Automatic expiry scheduling, general wire reply
serialization and refinement to the Redis implementation are outside scope.
-/

@[expose] public section

namespace Silmaril.Servers.Redis.ClockedSession.Wire

open Data (Limits)
open WireHistory (Slot)
open WireExec (ClientLog Decoded)
open WireExec.Clocked (FramedWith decodeHistoryWith)

abbrev DataCommand := Data.ClockedStore.Command
abbrev Request := SessionTransaction.Command DataCommand
abbrev HandlerReply := SessionTransaction.Reply Data.ClockedStore.Response
abbrev FrameReply := SessionTransaction.Response Data.ClockedStore.Response
abbrev Action := WireExec.Clocked.Action Request

/-- Session controls own their argv, including both admission failures and
deferred handler errors. Unrecognized names fall through to B2. -/
def decodeControl : List Bytes → Option (Except SessionTransaction.Rejection Request)
  | [] => none
  | word :: args =>
    let name := foldName word
    if name = ListArgv.ascii "SELECT" then
      some (match args with
      | [operand] => .ok (match Session.parseIndex operand with
        | .ok index => .session (.select index)
        | .error .integerOutOfRange => .handlerError .selectIntegerOutOfRange
        | .error _ => .handlerError .invalidSelectInteger)
      | _ => .error .selectWrongArity)
    else if name = ListArgv.ascii "PING" then
      some (.ok (match args with
      | [] => .session (.ping none)
      | [message] => .session (.ping (some message))
      | _ => .handlerError .pingWrongArity))
    else if name = ListArgv.ascii "ECHO" then
      some (match args with
      | [message] => .ok (.session (.echo message))
      | _ => .error .echoWrongArity)
    else none

def ofData (command : DataCommand) : Request := .session (.data command)

def decode (limits : Limits) (argv : List Bytes) :
    Except (Sum ClockedArgv.Error SessionTransaction.Rejection) Request :=
  match decodeControl argv with
  | none => ((ClockedArgv.decode limits argv).map ofData).mapError Sum.inl
  | some admission =>
    if ClockedArgv.Fits limits argv then admission.mapError Sum.inr else .error (.inl .limits)

def Parses (limits : Limits) (argv : List Bytes) (command : Request) : Prop :=
  (decodeControl argv = none ∧ ∃ data, ClockedArgv.Parses limits argv data ∧ ofData data = command) ∨
    (ClockedArgv.Fits limits argv ∧ decodeControl argv = some (.ok command))

abbrev decodeClient (limits : Limits) := WireExec.decodeClientWithAt limits.maxBulkLen (decode limits)

abbrev Decodes (limits : Limits) :=
  WireExec.DecodesWithAt limits.maxBulkLen (WireHistory.DecodesWithAt limits.maxBulkLen (Parses limits))

abbrev Framed (limits : Limits) := FramedWith (Decodes limits)
abbrev decodeHistory (limits : Limits) := decodeHistoryWith (decodeClient limits)

abbrev Input := Event (Invocation Action)

/-- Call positions carry indices into the remaining history, as in B2's SC
scheduler. The actual frame IDs and event positions stay on the invocations. -/
abbrev Schedule := List (Event Nat)

def call? {A : Type} : Event A → Option A
  | .call call => some call
  | .advance _ => none
  | .sample _ _ => none

def shape {A : Type} : Event A → Event Unit
  | .call _ => .call ()
  | .advance now => .advance now
  | .sample db key => .sample db key

/-- Install scheduled invocations at outer call positions, keeping advances
and samples in their supplied positions. -/
def tape : Schedule → History Action → Option (List Input)
  | [], [] => some []
  | .call _ :: events, call :: calls => (tape events calls).map (Event.call call :: ·)
  | .advance now :: events, calls => (tape events calls).map (Event.advance now :: ·)
  | .sample db key :: events, calls => (tape events calls).map (Event.sample db key :: ·)
  | _, _ => none

/-- Execute one admitted handler using the existing session routing and error
representation. The global snapshot is fixed across this transition. -/
def execute (limits : Limits) (s : Server) (client : Nat) (request : Request) :
    HandlerReply × Server :=
  let (reply, session) :=
    SessionTransaction.executeWith (handle limits s.now) client s.session request
  (reply, { s with session })

structure ExecutedSlot where
  origin : Invocation Request
  reply : HandlerReply
  after : Server

/-- A FIFO can execute only handlers, each on the issuing connection. Each
slot records the whole retained state at its exit. -/
inductive BatchReplay (limits : Limits) (client : Nat) :
    Server → History Request → List ExecutedSlot → Server → Prop where
  | nil {s} : BatchReplay limits client s [] [] s
  | cons {s next final origin reply fifo slots} :
      execute limits s client origin.command = (reply, next) →
      BatchReplay limits client next fifo slots final →
      BatchReplay limits client s (origin :: fifo) (⟨origin, reply, next⟩ :: slots) final

def runBatch (limits : Limits) (client : Nat) (s : Server) : History Request → List ExecutedSlot × Server
  | [] => ([], s)
  | origin :: fifo =>
    let (reply, next) := execute limits s client origin.command
    let (slots, final) := runBatch limits client next fifo
    (⟨origin, reply, next⟩ :: slots, final)

structure State where
  server : Server
  /-- Open queues hold the admitted frame invocations in reverse arrival order. -/
  pending : Nat → Option (History Request)

def State.start (server : Server) : State := ⟨server, fun _ => none⟩

def State.setQueue (s : State) (client : Nat) (queue : Option (History Request)) : State :=
  { s with pending := fun c => if c = client then queue else s.pending c }

/-- The chronological projection of one connection's pending origins. -/
def queueFrame (client : Nat) (fifo : Option (History Request)) : Input → Option (History Request)
  | .call call => WireExec.Clocked.Action.queueCall client fifo call
  | _ => fifo

structure Observation where
  event : Input
  reply : Option FrameReply
  slots : List ExecutedSlot
  after : State

inductive Atomic (limits : Limits) :
    State → Input → Option FrameReply → List ExecutedSlot → State → Prop where
  | command {s call request reply next} :
      call.command = .command request → s.pending call.client = none →
      execute limits s.server call.client request = (reply, next) →
      Atomic limits s (.call call) (some (.immediate reply)) [] { s with server := next }
  | multi {s call} :
      call.command = .multi → s.pending call.client = none →
      Atomic limits s (.call call) (some .ok) [] (s.setQueue call.client (some []))
  | enqueue {s call request rev} :
      call.command = .enqueue request → s.pending call.client = some rev →
      Atomic limits s (.call call) (some .queued) []
        (s.setQueue call.client (some (call.map (fun _ => request) :: rev)))
  | exec {s call rev slots next} :
      call.command = .exec → s.pending call.client = some rev →
      BatchReplay limits call.client s.server rev.reverse slots next →
      Atomic limits s (.call call) (some (.exec (slots.map ExecutedSlot.reply))) slots
        { (s.setQueue call.client none) with server := next }
  | advance {s now} :
      s.server.now.val ≤ now.val →
      Atomic limits s (.advance now) none [] { s with server := { s.server with now } }
  | sample {s db key} :
      Atomic limits s (.sample db key) none [] { s with server := s.server.sample db key }

def runStep (limits : Limits) (s : State) :
    Input → Option (Option FrameReply × List ExecutedSlot × State)
  | .call call =>
    match call.command, s.pending call.client with
    | .command request, none =>
      let (reply, next) := execute limits s.server call.client request
      some (some (.immediate reply), [], { s with server := next })
    | .multi, none => some (some .ok, [], s.setQueue call.client (some []))
    | .enqueue request, some rev =>
      some (some .queued, [], s.setQueue call.client (some (call.map (fun _ => request) :: rev)))
    | .exec, some rev =>
      let (slots, next) := runBatch limits call.client s.server rev.reverse
      some (some (.exec (slots.map ExecutedSlot.reply)), slots,
        { (s.setQueue call.client none) with server := next })
    | _, _ => none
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

def runWire (limits : Limits) (s : Server) (clients : List ClientLog)
    (schedule : Schedule) : Option Outcome := do
  let history ← decodeHistory limits clients
  let order ← Trace.scSchedule? history (schedule.filterMap call?)
  let events ← tape schedule order
  run limits (.start s) events

/-- The clean framed relation at the supplied indices and environment positions. -/
def wireReplay (limits : Limits) (s : Server) (clients : List ClientLog)
    (schedule : Schedule) (observations : List Observation) (final : State) : Prop :=
  ∃ history order events,
    Framed limits clients history ∧
    Trace.scSchedule? history (schedule.filterMap call?) = some order ∧
    events.filterMap call? = order ∧ events.map shape = schedule.map shape ∧
    Replay limits (.start s) events observations final

end Silmaril.Servers.Redis.ClockedSession.Wire

end
