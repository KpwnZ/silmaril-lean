module

public import Silmaril.Servers.Redis.Blocks.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Transaction

/-- Names in the dispatch slice, used for command-table arity rejections. -/
inductive Name where
  | core (name : CommandName)
  | multi | exec | discard
  deriving DecidableEq, Repr

/-- Rejections before handler dispatch. `wrongArity` refers to Redis's command-table
check. Handler-level option parsing and commands outside this slice are separate. -/
inductive Rejection where
  | unknownCommand
  | wrongArity (name : Name)
  deriving DecidableEq, Repr

/-- Decoded requests in the standalone, single-database profile. Command occurrence IDs
come from the caller and are retained in the underlying block model. -/
inductive Request where
  | command (id : Nat) (command : Command)
  | multi | exec | discard
  | rejected (reason : Rejection)
  deriving DecidableEq, Repr

inductive AbortReason where
  | previousErrors
  | wrongArity
  deriving DecidableEq, Repr

inductive DispatchError where
  | rejected (reason : Rejection)
  | nestedMulti | execWithoutMulti | discardWithoutMulti
  | execAbort (reason : AbortReason)
  deriving DecidableEq, Repr

inductive Response where
  | ok
  | immediate (reply : Reply)
  | queued
  | exec (replies : List Reply)
  | error (reason : DispatchError)
  deriving DecidableEq, Repr

/-- The positional replies produced by core command execution in this dispatch. -/
def Response.commandReplies : Response → List Reply
  | .immediate reply => [reply]
  | .exec replies => replies
  | _ => []

/-- A transaction belongs to one client. The queue stores newest commands first.
The dirty flag represents `CLIENT_DIRTY_EXEC`. -/
inductive ClientState where
  | idle
  | multi (queueRev : Block) (dirty : Bool)
  deriving DecidableEq, Repr

def ClientState.markDirty : ClientState → ClientState
  | .idle => .idle
  | .multi queue _ => .multi queue true

/-- Dispatch against the client's current logical store. A clean EXEC takes that store
as its starting point and returns all replies in FIFO order, including handler errors. -/
def ClientState.dispatch (store : Store) (state : ClientState) (request : Request) :
    Response × ClientState × Store :=
  match request, state with
  | .multi, .idle => (.ok, .multi [] false, store)
  | .multi, .multi .. => (.error .nestedMulti, state, store)
  | .discard, .idle => (.error .discardWithoutMulti, .idle, store)
  | .discard, .multi .. => (.ok, .idle, store)
  | .exec, .idle => (.error .execWithoutMulti, .idle, store)
  | .exec, .multi _ true => (.error (.execAbort .previousErrors), .idle, store)
  | .exec, .multi queue false =>
    let result := run store queue.reverse
    (.exec (result.1.map State.Op.resp), .idle, result.2)
  | .command _ command, .idle =>
    let result := step store command
    (.immediate result.1, .idle, result.2)
  | .command id command, .multi queue false =>
    (.queued, .multi ((id, command) :: queue) false, store)
  | .command .., .multi _ true => (.queued, state, store)
  | .rejected (.wrongArity .exec), _ => (.error (.execAbort .wrongArity), .idle, store)
  | .rejected reason, _ => (.error (.rejected reason), state.markDirty, store)

/-- The core commands executed by this dispatch. Empty blocks include administrative
and queue-only steps, as well as an EXEC of an empty queue. -/
def ClientState.executedBlock (state : ClientState) (request : Request) : Block :=
  match request, state with
  | .command id command, .idle => [(id, command)]
  | .exec, .multi queue false => queue.reverse
  | _, _ => []

/-- Server state for fixed client identities sharing one logical database. -/
structure Server where
  store : Store
  clients : Nat → ClientState

def Server.empty : Server := ⟨Store.empty, fun _ => .idle⟩

/-- A request labeled by its client identity. -/
abbrev ScheduledRequest := Nat × Request

/-- One server step updates only the requesting client's transaction state. -/
def Server.dispatch (server : Server) (client : Nat) (request : Request) : Response × Server :=
  let result := (server.clients client).dispatch server.store request
  (result.1, ⟨result.2.2, fun id => if id = client then result.2.1 else server.clients id⟩)

def Server.atomic : State.Atomic Server ScheduledRequest Response :=
  State.Atomic.ofFun fun server (client, request) => server.dispatch client request

/-- Interpret an already ordered schedule, with a scheduling boundary at every dispatch. -/
def Server.run : Server → List ScheduledRequest → List Response × Server
  | server, [] => ([], server)
  | server, (client, request) :: rest =>
    let head := server.dispatch client request
    let tail := head.2.run rest
    (head.1 :: tail.1, tail.2)

/-- Project the schedule to one whole core-command block per dispatch. -/
def Server.executionBlocks : Server → List ScheduledRequest → List Block
  | _, [] => []
  | server, (client, request) :: rest =>
    (server.clients client).executedBlock request ::
      (server.dispatch client request).2.executionBlocks rest

end Silmaril.Servers.Redis.Transaction

end
