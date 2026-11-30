module

public import Silmaril.Servers.Redis.Cluster.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Cluster.Migration

/-- A healthy, fully assigned view with at most one slot open for legacy migration.
The slot's current owner serves as the source throughout this view. -/
structure OpenSlot {Node : Type} (owners : Owners Node) where
  slot : Slot
  importer : Node
  importer_ne_owner : importer ≠ owners slot

structure View (Node : Type) where
  owners : Owners Node
  openSlot : Option (OpenSlot owners)

inductive RoutingError (Node : Type) where
  | crossSlot
  | moved (slot : Slot) (owner : Node)
  | ask (slot : Slot) (importer : Node)
  | tryAgain
  deriving DecidableEq, Repr

inductive DispatchReply (Node : Type) where
  | rejected (reason : RoutingError Node)
  | executed (reply : Reply)
  deriving DecidableEq, Repr

/-- Embed the stable Cluster reply in the larger migration observation. -/
def DispatchReply.ofStable {Node : Type} : Cluster.DispatchReply Node → DispatchReply Node
  | .executed reply => .executed reply
  | .rejected .crossSlot => .rejected .crossSlot
  | .rejected (.moved slot owner) => .rejected (.moved slot owner)

/-- A connection identity is local to the primary that accepted it. Fresh identities start
unarmed. -/
abbrev Connection (Node Client : Type) := Node × Client

structure State (Node Client : Type) where
  stores : Stores Node
  asking : Connection Node Client → Bool

def State.initial {Node Client : Type} (stores : Stores Node) : State Node Client :=
  ⟨stores, fun _ => false⟩

inductive Action where
  | asking
  | core (command : Command)
  deriving DecidableEq, Repr

structure Request (Node Client : Type) where
  connection : Connection Node Client
  action : Action

/-- Redis keeps repeated key occurrences for presence checks. -/
def allKeysPresent (store : Store) (command : Command) : Bool :=
  let (first, rest) := commandKeys command
  (store first).isSome && rest.all (fun key => (store key).isSome)

def anyKeyPresent (store : Store) (command : Command) : Bool :=
  let (first, rest) := commandKeys command
  (store first).isSome || rest.any (fun key => (store key).isSome)

/-- The importer distinguishes a repeat of one key from a request for distinct keys. -/
def hasDistinctKeys (command : Command) : Bool :=
  let (first, rest) := commandKeys command
  rest.any (· != first)

/-- Route in the current view. Slot agreement comes first. At the source, presence decides
between local execution, TRYAGAIN and ASK. At the importer, ASKING opens the route subject
to the distinct-key check. All remaining requests follow ordinary ownership. -/
def route {Node : Type} [DecidableEq Node] (view : View Node) (addressed : Node)
    (store : Store) (asking : Bool) (command : Command) : Except (RoutingError Node) Slot :=
  match commonSlot command with
  | none => .error .crossSlot
  | some slot =>
    let owner := view.owners slot
    let stable := if addressed = owner then .ok slot else .error (.moved slot owner)
    match view.openSlot with
    | none => stable
    | some migration =>
      if slot ≠ migration.slot then stable
      else if addressed = owner then
        if allKeysPresent store command then .ok slot
        else if anyKeyPresent store command then .error .tryAgain
        else .error (.ask slot migration.importer)
      else if addressed = migration.importer && asking then
        if hasDistinctKeys command && !(allKeysPresent store command) then .error .tryAgain
        else .ok slot
      else stable

/-- Process an admitted, completed command. ASKING arms its own connection. Every core
command consumes that connection's flag, including a routing rejection or a core error. -/
def dispatch {Node Client : Type} [DecidableEq Node] [DecidableEq Client]
    (view : View Node) (state : State Node Client) (request : Request Node Client) :
    DispatchReply Node × State Node Client :=
  let connection := request.connection
  let addressed := connection.1
  let setAsking := fun flag other => if other = connection then flag else state.asking other
  match request.action with
  | .asking => (.executed .ok, { state with asking := setAsking true })
  | .core command =>
    let next := { state with asking := setAsking false }
    match route view addressed (state.stores addressed) (state.asking connection) command with
    | .error reason => (.rejected reason, next)
    | .ok _ =>
      let (reply, store) := Redis.step (state.stores addressed) command
      (.executed reply, { next with stores := fun node =>
        if node = addressed then store else state.stores node })

end Silmaril.Servers.Redis.Cluster.Migration

end
