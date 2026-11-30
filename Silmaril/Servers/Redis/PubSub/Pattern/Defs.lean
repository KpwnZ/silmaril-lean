module

public import Silmaril.Servers.Redis.PubSub.Defs
public import Silmaril.Servers.Redis.PubSub.Pattern.Glob.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.PubSub.Pattern

inductive Command where
  | direct (command : PubSub.Command)
  | psubscribe (first : Glob.Name) (rest : List Glob.Name)
  | punsubscribe (patterns : List Bytes)

inductive Event where
  | psubscribed (pattern : Bytes) (count : Nat)
  | punsubscribed (pattern : Option Bytes) (count : Nat)
  | pmessage (pattern channel payload : Bytes)
  deriving DecidableEq, Repr

inductive Output where
  | direct (output : PubSub.Output)
  | array (event : Event)
  | push (event : Event)
  deriving DecidableEq, Repr

def wrap : Protocol → Event → Output
  | .resp2 => .array
  | .resp3 => .push

inductive Delivery where
  | message (channel payload : Bytes)
  | pmessage (pattern channel payload : Bytes)
  deriving DecidableEq, Repr

def Output.delivery? : Output → Option Delivery
  | .direct (.array (.message channel payload)) | .direct (.push (.message channel payload)) =>
    some (.message channel payload)
  | .array (.pmessage pattern channel payload) | .push (.pmessage pattern channel payload) =>
    some (.pmessage pattern channel payload)
  | _ => none

abbrev Names := { names : List Glob.Name // names.Nodup }

def Names.empty : Names := ⟨[], .nil⟩

def Names.add (names : Names) (name : Glob.Name) : Names :=
  if h : name ∈ names.val then names else
    ⟨name :: names.val, List.nodup_cons.mpr ⟨h, names.property⟩⟩

def Names.remove (names : Names) (raw : Bytes) : Names :=
  ⟨names.val.filter (fun name => name.val != raw), names.property.filter _⟩

structure Registry (clients : Nat) where
  direct : PubSub.Registry clients
  patterns : Fin clients → Names

variable {clients : Nat}

def Registry.ofDirect (direct : PubSub.Registry clients) : Registry clients :=
  ⟨direct, fun _ => Names.empty⟩

def Registry.subscriptionCount (registry : Registry clients) (client : Fin clients) : Nat :=
  (registry.direct client).channels.val.length + (registry.patterns client).val.length

def Registry.canPublish (registry : Registry clients) (client : Fin clients) : Bool :=
  registry.direct.canPublish client &&
    ((registry.direct client).protocol == .resp3 || (registry.patterns client).val.isEmpty)

/-- Each distinct raw pattern is listed once, including when several clients
hold the same subscription. List order here is only representational. -/
def Registry.matchingPatterns (registry : Registry clients) (channel : Bytes) : List Glob.Name :=
  ((List.finRange clients).flatMap fun client => (registry.patterns client).val).dedup.filter
    (·.matches channel)

/-- A single dictionary-order witness shared by every recipient of a publish.
Filtering the witness per client preserves their relative order on shared patterns. -/
abbrev PublishOrder (clients : Nat) := (registry : Registry clients) → (channel : Bytes) →
  { order : List Glob.Name // order.Perm (registry.matchingPatterns channel) }

abbrev PunsubscribeOrder := (names : Names) → { order : List Glob.Name // order.Perm names.val }

structure Request (clients : Nat) where
  client : Fin clients
  command : Command
  unsubscribeOrder : UnsubscribeOrder := fun channels => ⟨channels.val, .refl _⟩
  punsubscribeOrder : PunsubscribeOrder := fun names => ⟨names.val, .refl _⟩
  publishOrder : PublishOrder clients := fun registry channel =>
    ⟨registry.matchingPatterns channel, .refl _⟩

def Request.ofDirect (request : PubSub.Request clients) : Request clients :=
  { client := request.client, command := .direct request.command,
    unsubscribeOrder := request.unsubscribeOrder }

abbrev Observation (clients : Nat) := Fin clients → List Output

def patternsFor (registry : Registry clients) (order : List Glob.Name) (client : Fin clients) :
    List Glob.Name :=
  order.filter fun name => (registry.patterns client).val.contains name

/-- One contribution for a direct subscription and one per matching raw pattern
held by the same connection. The order witness does not enter this count. -/
def deliveryCount (registry : Registry clients) (channel : Bytes) : Nat :=
  (registry.direct.recipients channel).length +
    ((List.finRange clients).map fun client =>
      (patternsFor registry (registry.matchingPatterns channel) client).length).sum

namespace Internal

def directWithCount (patterns : Nat) : PubSub.Output → Output
  | .array (.confirmation (.subscribed channel count)) =>
    .direct (.array (.confirmation (.subscribed channel (count + patterns))))
  | .push (.confirmation (.subscribed channel count)) =>
    .direct (.push (.confirmation (.subscribed channel (count + patterns))))
  | .array (.confirmation (.unsubscribed channel count)) =>
    .direct (.array (.confirmation (.unsubscribed channel (count + patterns))))
  | .push (.confirmation (.unsubscribed channel count)) =>
    .direct (.push (.confirmation (.unsubscribed channel (count + patterns))))
  | output => .direct output

def stepDirectSubscriptions (registry : Registry clients) (req : Request clients)
    (command : PubSub.Command) : Observation clients × Registry clients :=
  let (output, direct) := PubSub.stepRegistry registry.direct
    ⟨req.client, command, req.unsubscribeOrder⟩
  (fun client => (output client).map (directWithCount (registry.patterns req.client).val.length),
    { registry with direct })

def updatePatterns {Arg : Type} (directCount : Nat) (update : Names → Arg → Names)
    (ack : Arg → Nat → Event) : Names → List Arg → List Event × Names
  | names, [] => ([], names)
  | names, arg :: rest =>
    let next := update names arg
    let (events, final) := updatePatterns directCount update ack next rest
    (ack arg (directCount + next.val.length) :: events, final)

def punsubscribeAllEvents (directCount : Nat) : List Glob.Name → List Event
  | [] => []
  | name :: rest =>
    .punsubscribed (some name.val) (directCount + rest.length) :: punsubscribeAllEvents directCount rest

def confirm (registry : Registry clients) (actor : Fin clients) (events : List Event)
    (names : Names) : Observation clients × Registry clients :=
  (fun client => if client = actor then events.map (wrap (registry.direct actor).protocol) else [],
    { registry with patterns := fun client => if client = actor then names else registry.patterns client })

def directMessages (registry : Registry clients) (channel payload : Bytes) (client : Fin clients) :
    List Output :=
  if registry.direct.subscribed client channel then
    [.direct ((registry.direct client).protocol.wrap (.message channel payload))]
  else []

def patternMessages (registry : Registry clients) (order : List Glob.Name)
    (channel payload : Bytes) (client : Fin clients) : List Output :=
  (patternsFor registry order client).map fun name =>
    wrap (registry.direct client).protocol (.pmessage name.val channel payload)

end Internal

open _root_.Silmaril.Servers.Redis.PubSub.Pattern.Internal in
/-- A decoded dispatch. Replies and notifications are observed in enqueue
order per connection. A RESP3 self-publisher sees the integer first, followed
by any direct message, followed by its matching pattern notifications. -/
def stepRegistry (registry : Registry clients) (req : Request clients) :
    Observation clients × Registry clients :=
  let names := registry.patterns req.client
  let directCount := (registry.direct req.client).channels.val.length
  match req.command with
  | .direct (.publish channel payload) =>
    if registry.canPublish req.client then
      let count := deliveryCount registry channel
      let order := (req.publishOrder registry channel).val
      (fun client => (if client = req.client then [.direct (.integer count)] else []) ++
        directMessages registry channel payload client ++ patternMessages registry order channel payload client,
       registry)
    else
      (fun client => if client = req.client then [.direct .publishForbidden] else [], registry)
  | .direct (.subscribe first rest) => stepDirectSubscriptions registry req (.subscribe first rest)
  | .direct (.unsubscribe channels) => stepDirectSubscriptions registry req (.unsubscribe channels)
  | .psubscribe first rest =>
    let (events, next) := updatePatterns directCount Names.add
      (fun name => .psubscribed name.val) names (first :: rest)
    confirm registry req.client events next
  | .punsubscribe [] =>
    let order := (req.punsubscribeOrder names).val
    let events := if order.isEmpty then [.punsubscribed none directCount]
      else punsubscribeAllEvents directCount order
    confirm registry req.client events Names.empty
  | .punsubscribe (first :: rest) =>
    let (events, next) := updatePatterns directCount Names.remove
      (fun name => .punsubscribed (some name)) names (first :: rest)
    confirm registry req.client events next

structure Server (Data : Type) (clients : Nat) where
  session : Session.ServerState Data
  registry : Registry clients

def step {Data : Type} (server : Server Data clients) (req : Request clients) :
    Observation clients × Server Data clients :=
  let (output, registry) := stepRegistry server.registry req
  (output, { server with registry })

abbrev runRegistry {clients : Nat} := Redis.runSchedule (@stepRegistry clients)
abbrev run {Data : Type} {clients : Nat} := Redis.runSchedule (step (Data := Data) (clients := clients))

def Observation.ofDirect (output : PubSub.Observation clients) : Observation clients :=
  fun client => (output client).map Output.direct

def liftOccurrence (op : State.Op (PubSub.Request clients) (PubSub.Observation clients)) :
    State.Op (Request clients) (Observation clients) :=
  ⟨op.id, .ofDirect op.req, .ofDirect op.resp⟩

end Silmaril.Servers.Redis.PubSub.Pattern
