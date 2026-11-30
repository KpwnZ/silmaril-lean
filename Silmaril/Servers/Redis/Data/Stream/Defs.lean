module

public import Silmaril.Servers.Redis.Data.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Data.Stream

/-- Range endpoints. A milliseconds-only bound defaults to sequence zero on the low
side and the maximum sequence on the high side, in either command direction. -/
inductive Bound where
  | minimum
  | maximum
  | id (value : ID) (exclusive : Bool := false)
  | milliseconds (ms : UInt64) (exclusive : Bool := false)
  deriving DecidableEq, Repr

def Bound.resolve (bound : Bound) (upper : Bool) : ID × Bool :=
  match bound with
  | .minimum => (.min, false)
  | .maximum => (.max, false)
  | .id value exclusive => (value, exclusive)
  | .milliseconds ms exclusive => (⟨ms, if upper then ID.maxComponent else 0⟩, exclusive)

/-- Decoded command forms. A milliseconds-only XADD or XDEL ID decodes with sequence
zero. COUNT is checked as a signed 64-bit operand in the handler. -/
inductive Command where
  | xadd (key : Key) (entry : Entry) (noMkstream : Bool := false)
  | xlen (key : Key)
  | xrange (key : Key) (start stop : Bound) (count : Option Int := none)
  | xrevrange (key : Key) (stop start : Bound) (count : Option Int := none)
  | xdel (key : Key) (id : ID) (more : List ID)
  deriving DecidableEq, Repr

def getStream (store : Store) (key : Key) : Except Error (Option Value) :=
  match store key with
  | none => .ok none
  | some (.stream value) => .ok (some value)
  | some _ => .error .wrongType

def ID.reply (id : ID) : Reply := .bulk id.token.toUTF8.data.toList

def Entry.reply (entry : Entry) : Reply :=
  .array [entry.id.reply, .array (entry.fields.flatMap fun (field, value) =>
    [.bulk field, .bulk value])]

def range (store : Store) (key : Key) (start stop : Bound) (count : Option Int)
    (reverse : Bool) : Except Error (Reply × Store) := do
  let (lo, loExclusive) := start.resolve false
  if loExclusive && lo = ID.max then throw .streamInvalidStart
  let (hi, hiExclusive) := stop.resolve true
  if hiExclusive && hi = ID.min then throw .streamInvalidEnd
  if let some n := count then checkInteger n
  let some stream ← getStream store key | return (.array [], store)
  if let some n := count then
    if n ≤ 0 then return (.nullArray, store)
  let entries := stream.entries.filter fun entry =>
    let low := compare lo entry.id
    let high := compare entry.id hi
    (if loExclusive then low.isLT else low.isLE) &&
      (if hiExclusive then high.isLT else high.isLE)
  let ordered := if reverse then entries.reverse else entries
  let selected := count.elim ordered fun n => ordered.take n.toNat
  return (.array (selected.map Entry.reply), store)

/-- Standalone primary handlers on a finite database with valid streams and no expiry,
evictions or resource failures. Requests have passed dispatch, arity and byte-argument
admission. XADD field and value bytes total at most 1 GiB per entry. -/
def execute (store : Store) : Command → Except Error (Reply × Store)
  | .xadd key entry noMkstream => do
    if entry.id = ID.min then throw .streamZeroID
    let old ← getStream store key
    if noMkstream && old.isNone then return (.null, store)
    let stream := old.getD .empty
    if stream.lastGenerated = ID.max then throw .streamIDExhausted
    if !(compare stream.lastGenerated entry.id).isLT then throw .streamIDNotIncreasing
    return (entry.id.reply, store.write key (some (.stream (stream.append entry))))
  | .xlen key => do
    let stream ← getStream store key
    return (.integer (stream.elim 0 fun value => value.entries.length), store)
  | .xrange key start stop count => range store key start stop count false
  | .xrevrange key stop start count => range store key start stop count true
  | .xdel key id more => do
    let some stream ← getStream store key | return (.integer 0, store)
    let next := stream.erase (id :: more)
    let removed := stream.entries.length - next.entries.length
    if removed = 0 then return (.integer 0, store)
    return (.integer (Int.ofNat removed), store.write key (some (.stream next)))

def step (store : Store) (command : Command) : Response × Store :=
  match execute store command with
  | .ok (reply, next) => (.ok reply, next)
  | .error reason => (.error reason, store)

def atomic : State.Atomic Store Command Response := State.Atomic.ofFun step

abbrev run := Redis.runSchedule step

end Silmaril.Servers.Redis.Data.Stream
