module

public import Silmaril.Servers.Redis.Data.Hash.Counted.Defs
public import Silmaril.Servers.Redis.Data.Hash.Deadlines.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Data.Hash.CountedDeadlines

open Deadlines (Binding Fields Slot expireField maxDeadline persistField readField runFields)

/-- A decoded PXAT argument in Unix milliseconds. Zero is an immediate
expiry argument, while stored deadlines use the positive Deadlines.Deadline. -/
abbrev Timestamp := { ms : Nat // ms ≤ maxDeadline }

inductive GetOption where
  | persist
  | pxat (time : Timestamp)
  deriving DecidableEq, Repr

inductive SetOption where
  | keepTTL
  | pxat (time : Timestamp)
  deriving DecidableEq, Repr

/-- Decoded nonempty FIELDS blocks at one fixed key. The caller supplies the
matching argv count in 1..512 and ensures field and value lengths of at most
64 bytes and at most 512 stored fields at every intermediate stage. -/
inductive Command where
  | hgetex (option : GetOption) (first : Bytes) (more : List Bytes)
  | hsetex (condition : Counted.Condition) (option : SetOption) (first : Field) (more : List Field)
  deriving DecidableEq, Repr

def Command.selects : Command → List Bytes
  | .hgetex _ first more => first :: more
  | .hsetex _ _ first more => (first :: more).map Prod.fst

/-- The reply is taken before the option is applied to the same live field.
A later occurrence sees both passive cleanup and option effects. -/
def getField (now : Nat) (option : GetOption) (fields : Fields) (field : Bytes) :
    Reply × Fields :=
  let (reply, next) := readField now fields field
  match reply with
  | .bulk _ =>
    let updated := match option with
      | .persist => (persistField now next field).2
      | .pxat time => (expireField now time.val time.property .always next field).2
    (reply, updated)
  | _ => (reply, next)

/-- Logical value at this snapshot. Stored stale fields are absent from this view. -/
def liveValue (now : Nat) (fields : Fields) (field : Bytes) : Option Bytes :=
  (fields.get field).bind fun binding =>
    if binding.expired now then none else some binding.value

def isBulk : Reply → Bool
  | .bulk _ => true
  | _ => false

/-- Preflight writes in request order. Before the first mismatch no command
value has been written. Passive deletion can clean up a stale field even when
the check fails. Entries after the mismatch are untouched by the check. -/
def precheck (now : Nat) (expectPresent : Bool) (fields : Fields) : List Field → Bool × Fields
  | [] => (true, fields)
  | (field, _) :: more =>
    let (reply, next) := readField now fields field
    if isBulk reply == expectPresent then precheck now expectPresent next more else (false, next)

def checkCondition (now : Nat) (condition : Counted.Condition) (fields : Fields)
    (requested : List Field) : Bool × Fields :=
  match condition with
  | .unconditional => (true, fields)
  | .fnx => precheck now false fields requested
  | .fxx => precheck now true fields requested

/-- A value write can retain a physically stored stale deadline with KEEPTTL.
PXAT applies the existing unconditional deadline setter after the value write. -/
def setField (now : Nat) (option : SetOption) (fields : Fields) (entry : Field) : Fields :=
  let (field, value) := entry
  let next := fields.put field ⟨value, (fields.get field).bind Binding.deadline⟩
  match option with
  | .keepTTL => next
  | .pxat time => (expireField now time.val time.property .always next field).2

/-- One standalone primary command at a shared, nonnegative millisecond
snapshot. The result observes field bindings and deadlines. The empty slot
projects to key absence. -/
def step (now : Nat) (slot : Slot) (command : Command) : Response × Slot :=
  match slot, command with
  | .other .., _ => (.error .wrongType, slot)
  | .hash fields, .hgetex option first more =>
    let (replies, next) := runFields (getField now option) fields (first :: more)
    (.ok (.array replies), .hash next)
  | .hash fields, .hsetex condition option first more =>
    let requested := first :: more
    let (allowed, checked) := checkCondition now condition fields requested
    if allowed then (.ok (.integer 1), .hash (requested.foldl (setField now option) checked))
    else (.ok (.integer 0), .hash checked)

def atomic (now : Nat) : State.Atomic Slot Command Response := State.Atomic.ofFun (step now)

/-- Project the final slot into the shared store, including key removal. -/
def stepAt (now : Nat) (slot : Slot) (command : Command) (store : Store) (key : Key) :
    Response × Store :=
  let (response, next) := step now slot command
  (response, next.install store key)

/-- All physically stored fields at the addressed key are persistent. -/
def NoDeadlines : Slot → Prop
  | .hash fields => ∀ entry ∈ fields.entries, entry.2.deadline = none
  | .other .. => True

end Silmaril.Servers.Redis.Data.Hash.CountedDeadlines
