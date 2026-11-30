module

public import Silmaril.Servers.Redis.Data.Hash.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Data.Hash.Deadlines

/-- Redis's user-facing maximum absolute subkey deadline in milliseconds. -/
def maxDeadline : Nat := (2 ^ 48 - 1) / 4

/-- Zero is the listpack sentinel for a persistent field. A successful setter
stores only a positive deadline strictly after its command snapshot. -/
abbrev Deadline := { ms : Nat // 0 < ms ∧ ms ≤ maxDeadline }

structure Binding where
  value : Bytes
  deadline : Option Deadline := none
  deriving DecidableEq, Repr

def Binding.expired (binding : Binding) (now : Nat) : Bool :=
  binding.deadline.any fun deadline => deadline.val < now

structure Fields where
  entries : List (Bytes × Binding)
  distinct : entries.Pairwise (fun a b => a.1 ≠ b.1)
  deriving DecidableEq, Repr

def Fields.get (fields : Fields) (field : Bytes) : Option Binding :=
  (fields.entries.find? fun entry => entry.1 == field).map Prod.snd

def Fields.erase (fields : Fields) (field : Bytes) : Fields :=
  let keep : Bytes × Binding → Bool := fun entry => decide (field ≠ entry.1)
  ⟨fields.entries.filter keep, fields.distinct.filter keep⟩

def Fields.put (fields : Fields) (field : Bytes) (binding : Binding) : Fields :=
  ⟨(field, binding) :: (fields.erase field).entries, List.pairwise_cons.mpr
    ⟨fun _ h => of_decide_eq_true (List.mem_filter.mp h).2, (fields.erase field).distinct⟩⟩

def Fields.plainEntries (fields : Fields) : List Field :=
  fields.entries.map fun (field, binding) => (field, binding.value)

/-- The empty field list represents a missing key. Other data types are
carried through unchanged on WRONGTYPE. -/
inductive Slot where
  | hash (fields : Fields)
  | other (value : Value) (nonHash : ∀ hash : HashValue, value ≠ .hash hash)

def Slot.get (slot : Slot) (field : Bytes) : Option Binding :=
  match slot with
  | .hash fields => fields.get field
  | .other .. => none

/-- Forget deadlines while retaining all physically stored field bindings.
The empty list projects to key absence. -/
def Slot.project : Slot → Option Value
  | .other value _ => some value
  | .hash fields =>
    if empty : fields.plainEntries = [] then none
    else some (.hash ⟨fields.plainEntries, empty, List.pairwise_map.mpr fields.distinct⟩)

def Slot.install (slot : Slot) (store : Store) (key : Key) : Store :=
  store.write key slot.project

inductive TimeBase where
  | relative
  | absolute
  deriving DecidableEq, Repr

def TimeBase.millis (base : TimeBase) (now : Nat) : Nat :=
  match base with
  | .relative => now
  | .absolute => 0

inductive TimeUnit where
  | seconds
  | milliseconds
  deriving DecidableEq, Repr

def TimeUnit.toMillis (unit : TimeUnit) (amount : Nat) : Nat :=
  match unit with
  | .seconds => 1000 * amount
  | .milliseconds => amount

def TimeUnit.report (unit : TimeUnit) (millis : Nat) : Int :=
  match unit with
  | .seconds => (millis + 999) / 1000
  | .milliseconds => millis

inductive Condition where
  | always
  | nx
  | xx
  | gt
  | lt
  deriving DecidableEq, Repr

/-- Conditions inspect the stored deadline. A persistent field compares as
infinite for GT and LT. -/
def Condition.allows (condition : Condition) (previous : Option Deadline) (deadline : Nat) : Bool :=
  match condition, previous with
  | .always, _ | .nx, none | .xx, some _ | .lt, none => true
  | .gt, some prev => prev.val < deadline
  | .lt, some prev => deadline < prev.val
  | _, _ => false

/-- The command addresses one fixed key. Each FIELDS block has a positive
decoded count matching its list. Nonnegative integer arguments are decoded
before this interface. -/
inductive Command where
  | expire (base : TimeBase) (unit : TimeUnit) (amount : Nat) (condition : Condition)
      (first : Bytes) (more : List Bytes)
  | ttl (base : TimeBase) (unit : TimeUnit) (first : Bytes) (more : List Bytes)
  | persist (first : Bytes) (more : List Bytes)
  | hget (field : Bytes)
  deriving DecidableEq, Repr

/-- A setter accesses the stored listpack entry, including an already expired
entry that has survived collection. It checks the condition before testing the
new deadline. -/
def expireField (now deadline : Nat) (bound : deadline ≤ maxDeadline) (condition : Condition)
    (fields : Fields) (field : Bytes) : Reply × Fields :=
  match fields.get field with
  | none => (.integer (-2), fields)
  | some binding =>
    if !condition.allows binding.deadline deadline then (.integer 0, fields)
    else if past : deadline ≤ now then (.integer 2, fields.erase field)
    else (.integer 1, fields.put field
      { binding with deadline := some ⟨deadline, by omega, bound⟩ })

def ttlField (now : Nat) (base : TimeBase) (unit : TimeUnit) (fields : Fields) (field : Bytes) :
    Reply :=
  match fields.get field with
  | none => .integer (-2)
  | some binding =>
    match binding.deadline with
    | none => .integer (-1)
    | some deadline =>
      if deadline.val < now then .integer (-2)
      else .integer (unit.report (deadline.val - base.millis now))

def persistField (now : Nat) (fields : Fields) (field : Bytes) : Reply × Fields :=
  match fields.get field with
  | none => (.integer (-2), fields)
  | some binding =>
    if binding.expired now then (.integer (-2), fields)
    else if binding.deadline.isNone then (.integer (-1), fields)
    else (.integer 1, fields.put field { binding with deadline := none })

/-- HGET hides stale values and passively removes the accessed stale field. -/
def readField (now : Nat) (fields : Fields) (field : Bytes) : Reply × Fields :=
  match fields.get field with
  | none => (.null, fields)
  | some binding =>
    if binding.expired now then (.null, fields.erase field)
    else (.bulk binding.value, fields)

/-- Process a counted block in order, threading the field state between slots. -/
def runFields (visit : Fields → Bytes → Reply × Fields)
    (fields : Fields) : List Bytes → List Reply × Fields
  | [] => ([], fields)
  | field :: more =>
    let (reply, next) := visit fields field
    let (replies, final) := runFields visit next more
    (reply :: replies, final)

/-- Command steps for an ordinary listpack-backed hash on a standalone
primary. The entire command shares the supplied millisecond snapshot. The
caller supplies snapshots across commands and controls which initial fields
remain physically stored. Key TTL, active sweeps and encoding transitions
out of the listpack family are outside this transition system. -/
def step (now : Nat) (slot : Slot) (command : Command) : Response × Slot :=
  match slot with
  | .other .. => (.error .wrongType, slot)
  | .hash fields =>
    match command with
    | .expire base unit amount condition first more =>
      let deadline := base.millis now + unit.toMillis amount
      if bound : deadline ≤ maxDeadline then
        let (replies, next) := runFields (expireField now deadline bound condition) fields (first :: more)
        (.ok (.array replies), .hash next)
      else (.error .integerOutOfRange, slot)
    | .ttl base unit first more =>
      (.ok (.array ((first :: more).map (ttlField now base unit fields))), slot)
    | .persist first more =>
      let (replies, next) := runFields (persistField now) fields (first :: more)
      (.ok (.array replies), .hash next)
    | .hget field =>
      let (reply, next) := readField now fields field
      (.ok reply, .hash next)

def atomic (now : Nat) : State.Atomic Slot Command Response := State.Atomic.ofFun (step now)

end Silmaril.Servers.Redis.Data.Hash.Deadlines
