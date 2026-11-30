module

public import Silmaril.Servers.Redis.Data.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Data.Arrays

/-- Decoded Redis 8.12.0 forms. Integer arguments denote canonical decimal
arguments before Redis's unsigned index conversion. -/
inductive Command where
  | arset (key : Key) (start : Int) (value : Bytes) (more : List Bytes)
  | armset (key : Key) (index : Int) (value : Bytes) (more : List (Int × Bytes))
  | arget (key : Key) (index : Int)
  | armget (key : Key) (index : Int) (more : List Int)
  | argetrange (key : Key) (start stop : Int)
  | ardel (key : Key) (index : Int) (more : List Int)
  | ardelrange (key : Key) (start stop : Int) (more : List (Int × Int))
  | arlen (key : Key)
  | arcount (key : Key)
  deriving DecidableEq, Repr

inductive Error where
  | wrongType
  | invalidIndex
  | indexOverflow
  | rangeTooLarge
  deriving DecidableEq, Repr

abbrev Response := Except Error Reply

/-- The first index reserved by the server, also the largest logical length. -/
def indexLimit : Nat := 2 ^ 64 - 1

/-- The domain of stored array values for this profile. -/
def Valid (array : SparseArray) : Prop :=
  array.entries ≠ [] ∧ array.entries.Pairwise (fun left right => left.1 < right.1) ∧
    ∀ entry ∈ array.entries, entry.1 < indexLimit

/-- On LP64, `string2ull` rejects signed negatives that fit `long long`. For a
negative decimal below `LLONG_MIN`, its `strtoull` fallback negates an unsigned
magnitude modulo `2 ^ 64` when that magnitude fits. -/
def parseIndex (value : Int) : Except Error Nat :=
  let index := if value < -(2 ^ 63) then value + 2 ^ 64 else value
  if value ≤ -(2 ^ 64) || index < 0 || (indexLimit : Int) ≤ index then .error .invalidIndex
  else .ok index.toNat

/-- ARGETRANGE admits at most one million positions, including both endpoints. -/
def checkRangeLength (start stop : Nat) : Except Error Nat :=
  let length := max start stop - min start stop + 1
  if 1000000 < length then .error .rangeTooLarge else .ok length

/-- Local array handlers over the shared, expiry-free database. Initial array
values satisfy `Valid`. The profile admits dispatch, arity, resources and byte
arguments. Replies observe bytes and logical integers, including unsigned
lengths above `LLONG_MAX`. The handlers observe occupied slots and key presence. -/
def execute (store : Store) : Command → Except Error (Reply × Store)
  | .arset key start value more => do
    let start ← parseIndex start
    if indexLimit ≤ start + more.length then throw .indexOverflow
    let writes := ((value :: more).zipIdx start).map Prod.swap
    putSlots key writes
  | .armset key index value more => do
    let writes ← ((index, value) :: more).mapM fun (i, bytes) => do
      return (← parseIndex i, bytes)
    putSlots key writes
  | .arget key index => do
    let array ← lookup key
    let index ← parseIndex index
    return (readSlot array index, store)
  | .armget key index more => do
    let array ← lookup key
    let indices ← (index :: more).mapM parseIndex
    return (.array (indices.map (readSlot array)), store)
  | .argetrange key start stop => do
    let start ← parseIndex start
    let stop ← parseIndex stop
    let array ← lookup key
    let length ← checkRangeLength start stop
    let indexAt := if start ≤ stop then (start + ·) else (start - ·)
    return (.array ((List.range length).map fun offset => readSlot array (indexAt offset)), store)
  | .ardel key index more => do
    let indices ← (index :: more).mapM parseIndex
    deleteSlots key indices.contains
  | .ardelrange key start stop more => do
    let ranges ← ((start, stop) :: more).mapM fun (first, last) => do
      let first ← parseIndex first
      let last ← parseIndex last
      return (min first last, max first last)
    deleteSlots key fun i => ranges.any fun (lo, hi) => lo ≤ i && i ≤ hi
  | .arlen key => do
    let array ← lookup key
    let length := array.entries.getLast?.elim 0 fun entry => entry.1 + 1
    return (.integer length, store)
  | .arcount key => do
    let array ← lookup key
    return (.integer array.entries.length, store)
where
  lookup (key : Key) : Except Error SparseArray :=
    match store key with
    | none => .ok ⟨[]⟩
    | some (.array array) => .ok array
    | some _ => .error .wrongType

  readSlot (array : SparseArray) (index : Nat) : Reply :=
    (array.entries.lookup index).elim .null .bulk

  setSlot (index : Nat) (value : Bytes) : List (Nat × Bytes) → List (Nat × Bytes)
    | [] => [(index, value)]
    | entry :: rest =>
      if index < entry.1 then (index, value) :: entry :: rest
      else if index = entry.1 then (index, value) :: rest
      else entry :: setSlot index value rest

  putSlots (key : Key) (writes : List (Nat × Bytes)) : Except Error (Reply × Store) := do
    let array ← lookup key
    let entries := writes.foldl (fun slots (index, value) => setSlot index value slots) array.entries
    return (.integer (entries.length - array.entries.length : Nat),
      store.write key (some (.array ⟨entries⟩)))

  deleteSlots (key : Key) (remove : Nat → Bool) : Except Error (Reply × Store) := do
    let array ← lookup key
    let entries := array.entries.filter fun entry => !(remove entry.1)
    let deleted := array.entries.length - entries.length
    let next := if deleted = 0 then store else
      store.write key (if entries.isEmpty then none else some (.array ⟨entries⟩))
    return (.integer deleted, next)

def step (store : Store) (command : Command) : Response × Store :=
  match execute store command with
  | .ok (reply, next) => (.ok reply, next)
  | .error reason => (.error reason, store)

def atomic : State.Atomic Store Command Response := State.Atomic.ofFun step

end Silmaril.Servers.Redis.Data.Arrays

end
