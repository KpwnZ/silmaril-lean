module

public import Silmaril.Servers.Redis.Data.Defs

public section

namespace Silmaril.Servers.Redis.Data.Strings

inductive SetCondition where
  | nx
  | xx
  | ifeq (expected : Bytes)
  | ifne (expected : Bytes)
  deriving DecidableEq, Repr

/-- Expiry-free `SET` with at least one modifier. `Data.Command.set` handles plain `SET`. -/
inductive SetOptions where
  | condition (test : SetCondition)
  | get (test : Option SetCondition)
  deriving DecidableEq, Repr

/-- Admitted command forms with decoded options and byte operands. -/
inductive Command where
  | getdel (key : Key)
  | setnx (key : Key) (value : Bytes)
  | msetnx (key : Key) (value : Bytes) (more : List (Key × Bytes))
  | getset (key : Key) (value : Bytes)
  | getex (key : Key)
  | substr (key : Key) (start stop : Bytes)
  | set (key : Key) (value : Bytes) (options : SetOptions)
  | incr (key : Key)
  | decr (key : Key)
  | incrby (key : Key) (delta : Bytes)
  | decrby (key : Key) (delta : Bytes)
  deriving DecidableEq, Repr

private def decimalMagnitude : Bytes → Option Nat
  | first :: rest => do
    if first < 0x31 || 0x39 < first then none else
      rest.foldlM (fun n byte =>
        if 0x30 ≤ byte && byte ≤ 0x39 then some (10 * n + (byte.toNat - 0x30)) else none)
        (first.toNat - 0x30)
  | [] => none

/-- Redis `string2ll` on LP64. Accepts `0` or an optional minus followed by
ASCII digits starting with a nonzero digit, with the result in signed 64-bit range. -/
def parseInt64 (bytes : Bytes) : Except Error Int := do
  if !(bytes.drop 20).isEmpty then throw .invalidInteger
  let parsed := match bytes with
    | [0x30] => some 0
    | 0x2d :: digits => (decimalMagnitude digits).map fun n => -(Int.ofNat n)
    | digits => (decimalMagnitude digits).map Int.ofNat
  let some value := parsed | throw .invalidInteger
  checkInteger value
  return value

private def oldReply (value : Option Bytes) : Reply := value.elim .null .bulk

private def allowsSet (store : Store) (key : Key) : SetCondition → Except Error Bool
  | .nx => .ok (store key).isNone
  | .xx => .ok (store key).isSome
  | .ifeq expected => (store.getString key).map (· == some expected)
  | .ifne expected => (store.getString key).map (· != some expected)

private def setWithOptions (store : Store) (key : Key) (value : Bytes) :
    SetOptions → Except Error (Reply × Store)
  | .condition test => do
    if ← allowsSet store key test then
      return (.ok, store.setString key value)
    else
      return (.null, store)
  | .get test => do
    -- Redis obtains the old-value reply before testing the write condition.
    let previous ← store.getString key
    let allowed ← test.elim (pure true) (allowsSet store key)
    return (oldReply previous, if allowed then store.setString key value else store)

private def int64Bytes (value : Int) : Bytes :=
  let digits := (Nat.toDigits 10 value.natAbs).map fun digit => UInt8.ofNat digit.toNat
  if value < 0 then 0x2d :: digits else digits

private def addInt64 (store : Store) (key : Key) (delta : Int) : Except Error (Reply × Store) := do
  let old ← store.getString key
  let value ← old.elim (pure 0) parseInt64
  let result := value + delta
  (checkInteger result).mapError (fun _ => .incrementOverflow)
  return (.integer result, store.setString key (int64Bytes result))

/-- Logical handlers in the standalone-primary LP64 profile of `Data.execute`.
The store has strings, nonempty lists and nonempty hashes. The environment admits
the request and its byte arguments. An error carries no replacement store. -/
def execute (store : Store) : Command → Except Error (Reply × Store)
  | .getdel key => do
    let old ← store.getString key
    match old with
    | none => return (.null, store)
    | some bytes => return (.bulk bytes, store.write key none)
  | .setnx key value =>
    if (store key).isSome then .ok (.integer 0, store)
    else .ok (.integer 1, store.setString key value)
  | .msetnx key value more =>
    let pairs := (key, value) :: more
    if pairs.any (fun (k, _) => (store k).isSome) then .ok (.integer 0, store)
    else
      let next := pairs.foldl (fun current (k, v) => current.setString k v) store
      .ok (.integer 1, next)
  | .getset key value => do
    let old ← store.getString key
    return (oldReply old, store.setString key value)
  | .getex key => do
    return (oldReply (← store.getString key), store)
  | .substr key start stop => do
    let first ← parseInt64 start
    let last ← parseInt64 stop
    let old ← store.getString key
    return (.bulk (getRange (old.getD []) first last), store)
  | .set key value options => setWithOptions store key value options
  | .incr key => addInt64 store key 1
  | .decr key => addInt64 store key (-1)
  | .incrby key delta => do
    addInt64 store key (← parseInt64 delta)
  | .decrby key delta => do
    let amount ← parseInt64 delta
    -- Redis rejects this operand before key lookup, even if the sum would fit.
    if amount = -(2 ^ 63) then throw .decrementOverflow
    addInt64 store key (-amount)

@[expose] def step (store : Store) (command : Command) : Response × Store :=
  match execute store command with
  | .ok (reply, next) => (.ok reply, next)
  | .error reason => (.error reason, store)

@[expose] def atomic : State.Atomic Store Command Response := State.Atomic.ofFun step

end Silmaril.Servers.Redis.Data.Strings
