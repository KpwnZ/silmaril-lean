module

public import Silmaril.Servers.Redis.Data.Stream.Defs
public import Silmaril.Servers.Redis.ListArgv.Defs
public import Silmaril.Servers.Redis.StringArgv.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.StreamArgv

open Data.Stream (ID Bound)
open ListArgv (Keyword ascii signed?)

inductive Name where
  | xadd | xlen | xdel | xrange | xrevrange
  deriving DecidableEq, Repr

def Name.token : Name → Bytes
  | .xadd => ascii "XADD"
  | .xlen => ascii "XLEN"
  | .xdel => ascii "XDEL"
  | .xrange => ascii "XRANGE"
  | .xrevrange => ascii "XREVRANGE"

def name? (word : Bytes) : Option Name :=
  ([.xadd, .xlen, .xdel, .xrange, .xrevrange] : List Name).find? (fun name => word == name.token)

inductive Error where
  | wrongArity (name : Name)
  | invalidID
  | entryTooLarge
  | rangeOptions
  | rangeInteger
  deriving DecidableEq, Repr

/-- Read one canonical unsigned 64-bit decimal component before converting to UInt64. -/
def component? (word : Bytes) : Option UInt64 :=
  if word.length ≤ 20 ∧ word ≠ [] ∧
      (word.head? = some 0x30 → word.length = 1) ∧ word.all Resp.Grammar.isDigit then
    let value := Resp.Grammar.decimalValue word
    if value < UInt64.size then some (UInt64.ofNat value) else none
  else none

/-- The longest full spelling uses two 20-digit components and one separator. -/
def id? (word : Bytes) : Option ID :=
  if (word.drop 41).isEmpty then do
    let [ms, seq] := word.splitOn 0x2d | none
    return ⟨← component? ms, ← component? seq⟩
  else none

/-- The sentinels only occur in ranges. A numeric endpoint is inclusive and complete. -/
def bound? (word : Bytes) : Option Bound :=
  if word = ascii "-" then some .minimum
  else if word = ascii "+" then some .maximum
  else (id? word).map fun id => .id id false

def payloadSize (args : List Bytes) : Nat :=
  args.foldl (fun size arg => size + arg.length) 0

def maxEntryBytes : Nat := 1024 * 1024 * 1024

def require {α : Type} (reason : Error) (result : Option α) : Except Error α :=
  result.elim (.error reason) .ok

def readCount : List Bytes → Except Error (Option Int)
  | [] => .ok none
  | [tag, count] =>
    if Keyword tag "COUNT" then require .rangeInteger ((signed? count).map some)
    else .error .rangeOptions
  | _ => .error .rangeOptions

def readRange (key lo hi : Bytes) (options : List Bytes) (reverse : Bool) : Except Error Data.Stream.Command := do
  let start ← require .invalidID (bound? lo)
  let stop ← require .invalidID (bound? hi)
  let count ← readCount options
  return if reverse then .xrevrange key stop start count else .xrange key start stop count

def decodeArgs : Name → List Bytes → Except Error Data.Stream.Command
  | .xadd, key :: word :: field :: value :: rest => do
    let id ← require .invalidID (id? word)
    let fields ← require (.wrongArity .xadd) (StringArgv.Internal.readPairs rest [])
    if payloadSize (field :: value :: rest) > maxEntryBytes then .error .entryTooLarge
    else .ok (.xadd key ⟨id, (field, value), fields⟩ false)
  | .xlen, [key] => .ok (.xlen key)
  | .xdel, key :: word :: rest => do
    let id ← require .invalidID (id? word)
    let ids ← require .invalidID (rest.mapM id?)
    return .xdel key id ids
  | .xrange, key :: lo :: hi :: opts => readRange key lo hi opts false
  | .xrevrange, key :: hi :: lo :: opts => readRange key lo hi opts true
  | name, _ => .error (.wrongArity name)

/-- A selected name owns even its rejected arguments. None means an absent route. -/
def decode : List Bytes → Option (Except Error Data.Stream.Command)
  | [] => none
  | word :: args => (name? (foldName word)).map fun name => decodeArgs name args

namespace Grammar

/-- Canonical unsigned components use the same digit grammar as RESP lengths. -/
def Component (word : Bytes) (component : UInt64) : Prop :=
  ∃ n, Resp.Grammar.Decimal word n ∧ word.length ≤ 20 ∧ n < UInt64.size ∧
    component = UInt64.ofNat n

inductive Arguments : Name → List Bytes → Data.Stream.Command → Prop where
  | xadd {key word field value rest id fields} :
      id? word = some id → StringArgv.Grammar.Pairs rest fields →
      payloadSize (field :: value :: rest) ≤ maxEntryBytes →
      Arguments .xadd (key :: word :: field :: value :: rest)
        (.xadd key ⟨id, (field, value), fields⟩ false)
  | xlen {key} : Arguments .xlen [key] (.xlen key)
  | xdel {key word rest id ids} : id? word = some id → rest.mapM id? = some ids →
      Arguments .xdel (key :: word :: rest) (.xdel key id ids)
  | xrange {key lo hi opts start stop count} :
      bound? lo = some start → bound? hi = some stop → readCount opts = .ok count →
      Arguments .xrange (key :: lo :: hi :: opts) (.xrange key start stop count)
  | xrevrange {key hi lo opts start stop count} :
      bound? lo = some start → bound? hi = some stop → readCount opts = .ok count →
      Arguments .xrevrange (key :: hi :: lo :: opts) (.xrevrange key stop start count)

end Grammar

inductive Parses : List Bytes → Data.Stream.Command → Prop where
  | command {word args name request} : foldName word = name.token →
      Grammar.Arguments name args request → Parses (word :: args) request

end Silmaril.Servers.Redis.StreamArgv
