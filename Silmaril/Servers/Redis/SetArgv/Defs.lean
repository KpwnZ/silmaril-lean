module

public import Silmaril.Servers.Redis.Data.Sets.Defs
public import Silmaril.Servers.Redis.ListArgv.Defs
public import Silmaril.Servers.Redis.Wire.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.SetArgv

open ListArgv (ascii Keyword)

inductive Name where
  | sadd | srem | scard | sismember | smismember | smove | smembers
  | sdiff | sinter | sunion | sdiffstore | sinterstore | sunionstore
  | sdiffcard | sintercard | sunioncard | srandmember | spop
  deriving DecidableEq, Repr

def Name.token : Name → Bytes
  | .sadd => ascii "SADD"
  | .srem => ascii "SREM"
  | .scard => ascii "SCARD"
  | .sismember => ascii "SISMEMBER"
  | .smismember => ascii "SMISMEMBER"
  | .smove => ascii "SMOVE"
  | .smembers => ascii "SMEMBERS"
  | .sdiff => ascii "SDIFF"
  | .sinter => ascii "SINTER"
  | .sunion => ascii "SUNION"
  | .sdiffstore => ascii "SDIFFSTORE"
  | .sinterstore => ascii "SINTERSTORE"
  | .sunionstore => ascii "SUNIONSTORE"
  | .sdiffcard => ascii "SDIFFCARD"
  | .sintercard => ascii "SINTERCARD"
  | .sunioncard => ascii "SUNIONCARD"
  | .srandmember => ascii "SRANDMEMBER"
  | .spop => ascii "SPOP"

inductive IntegerField where
  | numKeys | limit | randomCount | popCount
  deriving DecidableEq, Repr

def IntegerField.InRange (field : IntegerField) (value : Int) : Prop :=
  match field with
  | .numKeys => 1 ≤ value
  | .limit | .popCount => 0 ≤ value
  | .randomCount => -ListArgv.longMax ≤ value

instance (field : IntegerField) (value : Int) : Decidable (field.InRange value) := by
  cases field <;> unfold IntegerField.InRange <;> infer_instance

inductive Error where
  | missingCommand
  | unsupportedCommand
  | wrongArity (name : Name)
  | syntax
  | invalidInteger (field : IntegerField)
  | outOfRange (field : IntegerField)
  | tooFewKeys
  deriving DecidableEq, Repr

namespace Grammar

def Integer (field : IntegerField) (word : Bytes) (value : Int) : Prop :=
  ListArgv.Grammar.Signed word value ∧ field.InRange value

/-- Validate every LIMIT pair in order. The typed handler uses the last value. -/
inductive Limits : List Bytes → List Int → Prop where
  | nil : Limits [] []
  | limit {tag word args value values} : Keyword tag "LIMIT" → Integer .limit word value →
      Limits args values → Limits (tag :: word :: args) (value :: values)

/-- The declared key count fixes the option boundary, even when a key spells LIMIT. -/
inductive CountedKeys : List Bytes → Key → List Key → List Int → Prop where
  | keys {number key keys tail limits} :
      Integer .numKeys number (Int.ofNat (key :: keys).length) → Limits tail limits →
      CountedKeys (number :: ((key :: keys) ++ tail)) key keys limits

inductive Arguments : Name → List Bytes → Data.Sets.Command → Prop where
  | sadd {key member more} : Arguments .sadd (key :: member :: more) (.sadd key member more)
  | srem {key member more} : Arguments .srem (key :: member :: more) (.srem key member more)
  | scard {key} : Arguments .scard [key] (.scard key)
  | sismember {key member} : Arguments .sismember [key, member] (.sismember key member)
  | smismember {key member more} :
      Arguments .smismember (key :: member :: more) (.smismember key member more)
  | smove {src dst member} : Arguments .smove [src, dst, member] (.smove src dst member)
  | smembers {key} : Arguments .smembers [key] (.smembers key)
  | sdiff {key keys} : Arguments .sdiff (key :: keys) (.sdiff key keys)
  | sinter {key keys} : Arguments .sinter (key :: keys) (.sinter key keys)
  | sunion {key keys} : Arguments .sunion (key :: keys) (.sunion key keys)
  | sdiffstore {dst key keys} : Arguments .sdiffstore (dst :: key :: keys) (.sdiffstore dst key keys)
  | sinterstore {dst key keys} : Arguments .sinterstore (dst :: key :: keys) (.sinterstore dst key keys)
  | sunionstore {dst key keys} : Arguments .sunionstore (dst :: key :: keys) (.sunionstore dst key keys)
  | sdiffcard {args key keys limits} : CountedKeys args key keys limits →
      Arguments .sdiffcard args (.sdiffcard key keys limits)
  | sintercard {args key keys limits} : CountedKeys args key keys limits →
      Arguments .sintercard args (.sintercard key keys limits)
  | sunioncard {args key keys limits} : CountedKeys args key keys limits →
      Arguments .sunioncard args (.sunioncard key keys limits)
  | srandmember {key} : Arguments .srandmember [key] (.srandmember key none)
  | srandmemberCount {key word count} : Integer .randomCount word count →
      Arguments .srandmember [key, word] (.srandmember key (some count))
  | spop {key} : Arguments .spop [key] (.spop key none)
  | spopCount {key word count} : Integer .popCount word count →
      Arguments .spop [key, word] (.spop key (some count))

end Grammar

/-- Byte argv at the standalone expiry-free Set handler boundary. -/
inductive Parses : List Bytes → Data.Sets.Command → Prop where
  | command {word name args request} : foldName word = name.token →
      Grammar.Arguments name args request → Parses (word :: args) request

namespace Internal

def name? (word : Bytes) : Option Name :=
  ([.sadd, .srem, .scard, .sismember, .smismember, .smove, .smembers,
    .sdiff, .sinter, .sunion, .sdiffstore, .sinterstore, .sunionstore,
    .sdiffcard, .sintercard, .sunioncard, .srandmember, .spop] : List Name).find?
    (fun name => decide (word = name.token))

def readInteger (field : IntegerField) (word : Bytes) : Except Error Int :=
  match ListArgv.signed? word with
  | none => .error (.invalidInteger field)
  | some value =>
    if field.InRange value then .ok value else .error (.outOfRange field)

def readLimits : List Bytes → Except Error (List Int)
  | [] => .ok []
  | tag :: word :: tail => do
    unless Keyword tag "LIMIT" do throw .syntax
    let value ← readInteger .limit word
    return value :: (← readLimits tail)
  | [_] => .error .syntax

def readCountedKeys (number : Bytes) (args : List Bytes) :
    Except Error (Key × List Key × List Int) := do
  let count ← readInteger .numKeys number
  let n := count.toNat
  if n > args.length then throw .tooFewKeys
  else
    match args.take n with
    | [] => throw .tooFewKeys
    | key :: keys => return (key, keys, ← readLimits (args.drop n))

def decodeArgs : Name → List Bytes → Except Error Data.Sets.Command
  | .sadd, key :: member :: more => .ok (.sadd key member more)
  | .srem, key :: member :: more => .ok (.srem key member more)
  | .scard, [key] => .ok (.scard key)
  | .sismember, [key, member] => .ok (.sismember key member)
  | .smismember, key :: member :: more => .ok (.smismember key member more)
  | .smove, [src, dst, member] => .ok (.smove src dst member)
  | .smembers, [key] => .ok (.smembers key)
  | .sdiff, key :: keys => .ok (.sdiff key keys)
  | .sinter, key :: keys => .ok (.sinter key keys)
  | .sunion, key :: keys => .ok (.sunion key keys)
  | .sdiffstore, dst :: key :: keys => .ok (.sdiffstore dst key keys)
  | .sinterstore, dst :: key :: keys => .ok (.sinterstore dst key keys)
  | .sunionstore, dst :: key :: keys => .ok (.sunionstore dst key keys)
  | .sdiffcard, number :: key :: tail => do
    let (first, keys, limits) ← readCountedKeys number (key :: tail)
    return .sdiffcard first keys limits
  | .sintercard, number :: key :: tail => do
    let (first, keys, limits) ← readCountedKeys number (key :: tail)
    return .sintercard first keys limits
  | .sunioncard, number :: key :: tail => do
    let (first, keys, limits) ← readCountedKeys number (key :: tail)
    return .sunioncard first keys limits
  | .srandmember, [key] => .ok (.srandmember key none)
  | .srandmember, [key, word] => do return .srandmember key (some (← readInteger .randomCount word))
  | .srandmember, _ :: _ :: _ :: _ => .error .syntax
  | .spop, [key] => .ok (.spop key none)
  | .spop, [key, word] => do return .spop key (some (← readInteger .popCount word))
  | .spop, _ :: _ :: _ :: _ => .error .syntax
  | name, _ => .error (.wrongArity name)

end Internal

/-- Look up an already ASCII-folded command name. -/
abbrev name? := Internal.name?

/-- Decode the argument tail for a previously recognized name. -/
abbrev decodeArgs := Internal.decodeArgs

/-- Decode framed argv without consulting the store. -/
def decode : List Bytes → Except Error Data.Sets.Command
  | [] => .error .missingCommand
  | word :: args =>
    match name? (foldName word) with
    | none => .error .unsupportedCommand
    | some name => decodeArgs name args

inductive Event where
  | executed (request : Data.Sets.Command) (response : Data.Response)
  | rejected (reason : Error)
  deriving Repr

abbrev FrameResult := Except (Resp.FramingError × Bytes) (Event × Bytes)

/-- Read one frame. A framing failure retains the input, and an argv rejection consumes
its frame. An accepted request uses the handler's choice checker, which returns none for
an inadmissible enumeration or sample. A handler error is an executed response. -/
def driveFrameWith (store : Data.Store) (bytes : Bytes) (choice : List Bytes) :
    Option (FrameResult × Data.Store) :=
  match Wire.readFrame bytes with
  | .error reason => some (.error (reason, bytes), store)
  | .ok (argv, rest) =>
    match decode argv with
    | .error reason => some (.ok (.rejected reason, rest), store)
    | .ok request =>
      (Data.Sets.stepWith store request choice).map fun (response, next) =>
        (.ok (.executed request response, rest), next)

/-- One frame observed over all admissible handler choices. -/
def driveFrame (store : Data.Store) (bytes : Bytes) (result : FrameResult) (next : Data.Store) : Prop :=
  ∃ choice, driveFrameWith store bytes choice = some (result, next)

end Silmaril.Servers.Redis.SetArgv

end
