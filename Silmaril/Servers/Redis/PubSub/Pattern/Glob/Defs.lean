module

public import Silmaril.Servers.Redis.Syntax.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.PubSub.Pattern.Glob

inductive ClassItem where
  | byte (value : UInt8)
  | range (first last : UInt8)
  deriving Repr

inductive Token where
  | byte (value : UInt8)
  | any
  | star
  | bracket (negated : Bool) (items : List ClassItem)
  deriving Repr

namespace Internal

def ordinaryClassByte (byte : UInt8) : Bool :=
  !([0x5b, 0x5d, 0x5c, 0x2d, 0x5e] : Bytes).contains byte

/-- A conservative class grammar. Ranges have ordinary ASCII endpoints, so
their comparisons agree with Redis for either C `char` signedness. -/
def readClass : Bytes → Option (List ClassItem × Bytes)
  | 0x5d :: rest => some ([], rest)
  | 0x5c :: byte :: rest => do
    let (items, tail) ← readClass rest
    return (.byte byte :: items, tail)
  | first :: 0x2d :: last :: rest => do
    if !(ordinaryClassByte first && ordinaryClassByte last && first < 128 && last < 128) then
      none
    else
      let (items, tail) ← readClass rest
      return (.range first last :: items, tail)
  | byte :: rest => do
    if !ordinaryClassByte byte then none else
      let (items, tail) ← readClass rest
      return (.byte byte :: items, tail)
  | [] => none

def parseTokens : Nat → Bytes → Option (List Token)
  | _, [] => some []
  | 0, _ => none
  | fuel + 1, 0x5c :: byte :: rest => (.byte byte :: ·) <$> parseTokens fuel rest
  | _ + 1, [0x5c] => none
  | fuel + 1, 0x3f :: rest => (.any :: ·) <$> parseTokens fuel rest
  | fuel + 1, 0x2a :: rest => do
    let tokens ← parseTokens fuel rest
    return match tokens with
    | .star :: _ => tokens
    | _ => .star :: tokens
  | fuel + 1, 0x5b :: rest => do
    let (negated, content) := match rest with
      | 0x5e :: tail => (true, tail)
      | _ => (false, rest)
    let (items, tail) ← readClass content
    if items.isEmpty then none else
      let tokens ← parseTokens fuel tail
      return .bracket negated items :: tokens
  | fuel + 1, byte :: rest => (.byte byte :: ·) <$> parseTokens fuel rest

def ClassItem.accepts (byte : UInt8) : ClassItem → Bool
  | .byte value => byte == value
  | .range first last => min first last ≤ byte && byte ≤ max first last

def Token.accepts (byte : UInt8) : Token → Bool
  | .byte value => byte == value
  | .any => true
  | .bracket negated items => items.any (ClassItem.accepts byte) != negated
  | .star => false

/-- Search nonempty suffixes. The second Boolean is Redis's shared
`skipLongerMatches` flag, propagated immediately through enclosing searches. -/
def scanStar (trySuffix : Bytes → Bool × Bool) : Bytes → Bool × Bool
  | [] => (false, true)
  | byte :: rest =>
    let result := trySuffix (byte :: rest)
    if result.1 || result.2 then result else scanStar trySuffix rest

def matchTokens (depth : Nat) (tokens : List Token) (channel : Bytes) : Bool × Bool :=
  if depth > 1000 then (false, false) else
    match tokens, channel with
    | [], _ => (channel.isEmpty, false)
    | _ :: _, [] => (false, false)
    | .star :: rest, _ :: _ =>
      if rest.isEmpty then (true, false) else scanStar (matchTokens (depth + 1) rest) channel
    | token :: rest, byte :: tail =>
      if Token.accepts byte token then
        if tail.isEmpty then
          (rest.all (fun | .star => true | _ => false), false)
        else matchTokens depth rest tail
      else (false, false)
termination_by structural tokens

end Internal

open Internal

/-- Parse the admitted subset of the Redis OSS 8.12.0 case-sensitive byte glob.
Adjacent unescaped stars collapse to one token. Each call consumes at least
one byte, including the calls that parse an entire bracket class. -/
def compile (raw : Bytes) : Option (List Token) :=
  parseTokens raw.length raw

/-- Case-sensitive `stringmatchlen` on the admitted syntax. `none` denotes
syntax outside the profile. Redis itself accepts such subscription arguments. -/
def matchBytes (raw channel : Bytes) : Option Bool :=
  (fun tokens => (matchTokens 0 tokens channel).1) <$> compile raw

/-- A subscription is identified by its original bytes, even when a different
pattern compiles to the same tokens. -/
abbrev Name := { raw : Bytes // (compile raw).isSome = true }

def Name.parse (raw : Bytes) : Option Name :=
  if h : (compile raw).isSome = true then some ⟨raw, h⟩ else none

def Name.matches (name : Name) (channel : Bytes) : Bool :=
  (matchTokens 0 ((compile name.val).get name.property) channel).1

end Silmaril.Servers.Redis.PubSub.Pattern.Glob
