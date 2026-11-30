module

public import Silmaril.Servers.Redis.Data.Bitmaps.Defs
public import Silmaril.Servers.Redis.ListArgv.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.BitmapArgv

open Data.Bitmaps (Range RangeUnit)
open ListArgv (Keyword ascii)

inductive Name where
  | getbit | setbit | bitcount
  deriving DecidableEq, Repr

def Name.token : Name → Bytes
  | .getbit => ascii "GETBIT"
  | .setbit => ascii "SETBIT"
  | .bitcount => ascii "BITCOUNT"

def name? (word : Bytes) : Option Name :=
  ([.getbit, .setbit, .bitcount] : List Name).find? (fun name => decide (word = name.token))

inductive Error where
  | wrongArity (name : Name)
  | offsetInteger
  | bitInteger
  | rangeInteger
  | countSyntax
  deriving DecidableEq, Repr

def readInteger (reason : Error) (word : Bytes) : Except Error Int :=
  match ListArgv.signed? word with
  | some value => .ok value
  | none => .error reason

def readUnit (word : Bytes) : Except Error RangeUnit :=
  if Keyword word "BYTE" then .ok .byte
  else if Keyword word "BIT" then .ok .bit
  else .error .countSyntax

def readRange (first last : Bytes) (unit : Except Error RangeUnit) :
    Except Error (Option Range) := do
  let start ← readInteger .rangeInteger first
  let stop ← readInteger .rangeInteger last
  return some ⟨start, stop, ← unit⟩

def decodeArgs : Name → List Bytes → Except Error Data.Bitmaps.Command
  | .getbit, [key, offset] => do
    return .getbit key (← readInteger .offsetInteger offset)
  | .setbit, [key, offset, value] => do
    return .setbit key (← readInteger .offsetInteger offset) (← readInteger .bitInteger value)
  | .bitcount, [key] => .ok (.bitcount key none)
  | .bitcount, [key, first, last] => (.bitcount key) <$> readRange first last (.ok .byte)
  | .bitcount, [key, first, last, unit] => (.bitcount key) <$> readRange first last (readUnit unit)
  | .bitcount, _ :: _ => .error .countSyntax
  | name, _ => .error (.wrongArity name)

/-- Keys are opaque bytes. Signed canonical LP64 operands are admitted before the
typed handler applies its offset, bit-value and store checks. -/
def decode : List Bytes → Option (Except Error Data.Bitmaps.Command)
  | [] => none
  | word :: args => (name? (foldName word)).map (fun name => decodeArgs name args)

namespace Grammar

open ListArgv.Grammar (Signed)

inductive UnitToken : Bytes → RangeUnit → Prop where
  | byte {word} : Keyword word "BYTE" → UnitToken word .byte
  | bit {word} : Keyword word "BIT" → UnitToken word .bit

inductive Arguments : Name → List Bytes → Data.Bitmaps.Command → Prop where
  | getbit {key word offset} : Signed word offset →
      Arguments .getbit [key, word] (.getbit key offset)
  | setbit {key index bit offset value} : Signed index offset → Signed bit value →
      Arguments .setbit [key, index, bit] (.setbit key offset value)
  | count {key} : Arguments .bitcount [key] (.bitcount key none)
  | countBytes {key first last start stop} : Signed first start → Signed last stop →
      Arguments .bitcount [key, first, last] (.bitcount key (some ⟨start, stop, .byte⟩))
  | countIn {key first last word start stop unit} :
      Signed first start → Signed last stop → UnitToken word unit →
      Arguments .bitcount [key, first, last, word] (.bitcount key (some ⟨start, stop, unit⟩))

end Grammar

inductive Parses : List Bytes → Data.Bitmaps.Command → Prop where
  | command {word args name request} : foldName word = name.token →
      Grammar.Arguments name args request → Parses (word :: args) request

end Silmaril.Servers.Redis.BitmapArgv
