module

public import Silmaril.Servers.Redis.BitmapArgv.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.BitmapArgv.Extended

open Data.Bitmaps (Operation PosRange RangeUnit)
open ListArgv (Keyword ascii)

inductive Name where
  | bitpos | bitop
  deriving DecidableEq, Repr

def Name.token : Name → Bytes
  | .bitpos => ascii "BITPOS"
  | .bitop => ascii "BITOP"

def name? (word : Bytes) : Option Name :=
  if word = Name.bitpos.token then some .bitpos
  else if word = Name.bitop.token then some .bitop
  else none

def operationSpelling : Operation → String
  | .and => "AND"
  | .or => "OR"
  | .xor => "XOR"
  | .not => "NOT"
  | .diff => "DIFF"
  | .diff1 => "DIFF1"
  | .andor => "ANDOR"
  | .one => "ONE"

def operation? (word : Bytes) : Option Operation :=
  ([.and, .or, .xor, .not, .diff, .diff1, .andor, .one] : List Operation).find?
    (fun op => decide (Keyword word (operationSpelling op)))

/-- The first source is mandatory. Count the remaining occurrences, including
repeated keys and keys that alias the destination. -/
def Sources (op : Operation) (more : List Key) : Prop :=
  match op with
  | .not => more = []
  | .diff | .diff1 | .andor => more ≠ []
  | _ => True

instance (op : Operation) (more : List Key) : Decidable (Sources op more) := by
  cases op <;> unfold Sources <;> infer_instance

inductive Error where
  | wrongArity (name : Name)
  | bitInteger
  | rangeInteger
  | posSyntax
  | opSyntax
  | sourceCount (op : Operation)
  deriving DecidableEq, Repr

def readInt (reason : Error) (word : Bytes) : Except Error Int :=
  (ListArgv.signed? word).elim (.error reason) .ok

def readUnit (word : Bytes) : Except Error RangeUnit :=
  (BitmapArgv.readUnit word).mapError (fun _ => .posSyntax)

def readPosition : List Bytes → Except Error PosRange
  | [] => .ok .whole
  | [first] => do return .from (← readInt .rangeInteger first)
  | [first, last] => do
    return .bounded ⟨← readInt .rangeInteger first, ← readInt .rangeInteger last, .byte⟩
  | [first, last, unit] => do
    let start ← readInt .rangeInteger first
    let mode ← readUnit unit
    return .bounded ⟨start, ← readInt .rangeInteger last, mode⟩
  | _ => .error .posSyntax

def decodeArgs : Name → List Bytes → Except Error Data.Bitmaps.Command
  | .bitpos, key :: bit :: tail => do
    return .bitpos key (← readInt .bitInteger bit) (← readPosition tail)
  | .bitop, word :: dest :: first :: more =>
    match operation? word with
    | none => .error .opSyntax
    | some op =>
      if Sources op more then .ok (.bitop op dest first more) else .error (.sourceCount op)
  | name, _ => .error (.wrongArity name)

/-- A selected name owns lexical and shape errors. A canonical integer other than
zero or one is admitted to the typed BITPOS domain check. -/
def decode : List Bytes → Option (Except Error Data.Bitmaps.Command)
  | [] => none
  | word :: args => (name? (foldName word)).map (fun name => decodeArgs name args)

namespace Grammar

open ListArgv.Grammar (Signed)
open BitmapArgv.Grammar (UnitToken)

inductive Position : List Bytes → PosRange → Prop where
  | whole : Position [] .whole
  | from {first start} : Signed first start → Position [first] (.from start)
  | bytes {first last start stop} : Signed first start → Signed last stop →
      Position [first, last] (.bounded ⟨start, stop, .byte⟩)
  | bounded {first last word start stop unit} :
      Signed first start → Signed last stop → UnitToken word unit →
      Position [first, last, word] (.bounded ⟨start, stop, unit⟩)

inductive Arguments : Name → List Bytes → Data.Bitmaps.Command → Prop where
  | bitpos {key bit tail value range} : Signed bit value → Position tail range →
      Arguments .bitpos (key :: bit :: tail) (.bitpos key value range)
  | bitop {word dest first more op} : Keyword word (operationSpelling op) → Sources op more →
      Arguments .bitop (word :: dest :: first :: more) (.bitop op dest first more)

end Grammar

inductive Parses : List Bytes → Data.Bitmaps.Command → Prop where
  | command {word args name request} : foldName word = name.token →
      Grammar.Arguments name args request → Parses (word :: args) request

end Silmaril.Servers.Redis.BitmapArgv.Extended
