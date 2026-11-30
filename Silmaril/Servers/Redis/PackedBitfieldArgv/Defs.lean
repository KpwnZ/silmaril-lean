module

public import Silmaril.Servers.Redis.Data.PackedBitfields.Defs
public import Silmaril.Servers.Redis.ListArgv.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.PackedBitfieldArgv

open Data.PackedBitfields (Encoding Offset Op Overflow)
open ListArgv (ascii signed?)

inductive Name where
  | bitfield
  | bitfieldRo
  deriving DecidableEq, Repr

def Name.token : Name → Bytes
  | .bitfield => ascii "BITFIELD"
  | .bitfieldRo => ascii "BITFIELD_RO"

def name? (word : Bytes) : Option Name :=
  if word = Name.bitfield.token then some .bitfield
  else if word = Name.bitfieldRo.token then some .bitfieldRo
  else none

def Name.command : Name → Key → List Op → Data.PackedBitfields.Command
  | .bitfield => .bitfield
  | .bitfieldRo => .bitfieldRo

inductive Error where
  | wrongArity (name : Name)
  | tooManyTokens
  deriving DecidableEq, Repr

/-- Bound the number of tokens after the key, including mode directives and operands. -/
def maxTokens : Nat := 128

/-- Redis uses C strings for keyword matching and the width lexer. -/
def cString (word : Bytes) : Bytes := word.takeWhile (· != 0)

def keyword (word : Bytes) (upper : String) : Bool :=
  foldName (cString word) == ascii upper

def encoding? : Bytes → Option Encoding
  | tag :: digits => do
    if tag != 0x69 && tag != 0x75 then none else
      let width ← signed? (cString digits)
      if width < 0 then none else some ⟨tag == 0x69, width.toNat⟩
  | [] => none

def offset (word : Bytes) : Offset :=
  match word with
  | 0x23 :: rest => ((signed? rest).map Offset.index).getD .invalid
  | _ => ((signed? word).map Offset.bit).getD .invalid

def overflow? (word : Bytes) : Option Overflow :=
  if keyword word "WRAP" then some .wrap
  else if keyword word "SAT" then some .sat
  else if keyword word "FAIL" then some .fail
  else none

structure Group (args : List Bytes) where
  op : Op
  rest : List Bytes
  shorter : rest.length ≤ args.length

/-- Classify one group, preserving operand positions even when lexical conversion
fails. An unknown or truncated group produces a syntax marker at its position. -/
def group? (word : Bytes) (args : List Bytes) : Option (Group args) :=
  if keyword word "GET" then
    match args with
    | enc :: pos :: rest => some ⟨.get (encoding? enc) (offset pos), rest, by simp only [List.length_cons]; omega⟩
    | _ => none
  else if keyword word "SET" then
    match args with
    | enc :: pos :: value :: rest =>
      some ⟨.set (encoding? enc) (offset pos) (signed? value), rest, by simp only [List.length_cons]; omega⟩
    | _ => none
  else if keyword word "INCRBY" then
    match args with
    | enc :: pos :: increment :: rest =>
      some ⟨.incrby (encoding? enc) (offset pos) (signed? increment), rest, by simp only [List.length_cons]; omega⟩
    | _ => none
  else if keyword word "OVERFLOW" then
    match args with
    | mode :: rest => some ⟨.overflow (overflow? mode), rest, by simp only [List.length_cons]; omega⟩
    | _ => none
  else none

def readOps : List Bytes → List Op
  | [] => []
  | word :: args =>
    match group? word args with
    | none => [.syntaxError]
    | some group => group.op :: readOps group.rest
termination_by words => words.length
decreasing_by exact Nat.lt_succ_of_le group.shorter

/-- Read each complete group in order, stopping at the first ungroupable token. -/
inductive Groups : List Bytes → List Op → Prop where
  | nil : Groups [] []
  | malformed {word args} : group? word args = none → Groups (word :: args) [.syntaxError]
  | cons {word args ops} {group : Group args} :
      group? word args = some group → Groups group.rest ops →
      Groups (word :: args) (group.op :: ops)

def decodeArgs (name : Name) : List Bytes → Except Error Data.PackedBitfields.Command
  | [] => .error (.wrongArity name)
  | key :: args =>
    if args.length ≤ maxTokens then .ok (name.command key (readOps args))
    else .error .tooManyTokens

def decode : List Bytes → Option (Except Error Data.PackedBitfields.Command)
  | [] => none
  | word :: args => (name? (foldName word)).map (fun name => decodeArgs name args)

inductive Parses : List Bytes → Data.PackedBitfields.Command → Prop where
  | command {word key args ops} {name : Name} :
      foldName word = name.token → args.length ≤ maxTokens → Groups args ops →
      Parses (word :: key :: args) (name.command key ops)

end Silmaril.Servers.Redis.PackedBitfieldArgv
