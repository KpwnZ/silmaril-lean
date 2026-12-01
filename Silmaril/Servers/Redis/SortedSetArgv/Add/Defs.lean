module

public import Silmaril.Servers.Redis.Data.SortedSets.Defs
public import Silmaril.Servers.Redis.SortedSetArgv.IntegerScore.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.SortedSetArgv.Add

open Data.SortedSets (AddOptions)
open ListArgv (ascii)

def token : Bytes := ascii "ZADD"

inductive Flag where
  | nx | xx | gt | lt | ch | incr
  deriving DecidableEq, Repr

def Flag.token : Flag → Bytes
  | .nx => ascii "NX"
  | .xx => ascii "XX"
  | .gt => ascii "GT"
  | .lt => ascii "LT"
  | .ch => ascii "CH"
  | .incr => ascii "INCR"

def Flag.enable (flag : Flag) (options : AddOptions) : AddOptions :=
  match flag with
  | .nx => { options with nx := true }
  | .xx => { options with xx := true }
  | .gt => { options with gt := true }
  | .lt => { options with lt := true }
  | .ch => { options with ch := true }
  | .incr => { options with incr := true }

def flag? (word : Bytes) : Option Flag :=
  ([.nx, .xx, .gt, .lt, .ch, .incr] : List Flag).find? (fun flag => foldName word == flag.token)

def scan (options : AddOptions) : List Bytes → AddOptions × List Bytes
  | [] => (options, [])
  | word :: rest =>
    match flag? word with
    | some flag => scan (flag.enable options) rest
    | none => (options, word :: rest)

def pairWords : List Bytes → Option (List (Bytes × Bytes))
  | [] => some []
  | score :: member :: rest => (pairWords rest).map ((score, member) :: ·)
  | [_] => none

inductive Error where
  | wrongArity
  | syntax
  | unsupportedIncr
  | unsupportedScore (pairIndex : Nat)
  deriving DecidableEq, Repr

/-- Read every score in order. The index is zero-based. -/
def readPairs (index : Nat) : List (Bytes × Bytes) → Except Error (List (UInt64 × Bytes))
  | [] => .ok []
  | (word, member) :: rest => do
    let bits ← (IntegerScore.bits? word).elim (.error (.unsupportedScore index)) .ok
    let more ← readPairs (index + 1) rest
    return (bits, member) :: more

/-- Validate the pair list before routing to the typed handler. Compatible and
conflicting flags both route on canonical operands. The typed handler owns
conflict precedence, key lookup, and the per-occurrence update fold. -/
def decodeArgs : List Bytes → Except Error Data.SortedSets.Command
  | key :: word :: next :: rest => do
    let (options, tail) := scan {} (word :: next :: rest)
    let some (first :: more) := pairWords tail | throw .syntax
    if options.incr then throw .unsupportedIncr
    let pair :: pairs ← readPairs 0 (first :: more) | throw .syntax
    return .zadd key options pair pairs
  | _ => .error .wrongArity

def decode : List Bytes → Option (Except Error Data.SortedSets.Command)
  | word :: args => if foldName word = token then some (decodeArgs args) else none
  | [] => none

namespace Grammar

/-- The maximal option prefix. Repeated flags set the same bit. -/
inductive Options : AddOptions → List Bytes → AddOptions → List Bytes → Prop where
  | nil {options} : Options options [] options []
  | stop {options word rest} : (∀ flag : Flag, foldName word ≠ flag.token) →
      Options options (word :: rest) options (word :: rest)
  | flag {options word rest flag final tail} : foldName word = Flag.token flag →
      Options (flag.enable options) rest final tail →
      Options options (word :: rest) final tail

def Pair (words : Bytes × Bytes) (pair : UInt64 × Bytes) : Prop :=
  IntegerScore.Parses words.1 pair.1 ∧ words.2 = pair.2

end Grammar

inductive Parses : List Bytes → Data.SortedSets.Command → Prop where
  | zadd {word key args options words first more} :
      foldName word = token →
      Grammar.Options {} args options (words.flatMap (fun (score, member) => [score, member])) →
      options.incr = false →
      List.Forall₂ Grammar.Pair words (first :: more) →
      Parses (word :: key :: args) (.zadd key options first more)

end Silmaril.Servers.Redis.SortedSetArgv.Add
