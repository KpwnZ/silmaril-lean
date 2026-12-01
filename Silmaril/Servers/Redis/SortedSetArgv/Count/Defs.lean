module

public import Silmaril.Servers.Redis.Data.SortedSets.Defs
public import Silmaril.Servers.Redis.ListArgv.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.SortedSetArgv.Count

open Data.SortedSets (Score ScoreBound)
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat (Sign)
open ListArgv (ascii)

def token : Bytes := ascii "ZCOUNT"

def InExactRange (n : Int) : Prop := n.natAbs ≤ 2 ^ 53

instance (n : Int) : Decidable (InExactRange n) :=
  inferInstanceAs (Decidable (n.natAbs ≤ 2 ^ 53))

/-- The unbiased exponent and 53-bit significand, including the implicit bit.
The input domain is the positive magnitudes through 2^53. -/
def significand (magnitude : Nat) : Nat × Nat :=
  if magnitude = 2 ^ 53 then (53, 2 ^ 52)
  else (magnitude.log2, magnitude <<< (52 - magnitude.log2))

/-- Binary64 encoding of an integer in the exact range, with positive zero. -/
def integerBits (n : Int) : UInt64 :=
  if n = 0 then 0 else
    let (power, mantissa) := significand n.natAbs
    let sign : Sign := if n < 0 then .negative else .positive
    UInt64.ofBitVec (UnpackedFloat.packComponents Format.binary64 sign
      (BitVec.ofNat 11 (1023 + power)) (BitVec.ofNat 52 mantissa))

def negativeInfinity : Score := ⟨0xfff0000000000000, by decide, by decide⟩
def positiveInfinity : Score := ⟨0x7ff0000000000000, by decide, by decide⟩

def score? (word : Bytes) : Option Score :=
  if word = ascii "-inf" then some negativeInfinity
  else if word = ascii "+inf" then some positiveInfinity
  else do
    let n ← ListArgv.signed? word
    if InExactRange n then Score.ofBits? (integerBits n) else none

/-- An open endpoint has exactly one leading left parenthesis. -/
def bound? : Bytes → Option ScoreBound
  | 0x28 :: body => (score? body).map (fun score => ⟨score, true⟩)
  | word => (score? word).map (fun score => ⟨score, false⟩)

inductive End where
  | lower | upper
  deriving DecidableEq, Repr

inductive Error where
  | wrongArity
  | unsupportedEndpoint (endpoint : End)
  deriving DecidableEq, Repr

def decodeArgs : List Bytes → Except Error Data.SortedSets.Command
  | [key, min, max] => do
    let lower ← (bound? min).elim (.error (.unsupportedEndpoint .lower)) .ok
    let upper ← (bound? max).elim (.error (.unsupportedEndpoint .upper)) .ok
    return .zcount key lower upper
  | _ => .error .wrongArity

def decode : List Bytes → Option (Except Error Data.SortedSets.Command)
  | word :: args => if foldName word = token then some (decodeArgs args) else none
  | [] => none

namespace Grammar

inductive Value : Bytes → Score → Prop where
  | negativeInfinity : Value (ascii "-inf") Count.negativeInfinity
  | positiveInfinity : Value (ascii "+inf") Count.positiveInfinity
  | integer {word n score} : ListArgv.Grammar.Signed word n → InExactRange n →
      score.bits = integerBits n → Value word score

inductive Bound : Bytes → ScoreBound → Prop where
  | closed {word score} : word.head? ≠ some 0x28 → Value word score → Bound word ⟨score, false⟩
  | open_ {word score} : Value word score → Bound (0x28 :: word) ⟨score, true⟩

end Grammar

inductive Parses : List Bytes → Data.SortedSets.Command → Prop where
  | zcount {word key min max lower upper} : foldName word = token →
      Grammar.Bound min lower → Grammar.Bound max upper →
      Parses [word, key, min, max] (.zcount key lower upper)

end Silmaril.Servers.Redis.SortedSetArgv.Count
