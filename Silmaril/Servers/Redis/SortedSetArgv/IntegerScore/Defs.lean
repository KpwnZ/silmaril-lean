module

public import Silmaril.Servers.Redis.Data.SortedSets.Value.Defs
public import Silmaril.Servers.Redis.ListArgv.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.SortedSetArgv.IntegerScore

open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat (Sign)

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

/-- A canonical decimal integer with an exact binary64 representation in the
contiguous interval from -2^53 to 2^53, inclusive. -/
def bits? (word : Bytes) : Option UInt64 := do
  let n ← ListArgv.signed? word
  if InExactRange n then some (integerBits n) else none

def Parses (word : Bytes) (bits : UInt64) : Prop :=
  ∃ n, ListArgv.Grammar.Signed word n ∧ InExactRange n ∧ bits = integerBits n

end Silmaril.Servers.Redis.SortedSetArgv.IntegerScore
