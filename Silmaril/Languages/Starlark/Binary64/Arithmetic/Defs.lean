module

import Silmaril.Numeric.Ieee754.Operations
import Silmaril.Numeric.Ieee754.SignedRationalRounding

public section

namespace Silmaril.Languages.Starlark.Binary64

open Silmaril.Numeric.Ieee754 (F64)
open Silmaril.Numeric.Ieee754.Binary64Signs (withSign)
open Silmaril.Numeric.Ieee754.RationalRounding (roundPositive)

/-- Go's integer coercion rejects a rounded infinity, although floating-point
arithmetic on an already converted operand can produce infinity. -/
def intToFinite? (value : Int) : Option UInt64 :=
  let bits := roundPositive (value.natAbs : Rat)
  if bits = 0x7ff0000000000000 then none else some (withSign (decide (value < 0)) bits)

/-- Exact value of the unsigned coefficient and the adjusted decimal exponent. -/
def decimalMagnitude (coefficient : Nat) (exponent : Int) : Rat :=
  (coefficient : Rat) * (10 : Rat) ^ exponent

/-- Parse the finite decimal profile by one exact nearest-even conversion.
Bound exponentiation before constructing the rational. -/
def decimalToFinite? (coefficient : Nat) (exponent : Int) : Option UInt64 :=
  if coefficient = 0 then some 0
  else if exponent.natAbs > 4096 then none
  else
    let bits := roundPositive (decimalMagnitude coefficient exponent)
    if bits = 0x7ff0000000000000 then none else some bits

/-- Unary negation flips the sign even for zeros and NaNs. -/
def neg (bits : UInt64) : UInt64 := (F64.ofBits bits).neg.bits

def add (left right : UInt64) : UInt64 :=
  (F64.addWith .nearestTiesToEven (F64.ofBits left) (F64.ofBits right)).bits

def sub (left right : UInt64) : UInt64 :=
  (F64.subWith .nearestTiesToEven (F64.ofBits left) (F64.ofBits right)).bits

def mul (left right : UInt64) : UInt64 :=
  (F64.mulWith .nearestTiesToEven (F64.ofBits left) (F64.ofBits right)).bits

def div (left right : UInt64) : UInt64 :=
  (F64.divWith .nearestTiesToEven (F64.ofBits left) (F64.ofBits right)).bits

/-- Pinned Go floors the already rounded IEEE quotient. -/
def floorDiv (left right : UInt64) : UInt64 :=
  (F64.roundIntegral .towardNegative (F64.ofBits (div left right))).bits

/-- Go adjusts the truncating remainder when its operands are on opposite
sides of zero and the remainder is nonzero. Exact zero keeps the dividend sign. -/
def mod (left right : UInt64) : UInt64 :=
  let x := F64.ofBits left
  let y := F64.ofBits right
  let remainder := F64.fmod x y
  if (x.lessThan F64.zero != y.lessThan F64.zero) && !remainder.isZero then
    add remainder.bits right
  else remainder.bits

end Silmaril.Languages.Starlark.Binary64
