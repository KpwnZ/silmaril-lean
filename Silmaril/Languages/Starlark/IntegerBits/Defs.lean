module

public import Init.Data.Int.Bitwise.Basic

@[expose] public section

namespace Silmaril.Languages.Starlark.IntegerBits

/-- Clear the bits of `left` that are set in `right`. -/
def andNot (left right : Nat) : Nat := left ^^^ (left &&& right)

-- A negative integer `negSucc n` has the complemented bits of `n`.
def bitAnd : Int → Int → Int
  | .ofNat left, .ofNat right => .ofNat (left &&& right)
  | .ofNat left, .negSucc right => .ofNat (andNot left right)
  | .negSucc left, .ofNat right => .ofNat (andNot right left)
  | .negSucc left, .negSucc right => .negSucc (left ||| right)

def bitOr : Int → Int → Int
  | .ofNat left, .ofNat right => .ofNat (left ||| right)
  | .ofNat left, .negSucc right => .negSucc (andNot right left)
  | .negSucc left, .ofNat right => .negSucc (andNot left right)
  | .negSucc left, .negSucc right => .negSucc (left &&& right)

def bitXor : Int → Int → Int
  | .ofNat left, .ofNat right | .negSucc left, .negSucc right => .ofNat (left ^^^ right)
  | .ofNat left, .negSucc right | .negSucc left, .ofNat right => .negSucc (left ^^^ right)

/-- Observe any bit of the integer's infinite two's-complement representation. -/
def testBit (value : Int) (index : Nat) : Bool :=
  match value with
  | .ofNat n => n.testBit index
  | .negSucc n => !n.testBit index

end Silmaril.Languages.Starlark.IntegerBits
