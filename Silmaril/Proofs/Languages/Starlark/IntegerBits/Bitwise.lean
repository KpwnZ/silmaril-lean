module

public import Silmaril.Languages.Starlark.IntegerBits.Defs
import all Init.Data.Int.Bitwise.Basic
import Init.Data.Nat.Bitwise.Lemmas

public section

namespace Silmaril.Proofs.Languages.Starlark.IntegerBits

open Silmaril.Languages.Starlark.IntegerBits

theorem testBit_complement (value : Int) (index : Nat) :
    testBit (~~~value) index = !testBit value index := by
  change testBit (Int.not value) index = _
  cases value <;> simp [Int.not, testBit]

theorem testBit_and (left right : Int) (index : Nat) :
    testBit (bitAnd left right) index = (testBit left index && testBit right index) := by
  cases left <;> cases right <;>
    simp only [bitAnd, testBit, andNot, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
  all_goals
    rename_i a b
    cases a.testBit index <;> cases b.testBit index <;> rfl

theorem testBit_or (left right : Int) (index : Nat) :
    testBit (bitOr left right) index = (testBit left index || testBit right index) := by
  cases left <;> cases right <;>
    simp only [bitOr, testBit, andNot, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
  all_goals
    rename_i a b
    cases a.testBit index <;> cases b.testBit index <;> rfl

theorem testBit_xor (left right : Int) (index : Nat) :
    testBit (bitXor left right) index = (testBit left index ^^ testBit right index) := by
  cases left <;> cases right <;> simp only [bitXor, testBit, Nat.testBit_xor]
  all_goals
    rename_i a b
    cases a.testBit index <;> cases b.testBit index <;> rfl

end Silmaril.Proofs.Languages.Starlark.IntegerBits
