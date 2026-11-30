module

public import Silmaril.Languages.Starlark.IntegerBits.Defs
import Silmaril.Proofs.Languages.Starlark.IntegerBits.Bitwise

public section

namespace Silmaril.Languages.Starlark.IntegerBits

theorem testBit_complement (value : Int) (index : Nat) :
    testBit (~~~value) index = !testBit value index :=
  Proofs.Languages.Starlark.IntegerBits.testBit_complement value index

theorem testBit_and (left right : Int) (index : Nat) :
    testBit (bitAnd left right) index = (testBit left index && testBit right index) :=
  Proofs.Languages.Starlark.IntegerBits.testBit_and left right index

theorem testBit_or (left right : Int) (index : Nat) :
    testBit (bitOr left right) index = (testBit left index || testBit right index) :=
  Proofs.Languages.Starlark.IntegerBits.testBit_or left right index

theorem testBit_xor (left right : Int) (index : Nat) :
    testBit (bitXor left right) index = (testBit left index ^^ testBit right index) :=
  Proofs.Languages.Starlark.IntegerBits.testBit_xor left right index

end Silmaril.Languages.Starlark.IntegerBits
