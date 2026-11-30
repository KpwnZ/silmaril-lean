module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Defs

@[expose] public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Cryptids

def term74Source : String :=
  "(λ1111(λ1)1(λ2))(λλλ1(322222))"

def term74Bits : String :=
  "01000101010101011010101000101000110000000011001010101011110110110110110110"

def term74 : Option Term :=
  decode (term74Bits.toList.map (· == '1'))

def term179Source : String :=
  "λ((λ11)(λ211))(λλλλ(1(4(λ41222))(2(3(4λ1)2)(3(4λ1)1111))))(λ1)(λλ2)(λλ2)(λλ1)(λλ1)(λλλ1)"

def term179Bits : String :=
  "000101010101010101000110100001011101010000000000101100111110000101010111110101101101100101110010111100111110001011001010101011110011111000101010101000100000110000011000001000001000000010"

def term179 : Option Term :=
  decode (term179Bits.toList.map (· == '1'))

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Cryptids
