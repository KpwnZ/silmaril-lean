module

import Silmaril.Prelude.Tokens.Dual.Thms

/-! # Tests for `KDTokens`

Kernel-checked properties of the dual-indexed token sequence.  Each `example`
runs `decide +kernel` so the Lean kernel (not compiled code) verifies the claim. -/

namespace Silmaril.KDTokens.Tests

private def sample : KDTokens Char :=
  KDTokens.ofList [('a', 1), ('b', 2), ('c', 0), ('d', 3), ('e', 1)]

-- size = 5 tokens, byteSpan = 1+2+0+3+1 = 7
example : sample.size = 5 := by decide +kernel
example : sample.byteSpan = 7 := by decide +kernel

-- Token-index lookup
example : sample.getByToken? 0 = some ('a', 1) := by decide +kernel
example : sample.getByToken? 2 = some ('c', 0) := by decide +kernel
example : sample.getByToken? 4 = some ('e', 1) := by decide +kernel
example : sample.getByToken? 5 = none := by decide +kernel

-- Byte-offset lookup.  Byte map: a→[0,1), b→[1,3), c→∅ (zero-width), d→[3,6), e→[6,7)
example : sample.getByByte? 0 = some ('a', 1) := by decide +kernel
example : sample.getByByte? 1 = some ('b', 2) := by decide +kernel
example : sample.getByByte? 2 = some ('b', 2) := by decide +kernel
-- offset 3: start of 'd' (zero-width 'c' is transparent)
example : sample.getByByte? 3 = some ('d', 3) := by decide +kernel
example : sample.getByByte? 5 = some ('d', 3) := by decide +kernel
example : sample.getByByte? 6 = some ('e', 1) := by decide +kernel
-- offset 7 is out of range
example : sample.getByByte? 7 = none := by decide +kernel

-- push preserves structure
private def grown : KDTokens Char := sample.push 'f' 4
example : grown.size = 6 := by decide +kernel
example : grown.byteSpan = 11 := by decide +kernel
example : grown.getByToken? 5 = some ('f', 4) := by decide +kernel
example : grown.getByByte? 7 = some ('f', 4) := by decide +kernel
example : grown.getByByte? 10 = some ('f', 4) := by decide +kernel
example : grown.getByByte? 11 = none := by decide +kernel

-- ofKTokens: lift a KTokens with a width function
-- Use the existing KTokens API (KTokens is KDTokens without byte caching)
-- Here we build a small sequence inline via ofList for the lifted test.
private def fromWidths : KDTokens Char :=
  KDTokens.ofList [('x', 3), ('y', 0), ('z', 2)]

example : fromWidths.size = 3 := by decide +kernel
example : fromWidths.byteSpan = 5 := by decide +kernel
example : fromWidths.getByToken? 1 = some ('y', 0) := by decide +kernel
-- 'y' is zero-width: byte offset 3 goes straight to 'z'
example : fromWidths.getByByte? 3 = some ('z', 2) := by decide +kernel
-- listGetByByte? agrees at the same offset
example : KDTokens.listGetByByte? fromWidths.toList 3 = some ('z', 2) := by decide +kernel

end Silmaril.KDTokens.Tests
