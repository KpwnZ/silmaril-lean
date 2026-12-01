module

public import Silmaril.Machine.Page.Thms

/-! # Compressed kernel pages: deterministic kernel examples

All examples here are checked by the Lean kernel (`decide +kernel` or `rfl`).
Nothing is evaluated natively. No page is ever fully expanded to `2^30` bytes;
compression is preserved throughout.

## Examples

1. **Large zero page** — a `Page1G` fits in O(1) space as `uniform 0`.
2. **Far read** — reading byte 2^29 of a zero `Page1G` returns `0`.
3. **Sparse update** — writing one non-zero byte to a zero page, then reading
   back and reading a neighbouring byte.
4. **Clear and collapse** — clearing a sparse page returns `uniform 0`.
5. **Logical ops** — NOT / XOR / AND / OR on compressed pages stay compressed.

## Notes on cost

* All `decide +kernel` goals are over concrete, fully reduced terms. The page
  trees involved have O(1) or O(h) nodes (never `2^h` leaf bytes).
* The `Page1G` examples never expand past the structural depth of 30. Memory
  and time are bounded by the tree structure, not the virtual byte count.
* Dense (branch-heavy) pages at large heights would be expensive. We do not
  claim sublinear cost for all cases; we claim it for the uniform/sparse cases
  demonstrated here.
-/

@[expose] public section

namespace Silmaril.Machine.Page.Tests

open Silmaril.Machine.Page

/-! ### 1. Large zero page fits in O(1) space -/

/-- A `Page1G` zero page is a single `uniform 0` constructor. -/
example : (Page.zero : Page1G) = .uniform 0 := rfl

/-- A `Page4K` zero page is also `uniform 0`. -/
example : (Page.zero : Page4K) = .uniform 0 := rfl

/-! ### 2. Far read on a zero page -/

/-- Reading any byte of a 1 GiB zero page returns 0.
    Index `2^29` is half-way into the page (in the right child at any height ≥ 30). -/
example : (Page.zero : Page1G).read (2 ^ 29) = 0 := by decide +kernel

/-- Reading byte 0 of a zero `Page4K` returns 0. -/
example : (Page.zero : Page4K).read 0 = 0 := by decide +kernel

/-- Reading byte 4095 (last byte) of a zero `Page4K` returns 0. -/
example : (Page.zero : Page4K).read 4095 = 0 := by decide +kernel

/-! ### 3. Sparse update: write one byte and read back -/

/-- A single write to a zero `Page4K`, then read-after-write. -/
example : ((Page.zero : Page4K).update 100 42).read 100 = 42 := by decide +kernel

/-- The neighbouring byte is unchanged. -/
example : ((Page.zero : Page4K).update 100 42).read 101 = 0 := by decide +kernel

/-- Byte 0 is unchanged after a write to byte 100. -/
example : ((Page.zero : Page4K).update 100 42).read 0 = 0 := by decide +kernel

/-- Sparse update on `Page1G`: write byte 2^20 to 0xFF. -/
example : ((Page.zero : Page1G).update (2 ^ 20) 0xFF).read (2 ^ 20) = 0xFF := by
  decide +kernel

/-- Neighbouring byte (2^20 + 1) is still 0 after the sparse write. -/
example : ((Page.zero : Page1G).update (2 ^ 20) 0xFF).read (2 ^ 20 + 1) = 0 := by
  decide +kernel

/-! ### 4. Clear and collapse -/

/-- Clearing a zero page returns a zero page (stays `uniform 0`). -/
example : (Page.zero : Page4K).clear = .uniform 0 := rfl

/-- Clearing a sparse `Page4K` (after writing one byte) returns `uniform 0`. -/
example : ((Page.zero : Page4K).update 100 42).clear = .uniform 0 := rfl

/-- After clearing, reading any byte returns 0. -/
example : ((Page.zero : Page4K).update 100 42).clear.read 0 = 0 := by decide +kernel

/-! ### 5. Logical operations on compressed pages -/

/-- NOT of a zero page is `uniform 0xFF` — still one constructor. -/
example : (Page.zero : Page4K).not = .uniform 0xFF := rfl

/-- NOT of `uniform 0xFF` is `uniform 0`. -/
example : ((.uniform 0xFF : Page4K).not) = .uniform 0 := rfl

/-- NOT is an involution on `Page4K`. -/
example : (Page.zero : Page4K).not.not = .uniform 0 := rfl

/-- XOR of a zero page with itself is zero. -/
example : Page.xor (Page.zero : Page4K) Page.zero = .uniform 0 := rfl

/-- XOR of zero with `uniform 0xFF` is `uniform 0xFF`. -/
example : Page.xor (Page.zero : Page4K) (.uniform 0xFF) = .uniform 0xFF := rfl

/-- AND of `uniform 0xFF` with zero is zero. -/
example : Page.and (.uniform 0xFF : Page4K) Page.zero = .uniform 0 := rfl

/-- OR of zero with `uniform 0xFF` is `uniform 0xFF`. -/
example : Page.or (Page.zero : Page4K) (.uniform 0xFF) = .uniform 0xFF := rfl

/-- XOR of a uniform page with itself is zero — collapses via `mkBranch`. -/
example : Page.xor (.uniform 42 : Page4K) (.uniform 42) = .uniform 0 := rfl

/-- NOT flips the value pointwise on a compressed 1 GiB page. -/
example : ((.uniform 0xAB : Page1G).not) = .uniform 0x54 := by decide +kernel

/-! ### 6. Decompose / recompose preserves bytes -/

/-- Left half of `uniform 0` on `Page4K` is `uniform 0` on `Page (12-1)`. -/
example : (Page.zero : Page4K).left = (.uniform 0 : Page 11) := rfl

/-- Right half of `uniform 0` on `Page4K` is `uniform 0`. -/
example : (Page.zero : Page4K).right = (.uniform 0 : Page 11) := rfl

/-- Recomposing two zero halves gives `uniform 0` (mkBranch collapses). -/
example : Page.compose (.uniform 0 : Page 11) (.uniform 0) =
    (.uniform 0 : Page4K) := rfl

end Silmaril.Machine.Page.Tests
