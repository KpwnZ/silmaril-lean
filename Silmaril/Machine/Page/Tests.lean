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

/-- NOT flips the value pointwise on a compressed 1 GiB page.
Uses `rfl`: `Page.not (.uniform b) = .uniform (~~~b)` and `~~~0xAB = 0x54` are
definitionally true; `decide +kernel` would need `DecidableEq (Page 30)`. -/
example : ((.uniform 0xAB : Page1G).not) = (.uniform 0x54 : Page1G) := rfl

/-! ### 6. Decompose / recompose preserves bytes -/

/-- Left half of `uniform 0` on `Page4K` is `uniform 0` on `Page (12-1)`. -/
example : (Page.zero : Page4K).left = (.uniform 0 : Page 11) := rfl

/-- Right half of `uniform 0` on `Page4K` is `uniform 0`. -/
example : (Page.zero : Page4K).right = (.uniform 0 : Page 11) := rfl

/-- Recomposing two zero halves gives `uniform 0` (mkBranch collapses). -/
example : Page.compose (.uniform 0 : Page 11) (.uniform 0) =
    (.uniform 0 : Page4K) := rfl

/-! ### 7. Structural node count (concrete path/node bound)

`Page.nodeCount` counts `uniform` and `branch` constructors.

For a uniform `Page h`, `nodeCount = 1`.
For a sparse update at height `h` (writing a non-zero byte to a zero page), the
update creates one `branch` node and one unchanged `uniform 0` leaf per level,
plus the final `uniform v` leaf at height 0. This gives exactly `2*h + 1` nodes.

**This is a structural proxy for memory cost**, not a measured allocation.
Actual allocation depends on the runtime's allocator. We distinguish:
- Structural node count (`nodeCount`): definitional, kernel-checkable, proven O(h).
- Actual memory/time: not measured here; O(nodeCount) with a constant factor
  depending on constructor size (each `branch` or `uniform` is a small object).
Dense (all-branch) pages have nodeCount up to `2^(h+1) - 1`; we do NOT claim
sublinear cost for the dense case.
-/

/-- A fresh zero `Page4K` has 1 node. -/
example : (Page.zero : Page4K).nodeCount = 1 := by decide +kernel

/-- Sparse update on `Page4K` (height 12): one write creates 2*12+1 = 25 nodes. -/
example : ((Page.zero : Page4K).update 100 42).nodeCount = 25 := by decide +kernel

/-- After clear, the sparse page collapses back to 1 node. -/
example : ((Page.zero : Page4K).update 100 42).clear.nodeCount = 1 := by decide +kernel

/-- Sparse update on `Page1G` (height 30): one write creates 2*30+1 = 61 nodes.
    This directly checks the O(h) path cost for a 1 GiB page — the kernel
    evaluates the 30-level recursion without expanding 2^30 bytes. -/
example : ((Page.zero : Page1G).update (2 ^ 20) 0xFF).nodeCount = 61 := by decide +kernel

/-- After clearing the sparse 1 GiB page, it collapses back to 1 node. -/
example : ((Page.zero : Page1G).update (2 ^ 20) 0xFF).clear.nodeCount = 1 := by decide +kernel

/-- Uniform NOT preserves 1 node (no expansion). -/
example : ((Page.zero : Page1G).not).nodeCount = 1 := by decide +kernel

/-- XOR of two uniform pages stays uniform (1 node). -/
example : (Page.xor (Page.zero : Page1G) (.uniform 0xFF)).nodeCount = 1 := by decide +kernel

/-! ### 8. All-width operator instances

Confirm the instances compile and can be used for all named widths.
-/

/-- `Page512` NOT is uniform. -/
example : (~~~(Page.zero : Page512)) = .uniform 0xFF := rfl

/-- `Page1K` XOR is pointwise. -/
example : (Page.zero : Page1K) ^^^ .uniform 0xFF = .uniform 0xFF := rfl

/-- `Page2K` AND is pointwise. -/
example : (.uniform 0xFF : Page2K) &&& (Page.zero : Page2K) = (.uniform 0 : Page2K) := rfl

/-- `Page64K` OR is pointwise. -/
example : (Page.zero : Page64K) ||| .uniform 42 = .uniform 42 := rfl

/-- `Page1M` NOT roundtrip. -/
example : ~~~(~~~(Page.zero : Page1M)) = .uniform 0 := rfl

end Silmaril.Machine.Page.Tests
