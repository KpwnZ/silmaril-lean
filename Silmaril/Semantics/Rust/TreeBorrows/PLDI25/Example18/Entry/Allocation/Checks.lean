module

import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.Thms
meta import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.Defs

namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation

private def heap : Sparse.Heap := fun l =>
  if l = (2, -1) then some (.integer 4) else if l = (7, 3) then some (.integer 9) else none

-- The selector returns the successor of the largest occupied block, even
-- when smaller positive identifiers are unused and offsets are signed.
private theorem selects_eight : FreshBlock heap 8 := by
  refine ⟨?_, Or.inr ⟨(7, 3), rfl, rfl⟩⟩
  intro l present
  by_cases atTwo : l = (2, -1)
  · subst l
    decide
  · by_cases atSeven : l = (7, 3)
    · subst l
      decide
    · simp [heap, atTwo, atSeven] at present

example {block : Block} (selected : FreshBlock heap block) : block = 8 :=
  fresh_block_unique selected selects_eight

private def initial : Sparse.State := ⟨heap, fun _ => none, [1], 5, 2⟩

#guard (withCell initial 8 .poison).heap (8, 0) == some .poison
#guard (withCell initial 8 (.pointer (7, 3) 4)).heap (8, 0) == some (.pointer (7, 3) 4)
#guard (withCell initial 8 (.pointer (7, 3) 4)).heap (7, 3) == some (.integer 9)
#guard ((withCell initial 8 .poison).blocks 8).map (List.map fun i =>
    (i.info.tag, i.effective 0, i.effective 1)) ==
  some [(5, ⟨.initialized, .active⟩, ⟨.lazy, .disabled⟩)]

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation
