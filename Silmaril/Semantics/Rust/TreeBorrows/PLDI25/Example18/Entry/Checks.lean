module

import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Thms
meta import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Defs

namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry

private def root : Sparse.Item :=
  ⟨⟨3, [], none, .disabled⟩, fun off =>
    if off = -2 then some ⟨.initialized, .active⟩ else none⟩

private def initial : Sparse.State :=
  ⟨fun l => if l = (1, -2) then some (.integer 7) else none,
    fun b => if b = 1 then some [root] else none, [4], 5, 7⟩

private def out := retag (initCall initial) (1, -2) 3 7

#guard out.isSome
#guard out.map (·.calls) == some [7, 4]
#guard out.map (·.nextTag) == some 6

-- The new protector has one initialized entry. Its default governs the next byte.
#guard (out.bind fun s => (s.blocks 1).bind List.head?).map
    (fun item => (item.info.path, item.info.protector.map Protector.call,
      item.effective (-2), item.effective (-1))) ==
  some ([3, 5], some 7, ⟨.initialized, .reserved false⟩, ⟨.lazy, .reserved false⟩)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
