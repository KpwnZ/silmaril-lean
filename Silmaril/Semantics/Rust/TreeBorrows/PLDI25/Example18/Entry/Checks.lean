module

import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Thms
meta import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen.Defs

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
#guard (out.bind fun s => s.blocks 1).map (List.map fun i => i.info.path) == some [[3], [3, 5]]
#guard (out.bind fun s => (s.blocks 1).bind (·[1]?)).map
    (fun item => (item.info.path, item.info.protector.map Protector.call,
      item.effective (-2), item.effective (-1))) ==
  some ([3, 5], some 7, ⟨.initialized, .reserved false⟩, ⟨.lazy, .reserved false⟩)

-- The implicit read preserves a live older strong protector on a Frozen sibling.
private def frozenAlias : Sparse.Item :=
  ⟨⟨4, [3], some ⟨4, .strong⟩, .frozen⟩, fun off =>
    if off = -2 then some ⟨.initialized, .frozen⟩ else none⟩

private def aliased : Sparse.State :=
  { initial with blocks := fun b => if b = 1 then some [root, frozenAlias] else none }

private def aliasedOut := retag (initCall aliased) (1, -2) 3 7

#guard aliasedOut.isSome
#guard (aliasedOut.bind fun s => s.blocks 1).map
    (List.map fun node => (node.info.path, node.info.protector, node.effective (-2))) ==
  some [([3], none, ⟨.initialized, .active⟩),
    ([3, 5], some ⟨7, .strong⟩, ⟨.initialized, .reserved false⟩),
    ([3, 4], some ⟨4, .strong⟩, ⟨.initialized, .frozen⟩)]

-- The same live initialized Frozen sibling blocks the later foreign write.
#guard (aliasedOut.bind fun s => (s.blocks 1).bind fun tree =>
  ProtectedWrite.write tree s.calls ⟨(1, -2), 5, 1⟩).isNone

-- Frozen insertion at the first of two siblings, each with its own child.
private def frozenItem (tag : Sparse.NumericTag) : Source.Frozen.Item :=
  ⟨tag, none, .disabled, fun _ => none⟩

private def otherSibling : Source.Frozen.Tree :=
  .branch (frozenItem 7) .empty (.branch (frozenItem 8) .empty .empty)

private def oldChild : Source.Frozen.Tree := .branch (frozenItem 9) .empty .empty

private def frozenInput : Source.Frozen.Tree :=
  .branch (frozenItem 3) .empty (.branch (frozenItem 4) otherSibling oldChild)

private def frozenOutput : Source.Frozen.Tree :=
  .branch (frozenItem 3) .empty
    (.branch (frozenItem 4) otherSibling
      (.branch ⟨10, some ⟨7, .strong⟩, .reserved false, fun _ => none⟩ oldChild .empty))

example :
    insertChild ((frozenItem 4).encode [3]) (newChild [3, 4] 10 7) (frozenInput.encode []) =
      frozenOutput.encode [] := by
  rfl

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
