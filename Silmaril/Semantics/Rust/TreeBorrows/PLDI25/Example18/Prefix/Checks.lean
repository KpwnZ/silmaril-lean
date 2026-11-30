module

import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Prefix.Thms
meta import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectedWrite.Defs
meta import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Prefix.Defs

namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18

private def external : Location := (1, -2)
private def localLoc : Location := (2, 0)

private def active (off : Int) : Option LazyPermission :=
  if off = -2 then some ⟨.initialized, .active⟩ else none

private def tree : Sparse.Tree :=
  [⟨⟨0, [], none, .disabled⟩, active⟩,
   ⟨⟨1, [0], some ⟨7, .strong⟩, .reserved false⟩, active⟩,
   ⟨⟨2, [0], none, .reserved false⟩, fun _ => none⟩,
   ⟨⟨3, [0, 1], none, .reserved false⟩, fun off =>
      if off = -2 then some ⟨.lazy, .disabled⟩ else none⟩]

private def localTree : Sparse.Tree :=
  [⟨⟨4, [], none, .disabled⟩, fun off =>
      if off = 0 then some ⟨.initialized, .active⟩ else none⟩]

private def before : Sparse.State where
  heap := fun l =>
    if l = external then some (.integer 10)
    else if l = localLoc then some (.pointer external 1) else none
  blocks := fun b => if b = 1 then some tree else if b = 2 then some localTree else none
  calls := [7, 8]
  nextTag := 5
  nextCall := 9

private def writtenTree : Sparse.Tree :=
  (ProtectedWrite.write tree before.calls ⟨external, 1, 1⟩).getD tree

private def after : Sparse.State :=
  { before with heap := storeZero before.heap external
                blocks := replaceBlock before.blocks external.1 writtenTree }

example : Source.PrimStep PrefixHead (writeThenFree external 1 localLoc 4 7) before
    (.letE none (.val [.poison]) (freeThenExit localLoc 4 7)) after [] := by
  refine ⟨[.letRhs none (freeThenExit localLoc 4 7)], _, _, rfl, rfl, .headImpure
    (.writeBS (show (before.heap external).isSome = true from rfl)) (.writeIS rfl ?_)⟩
  have success : (ProtectedWrite.write tree before.calls ⟨external, 1, 1⟩).isSome = true := by
    simp [ProtectedWrite.write, ProtectedWrite.writeItem, ProtectedWrite.writeAt,
      tree, before, external, active, Sparse.Place.offsets, Sparse.ItemInfo.path,
      Sparse.Item.effective, accessRelation, protectorActive, applyAccessPerm,
      applyAccessPermInner, afterAccessInit, Relation.isLocal]
  obtain ⟨next, run⟩ := Option.isSome_iff_exists.mp success
  simp [writtenTree, run]

#guard after.heap external == some (.integer 0)
#guard after.heap localLoc == some (.pointer external 1)
#guard (writtenTree.map fun item => item.entries (-2)) ==
  [some ⟨.initialized, .active⟩, some ⟨.initialized, .active⟩,
   some ⟨.lazy, .disabled⟩, some ⟨.lazy, .disabled⟩]
#guard (writtenTree.map fun item => item.entries (-1)) == [none, none, none, none]
#guard (freeCell after localLoc).heap external == some (.integer 0)
#guard ((freeCell after localLoc).blocks localLoc.1).isNone

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
