module

import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Defs
meta import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Defs

namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases

private def loc : Location := (1, -2)

private def root : Sparse.Item :=
  ⟨⟨3, [], none, .disabled⟩, fun off =>
    if off = loc.2 then some ⟨.initialized, .active⟩ else none⟩

private def cousin (byte : LazyPermission) : Sparse.Item :=
  ⟨⟨4, [3], some ⟨4, .strong⟩, .frozen⟩, fun off =>
    if off = loc.2 then some byte else none⟩

private def retagged (byte : LazyPermission) : Option Sparse.State :=
  let s : Sparse.State :=
    ⟨fun l => if l = loc then some (.integer 7) else none,
      fun b => if b = loc.1 then some [root, cousin byte] else none, [4], 5, 7⟩
  Entry.retag (Entry.initCall s) loc 3 7

private def write (s : Sparse.State) : Option Sparse.Tree :=
  (s.blocks loc.1).bind fun tree => ProtectedWrite.write tree s.calls ⟨loc, 5, 1⟩

-- The old protector stays live on the lazy Disabled cousin throughout retag and write.
private def result := (retagged ⟨.lazy, .disabled⟩).bind write

#guard (retagged ⟨.lazy, .disabled⟩).map (·.calls) == some [7, 4]
#guard result.map (List.map fun i => (i.info.path, i.info.protector, i.entries loc.2)) ==
  some [([3], none, some ⟨.initialized, .active⟩),
    ([3, 5], some ⟨7, .strong⟩, some ⟨.initialized, .active⟩),
    ([3, 4], some ⟨4, .strong⟩, some ⟨.lazy, .disabled⟩)]

-- Frozen survives the implicit retag read. The next write needs the old call to have ended.
private def frozen := retagged ⟨.initialized, .frozen⟩

#guard frozen.isSome
#guard (frozen.bind write).isNone
#guard (frozen.bind fun s => write { s with calls := [7] }).map
    (List.map fun i => (i.info.path, i.info.protector, i.effective loc.2)) ==
  some [([3], none, ⟨.initialized, .active⟩),
    ([3, 5], some ⟨7, .strong⟩, ⟨.initialized, .active⟩),
    ([3, 4], some ⟨4, .strong⟩, ⟨.initialized, .disabled⟩)]

-- The foreign writer disables initialized Frozen, preserves initialized
-- interior-mutable Reserved, and materializes a lazy default at this byte.
private def mixed : Sparse.State :=
  let im : Sparse.Item := ⟨⟨5, [3], none, .reservedIM⟩,
    fun off => if off = loc.2 then some ⟨.initialized, .reservedIM⟩ else none⟩
  let lazyFrozen : Sparse.Item := ⟨⟨6, [3], none, .frozen⟩, fun _ => none⟩
  ⟨fun l => if l = loc then some (.integer 7) else none,
    fun b => if b = loc.1 then some [root, cousin ⟨.initialized, .frozen⟩, im, lazyFrozen] else none,
    [], 7, 7⟩

private def mixedRetagged := Entry.retag (Entry.initCall mixed) loc 3 7

private def mixedWrite : Option Sparse.Tree :=
  mixedRetagged.bind fun s =>
    (s.blocks loc.1).bind fun tree => ProtectedWrite.write tree s.calls ⟨loc, 7, 1⟩

#guard mixedRetagged.map (·.calls) == some [7]
#guard mixedWrite.map (List.map fun i => (i.info.path, i.info.protector, i.entries loc.2)) ==
  some [([3], none, some ⟨.initialized, .active⟩),
    ([3, 7], some ⟨7, .strong⟩, some ⟨.initialized, .active⟩),
    ([3, 4], some ⟨4, .strong⟩, some ⟨.initialized, .disabled⟩),
    ([3, 5], none, some ⟨.initialized, .reservedIM⟩),
    ([3, 6], none, some ⟨.lazy, .disabled⟩)]
#guard mixedWrite.map (List.map fun i => i.entries (-1)) == some [none, none, none, none, none]

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases
