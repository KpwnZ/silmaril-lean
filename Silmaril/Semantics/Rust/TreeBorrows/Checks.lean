module

import Silmaril.Semantics.Rust.TreeBorrows.Thms
meta import Silmaril.Semantics.Rust.TreeBorrows.Defs

/-! Replay regressions for the PLDI 2025 Figure 1 fragment and §3.2 retags. -/

namespace Silmaril.Semantics.Rust.TreeBorrows

private def initial := State.initial 10

-- A foreign read through the shared sibling preserves the mutable reservation (§2.2).
private def foreignRead : List Action :=
  [.retag Tag.root .mutable, .retag Tag.root .shared, .read [2]]

#guard ((initial.run foreignRead).toOption.bind (fun result => result.1.permission [1])) ==
  some .reserved

#guard ((initial.run (foreignRead ++ [.write [1] 21, .read [1]])).toOption.map
    (fun (state, observations) => (state.permission [1], observations))) ==
  some (some .unique, [.retagged [1], .retagged [2], .read 10, .written, .read 21])

-- The first mutable sibling's write disables the second (§2.2, Example 7).
private def siblingWrite : List Action :=
  [.retag Tag.root .mutable, .retag Tag.root .mutable, .write [1] 13]

#guard ((initial.run siblingWrite).toOption.map (fun (state, _) =>
    (state.permission [1], state.permission [2], state.value))) ==
  some (some .unique, some .disabled, 13)

#guard (match initial.run (siblingWrite ++ [.write [2] 20]) with
  | .error fault => fault == .permissionDenied [2] .disabled
  | .ok _ => false)

-- Writing via a grandchild is local to its parent. Reading via that parent is
-- foreign to the grandchild, which can still read but can no longer write.
private def parentRead : List Action :=
  [.retag Tag.root .mutable, .retag [1] .mutable, .write [1, 2] 42, .read [1], .read [1, 2]]

#guard ((initial.run parentRead).toOption.map (fun (state, observations) =>
    (state.permission [1], state.permission [1, 2], observations))) ==
  some (some .unique, some .frozen, [.retagged [1], .retagged [1, 2], .written, .read 42, .read 42])

#guard (match initial.run (parentRead ++ [.write [1, 2] 43]) with
  | .error fault => fault == .permissionDenied [1, 2] .frozen
  | .ok _ => false)

-- A retag alone reads implicitly and can freeze a unique sibling (§3.2).
private def implicitRead : List Action :=
  [.retag Tag.root .mutable, .write [1] 21, .retag Tag.root .mutable]

#guard ((initial.run implicitRead).toOption.bind (fun result => result.1.permission [1])) ==
  some .frozen

#guard (match initial.run (siblingWrite ++ [.retag [2] .mutable]) with
  | .error fault => fault == .permissionDenied [2] .disabled
  | .ok _ => false)

-- A reserved child can activate only if the write is also allowed by its ancestors.
#guard (match initial.run [.retag Tag.root .shared, .retag [1] .mutable, .write [1, 2] 11] with
  | .error fault => fault == .permissionDenied [1] .frozen
  | .ok _ => false)

#guard (match initial.step (.read [1]) with
  | .error fault => fault == .unknownTag [1]
  | .ok _ => false)

end Silmaril.Semantics.Rust.TreeBorrows
