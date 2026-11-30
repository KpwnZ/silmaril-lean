module

import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Resource.Thms

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

open Iris Iris.ORA Iris.Std.PartialMap
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

private theorem initialCall_lookup :
    get? Res.initial.2 0 = some (.excl (DiscreteO.mk (∅ : Res.TagLocations))) :=
  Iris.Std.LawfulPartialMap.get?_singleton_eq rfl

-- The initial call cannot also be owned by the callee.
example : ¬ ✓ (Res.initial • Res.initial) := by
  intro valid
  have slot := _root_.Heap.valid_get? (i := 0) valid.2
  change ✓ (get? (Res.initial.2 • Res.initial.2) 0) at slot
  rw [_root_.Heap.get?_op, initialCall_lookup] at slot
  exact Option.not_valid_some_exclN_op_left (n := 0) slot.validN

-- The first InitCall extends the same world with the distinct call-1 token.
example :
    Res.Wsat (Res.initial • Res.callToken 1 ∅) State.initial.initCall.2 State.initial.initCall.2 :=
  Res.wsat_initCall Res.wsat_initial

-- A disabled item ends the shared-read-only prefix.
example : Res.activeSRO [⟨.sharedRO, .tagged 1, none⟩, ⟨.disabled, .untagged, none⟩,
    ⟨.sharedRO, .tagged 2, none⟩] = [1] := rfl

end Silmaril.Semantics.Rust.StackedBorrows.POPL20
