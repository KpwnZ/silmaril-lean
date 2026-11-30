module

import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix.Thms
meta import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd.Defs

namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18

open ProtectorEnd

private def activeEntry (off : Int) : Option LazyPermission :=
  if off = -2 then some ⟨.initialized, .active⟩ else none

private def fixtureTree : Sparse.Tree :=
  [⟨⟨0, [], none, .disabled⟩, activeEntry⟩,
   ⟨⟨1, [0], some ⟨7, .strong⟩, .reserved false⟩, activeEntry⟩,
   ⟨⟨2, [0], none, .reserved false⟩, fun _ => none⟩,
   ⟨⟨3, [0, 1], none, .reserved false⟩, fun _ => none⟩]

private def initial : Sparse.State where
  heap := fun loc => if loc = (1, -2) then some (.integer 0) else none
  blocks := fun b => if b = 1 then some fixtureTree else none
  calls := [7, 8]
  nextTag := 4
  nextCall := 9

private def plan : EndPlan := ⟨[1], fun _ => [-2]⟩

private theorem covers : plan.Covers initial.blocks 7 := by
  intro b tree lookup off scheduled
  by_cases block : b = 1
  · subst b
    have same : fixtureTree = tree := Option.some.inj lookup
    subst tree
    by_cases offset : off = -2
    · simp [plan, offset]
    · simp [fixtureTree, Tree.protectorEndAccesses, Sparse.Item.project, Sparse.Item.effective,
        activeEntry, offset] at scheduled
  · simp [initial, block] at lookup

private def final : Sparse.State :=
  { initial with
    blocks := (accessAll initial.blocks initial.calls 7 plan).getD initial.blocks
    calls := [8] }

#guard (accessAll initial.blocks initial.calls 7 plan).isSome

-- A successful fold composes with the expression step under the pending let.
example (run : accessAll initial.blocks initial.calls 7 plan = some final.blocks) :
    Step initial (exit 7) (.inl afterExit) final :=
  step_exit_iff.mpr ⟨rfl, plan, final.blocks, by decide, covers, run, rfl⟩

-- The cousin becomes literally Disabled. The child keeps its permission and its
-- entry is materialized. The other signed offset still has no explicit entries.
#guard (final.blocks 1).map (List.map fun item => item.entries (-2)) = some
    [some ⟨.initialized, .active⟩, some ⟨.initialized, .active⟩,
     some ⟨.lazy, .disabled⟩, some ⟨.lazy, .reserved false⟩]

#guard (final.blocks 1).map (List.map fun item => item.entries (-1)) =
    some [none, none, none, none]

example : Step final afterExit (.inr (.val [])) final := after_exit_step final

-- The same concrete relation executes the protector update and consumes poison.
example (run : accessAll initial.blocks initial.calls 7 plan = some final.blocks) :
    Concurrent.LocalSteps SuffixStep 2 (.inl (exit 7)) initial (.inr (.val [])) final :=
  .cons (suffix_step_exit_iff.mpr (step_exit_iff.mpr ⟨rfl, plan, final.blocks, by decide, covers, run, rfl⟩))
    (.cons (step_to_suffix (after_exit_step final)) .refl)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
