module

public import Silmaril.Semantics.Rust.StackedBorrows.Defs
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.Write

public section

namespace Silmaril.Semantics.Rust.StackedBorrows

/-- The topmost occurrence of the write tag grants the access. As in Figure 3 of
the POPL paper, a `Unique` write removes precisely the items above it. -/
theorem step_write_of_split (state : State) (tag : Tag) (value : Int) (above below : List Tag)
    (stack_eq : state.stack = above ++ tag :: below) (topmost : tag ∉ above) :
    step state (.write tag value) = .ok (.wrote, { state with stack := tag :: below, value := value }) := by
  simp [step, Action.tag, stack_eq,
    Proofs.Semantics.Rust.StackedBorrows.writeStack_of_split tag above below topmost]

/-- A write with no granting item faults. In particular, an earlier write may have
removed the tag even though it is still in scope for the trace. -/
theorem step_write_of_not_mem (state : State) (tag : Tag) (value : Int) (absent : tag ∉ state.stack) :
    step state (.write tag value) = .error (.noGrantingItem tag) := by
  simp [step, Action.tag,
    Proofs.Semantics.Rust.StackedBorrows.writeStack_of_not_mem tag state.stack absent]

end Silmaril.Semantics.Rust.StackedBorrows
