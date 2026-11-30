module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Behavior.Defs

/-! # Resource-free global simulation for POPL20 -/

@[expose] public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

/-- Frozen [`stuck_decidable_1`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/global_adequacy.v#L32-38). -/
def StuckDecidable (fns : FunctionEnv) : Prop :=
  ∀ start, NeverStuck fns start ∨ ∃ stop, ThreadStep.RTC fns start stop ∧ Stuck fns stop

/-- The greatest fixed point of the frozen
[`sim_base` and `_sim`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/global.v#L16-69).
Arguments run from source to target. Under source safety and state well-formedness
on both sides, the target must be terminal or reducible, target results must
match exactly, and each target step requires source progress or a strictly
smaller index at the same source configuration. -/
coinductive GlobalSim (fs ft : FunctionEnv) : Nat → ThreadConfig → ThreadConfig → Prop where
  | intro {idx src tgt} (clauses :
      NeverStuck fs src → src.2.Wf → tgt.2.Wf →
        (Terminal tgt ∨ Reducible ft tgt) ∧
        (Terminal tgt → ∃ src', ThreadStep.RTC fs src src' ∧ Terminal src' ∧
          ∀ result, Returns tgt result → Returns src' result) ∧
        (∀ tgt', ThreadStep ft tgt tgt' → ∃ idx' src',
          (ThreadStep.TC fs src src' ∨ (idx' < idx ∧ src = src')) ∧
          GlobalSim fs ft idx' src' tgt')) :
      GlobalSim fs ft idx src tgt

end Silmaril.Semantics.Rust.StackedBorrows.POPL20
