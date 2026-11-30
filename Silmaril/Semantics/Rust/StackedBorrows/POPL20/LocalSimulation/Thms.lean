module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.LocalSimulation.Defs
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.LocalSimulation

public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

open Iris Iris.ORA
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

/-- Frozen [`sim_prog_sim_classical`, lines 16–22](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/program.v#L16-22).
Both entry calls reduce to the nullary bodies. The callee starts with the unit
resource, and the outer frame owns the initial call token. -/
theorem localMain_entry {fs ft : FunctionEnv} (main : HasMain fs) (funs : SimLocalFuns fs ft) :
    ∃ es et idx,
      ThreadStep fs ThreadConfig.initial (.endCall (.initCall es), State.initial) ∧
      ThreadStep ft ThreadConfig.initial (.endCall (.initCall et), State.initial) ∧
      LocalBody fs ft (FunctionPost [0]) unit idx (.initCall es, State.initial)
        (.initCall et, State.initial) ∧
      Res.Wsat (Op.op Res.initial unit) State.initial State.initial :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.localMain_entry main funs

end Silmaril.Semantics.Rust.StackedBorrows.POPL20
