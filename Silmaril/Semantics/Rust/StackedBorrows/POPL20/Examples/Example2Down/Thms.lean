module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Examples.Example2Down.Defs
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Thms
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example2Down.Body

public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20.Example2Down

/-- Frozen [`ex2_down_sim_fun`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/opt/ex2_down.v#L45-161).
The body that reads before the call simulates the body that reads after it. -/
theorem ex2_down_sim_fun : SimModFun ex2_down_unopt ex2_down_opt :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.Example2Down.ex2_down_sim_fun

/-- Frozen [`ex2_down`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/opt/ex2_down.v#L164-180).
The base program supplies a nullary `main` and well-formed code.
Classical adequacy supplies the frozen stuckness-decidability premise. -/
theorem ex2_down {prog : FunctionEnv} (wf : ProgramWf prog) {obs : Observation}
    (behavior : BehavesProgram (prog.insert "ex2_down" ex2_down_opt) obs) :
    BehavesProgram (prog.insert "ex2_down" ex2_down_unopt) obs :=
  behavesProgram_insert_of_sim_mod_fun (fnS := ex2_down_unopt) (fnT := ex2_down_opt) wf (by decide) rfl
    ex2_down_sim_fun behavior

end Silmaril.Semantics.Rust.StackedBorrows.POPL20.Example2Down
