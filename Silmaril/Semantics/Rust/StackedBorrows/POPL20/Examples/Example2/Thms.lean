module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Examples.Example2.Defs
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Thms
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example2.Body

public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20.Example2

/-- Frozen [`ex2_sim_body`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/opt/ex2.v#L43-125).
The body that reads after the call simulates the body that reads before it. -/
theorem ex2_sim_body : SimModFun ex2_unopt ex2_opt :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.Example2.ex2_sim_body

/-- Frozen [`ex2`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/opt/ex2.v#L127-145).
The base program supplies a nullary `main` and well-formed code.
Classical adequacy supplies the frozen stuckness-decidability premise. -/
theorem ex2 {prog : FunctionEnv} (wf : ProgramWf prog) {obs : Observation}
    (behavior : BehavesProgram (prog.insert "ex2" ex2_opt) obs) :
    BehavesProgram (prog.insert "ex2" ex2_unopt) obs :=
  behavesProgram_insert_of_sim_mod_fun (fnS := ex2_unopt) (fnT := ex2_opt) wf (by decide) rfl
    ex2_sim_body behavior

end Silmaril.Semantics.Rust.StackedBorrows.POPL20.Example2
