module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Examples.Example1Down.Defs
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Thms
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example1Down.Body

public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20.Example1Down

/-- Frozen [`ex1_down_sim_fun`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/opt/ex1_down.v#L43-144).
The body that loads before the call simulates the body that loads after it. -/
theorem ex1_down_sim_fun : SimModFun ex1_down_unopt ex1_down_opt :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.Example1Down.ex1_down_sim_fun

/-- Frozen [`ex1_down`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/opt/ex1_down.v#L148-164).
The base program supplies a nullary `main` and well-formed code.
Classical adequacy supplies the frozen stuckness-decidability premise. -/
theorem ex1_down {prog : FunctionEnv} (wf : ProgramWf prog) {obs : Observation}
    (behavior : BehavesProgram (prog.insert "ex1_down" ex1_down_opt) obs) :
    BehavesProgram (prog.insert "ex1_down" ex1_down_unopt) obs :=
  behavesProgram_insert_of_sim_mod_fun (fnS := ex1_down_unopt) (fnT := ex1_down_opt) wf (by decide) rfl
    ex1_down_sim_fun behavior

end Silmaril.Semantics.Rust.StackedBorrows.POPL20.Example1Down
