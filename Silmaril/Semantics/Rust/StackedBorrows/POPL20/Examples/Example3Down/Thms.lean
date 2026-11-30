module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Examples.Example3Down.Defs
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Thms
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example3Down.Body

public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20.Example3Down

/-- Frozen [`ex3_down_1_sim_fun`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/opt/ex3_down.v#L57-165).
The target moves the store of 42 after the call. -/
theorem ex3_down_1_sim_fun : SimModFun ex3_down_unopt ex3_down_opt_1 :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.Example3Down.ex3_down_1_sim_fun

/-- Frozen [`ex3_down_2_sim_fun`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/opt/ex3_down.v#L188-285).
The target deletes the store of 42 and retains the post-call store of 13. -/
theorem ex3_down_2_sim_fun : SimModFun ex3_down_unopt ex3_down_opt_2 :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.Example3Down.ex3_down_2_sim_fun

/-- Frozen [`ex3_down_1`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/opt/ex3_down.v#L169-185).
Classical adequacy supplies stuckness decidability. -/
theorem ex3_down_1 {prog : FunctionEnv} (wf : ProgramWf prog) {obs : Observation}
    (behavior : BehavesProgram (prog.insert "ex3_down" ex3_down_opt_1) obs) :
    BehavesProgram (prog.insert "ex3_down" ex3_down_unopt) obs :=
  behavesProgram_insert_of_sim_mod_fun (fnS := ex3_down_unopt) (fnT := ex3_down_opt_1) wf (by decide) rfl
    ex3_down_1_sim_fun behavior

/-- Frozen [`ex3_down_2`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/opt/ex3_down.v#L289-305).
Classical adequacy supplies stuckness decidability. -/
theorem ex3_down_2 {prog : FunctionEnv} (wf : ProgramWf prog) {obs : Observation}
    (behavior : BehavesProgram (prog.insert "ex3_down" ex3_down_opt_2) obs) :
    BehavesProgram (prog.insert "ex3_down" ex3_down_unopt) obs :=
  behavesProgram_insert_of_sim_mod_fun (fnS := ex3_down_unopt) (fnT := ex3_down_opt_2) wf (by decide) rfl
    ex3_down_2_sim_fun behavior

end Silmaril.Semantics.Rust.StackedBorrows.POPL20.Example3Down
