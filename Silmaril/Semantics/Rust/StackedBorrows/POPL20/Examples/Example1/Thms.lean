module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Examples.Example1.Defs
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Thms
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example1.Body

public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20.Example1

/-- Frozen [`ex1_sim_fun`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/opt/ex1.v#L51-139).
The unoptimized body simulates the optimized body in all ambient function
tables related by `SimLocalFunsLookup`. -/
theorem ex1_sim_fun : SimModFun ex1_unopt ex1_opt :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.Example1.ex1_sim_fun

/-- Frozen [`ex1`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/opt/ex1.v#L142-166).
The caller program supplies a nullary `main` and well-formed code.
Classical adequacy supplies the frozen stuckness-decidability premise. -/
theorem ex1 {prog : FunctionEnv} (wf : ProgramWf prog) {obs : Observation}
    (behavior : BehavesProgram (prog.insert "ex1" ex1_opt) obs) :
    BehavesProgram (prog.insert "ex1" ex1_unopt) obs :=
  behavesProgram_insert_of_sim_mod_fun (fnS := ex1_unopt) (fnT := ex1_opt) wf (by decide) rfl ex1_sim_fun behavior

end Silmaril.Semantics.Rust.StackedBorrows.POPL20.Example1
