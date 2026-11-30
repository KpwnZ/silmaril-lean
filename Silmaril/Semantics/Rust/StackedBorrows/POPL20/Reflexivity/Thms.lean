module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Defs
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.LocalAdequacy.Thms
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Program

public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

/-- Frozen [`sim_mod_fun_refl`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/refl.v#L332-345).
The two ambient environments need only relate source lookups by arity. -/
theorem sim_mod_fun_refl {fn : FunctionDef} (wf : fn.body.CodeWf) : SimModFun fn fn :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.sim_mod_fun_refl wf

/-- Frozen [`sim_mod_funs_refl`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/refl.v#L349-358). -/
theorem sim_mod_funs_refl {prog : FunctionEnv} (wf : ProgramWf prog) : SimModFuns prog prog :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.sim_mod_funs_refl wf

/-- Instantiate the modular proofs in the two environments they describe. -/
theorem sim_mod_funs_local {fs ft : FunctionEnv} (sim : SimModFuns fs ft) :
    SimLocalFuns fs ft :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.sim_mod_funs_local sim

theorem sim_local_funs_refl {prog : FunctionEnv} (wf : ProgramWf prog) : SimLocalFuns prog prog :=
  sim_mod_funs_local (sim_mod_funs_refl wf)

theorem sim_mod_funs_insert {fs ft : FunctionEnv} {name : String} {fnS fnT : FunctionDef}
    (arity : fnS.binders.length = fnT.binders.length) (body : SimModFun fnS fnT)
    (sim : SimModFuns fs ft) : SimModFuns (fs.insert name fnS) (ft.insert name fnT) :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.sim_mod_funs_insert arity body sim

/-- Apply local-to-global adequacy to the reflexive local function simulation. -/
theorem behavesProgram_refl {prog : FunctionEnv} (wf : ProgramWf prog) {obs : Observation}
    (behavior : BehavesProgram prog obs) : BehavesProgram prog obs :=
  sim_prog_sim_classical wf.1 (sim_local_funs_refl wf) behavior

/-- The program argument common to the frozen optimization examples. A modular
proof for the replacement is sufficient in every well-formed caller program.
See [`ex1`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/opt/ex1.v#L142-166),
[`ex2`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/opt/ex2.v#L127-143),
and [`ex3_1` and `ex3_2`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/opt/ex3.v#L168-315). -/
theorem behavesProgram_insert_of_sim_mod_fun {prog : FunctionEnv} {name : String} {fnS fnT : FunctionDef}
    (wf : ProgramWf prog) (nonmain : name ≠ "main")
    (arity : fnS.binders.length = fnT.binders.length) (body : SimModFun fnS fnT)
    {obs : Observation} (behavior : BehavesProgram (prog.insert name fnT) obs) :
    BehavesProgram (prog.insert name fnS) obs :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.behavesProgram_insert_of_sim_mod_fun
    wf nonmain arity body behavior

end Silmaril.Semantics.Rust.StackedBorrows.POPL20
