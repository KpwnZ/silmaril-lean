module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.LocalAdequacy.Defs
public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Simulation.Thms
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.LocalAdequacy.Lifting
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.LocalAdequacy.Program

public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

/-- Frozen [`sim_local_conf_sim`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/local_adequacy.v#L82-232).
The return premise supplies world satisfaction after the paired call exit.
The lifting proves source progress on call and return and preserves the
strict index decrease on a source stutter. -/
theorem sim_local_conf_sim {fs ft : FunctionEnv} {idx : Nat} {src tgt : ThreadConfig}
    (update : EndCallWorldUpdate) (funs : SimLocalFuns fs ft)
    (sim : SimLocalConf fs ft idx src tgt) : GlobalSim fs ft idx src tgt :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.LocalAdequacy.sim_local_conf_sim update funs sim

/-- The initial configuration and the outer return continuation from frozen
[`program.v`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/program.v#L24-43). -/
theorem localMain_conf {fs ft : FunctionEnv} (main : HasMain fs) (funs : SimLocalFuns fs ft) :
    SimLocalConf fs ft 1 ThreadConfig.initial ThreadConfig.initial :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.LocalAdequacy.localMain_conf main funs

/-- Classical program adequacy under the synchronized call-exit world update,
following frozen [`sim_prog_sim_classical`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/program.v#L8-43). -/
theorem sim_prog_sim_classical {fs ft : FunctionEnv}
    (update : EndCallWorldUpdate) (main : HasMain fs) (funs : SimLocalFuns fs ft)
    {obs : Observation} (behavior : BehavesProgram ft obs) : BehavesProgram fs obs :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.LocalAdequacy.sim_prog_sim_classical
    update main funs behavior

end Silmaril.Semantics.Rust.StackedBorrows.POPL20
