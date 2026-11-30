module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Simulation.Defs
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Simulation

public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

/-- Frozen [`classically_stuck_decidable`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/global_adequacy.v#L40-48). -/
theorem stuckDecidable_of_excludedMiddle (em : ∀ p : Prop, p ∨ ¬ p) (fs : FunctionEnv) :
    StuckDecidable fs :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.stuckDecidable_of_excludedMiddle em fs

/-- Frozen [`adequacy_never_stuck`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/global_adequacy.v#L50-108).
The stutter index forces source progress when transferring infinite behavior. -/
theorem adequacyNeverStuck {fs ft : FunctionEnv} {idx : Nat} {src tgt : ThreadConfig}
    (sim : GlobalSim fs ft idx src tgt) (srcWf : src.2.Wf) (tgtWf : tgt.2.Wf)
    (safe : NeverStuck fs src) {obs : Observation} (behavior : Behaves ft tgt obs) :
    Behaves fs src obs :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.adequacyNeverStuck sim srcWf tgtWf safe behavior

/-- Frozen [`adequacy_classical`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/global_adequacy.v#L110-126).
A reachable stuck source configuration admits every observation. -/
theorem adequacyClassical {fs ft : FunctionEnv} {idx : Nat} {src tgt : ThreadConfig}
    (decideStuck : StuckDecidable fs) (sim : GlobalSim fs ft idx src tgt)
    (srcWf : src.2.Wf) (tgtWf : tgt.2.Wf) {obs : Observation}
    (behavior : Behaves ft tgt obs) : Behaves fs src obs :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.adequacyClassical decideStuck sim srcWf tgtWf behavior

/-- The behavior inclusion of the frozen
[`sim_prog_sim_classical`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/program.v#L8-25),
given its intermediate global simulation at the two initial configurations.

Establishing that hypothesis from the local function simulations is the job of
[`sim_local_conf_sim`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/local_adequacy.v#L82-87)
and the initial main-call construction in `program.v`.
The context inversion used at returns and calls is available as
`ThreadStep.fill_step_inv_2` in `ContextDecomposition.Thms`.
The [local-to-global proof](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/local_adequacy.v#L82-232)
also needs resource-indexed body and function simulation, world satisfaction,
related results, and the call-stack continuations. -/
theorem behavesProgram_of_globalSim {fs ft : FunctionEnv} {idx : Nat}
    (sim : GlobalSim fs ft idx ThreadConfig.initial ThreadConfig.initial)
    {obs : Observation} (behavior : BehavesProgram ft obs) : BehavesProgram fs obs :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.behavesProgram_of_globalSim sim behavior

end Silmaril.Semantics.Rust.StackedBorrows.POPL20
