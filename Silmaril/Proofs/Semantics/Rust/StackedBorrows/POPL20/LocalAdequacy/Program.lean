module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.LocalAdequacy.Defs
public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Simulation.Defs
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.ContextDecomposition.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.LocalSimulation.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Resource.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Simulation.Thms
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.LocalAdequacy.Lifting

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.LocalAdequacy

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Iris Iris.ORA Iris.Algebra
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

private theorem main_return_body {fs ft : FunctionEnv} {r : Res} {vs vt : Value} {src tgt : State}
    (ret : Res.ValueRel r vs vt) (calls : tgt.calls = [0]) :
    LocalBody fs ft (FunctionPost []) (Res.initial • r) 1 (.value vs, src) (.value vt, tgt) := by
  apply LocalBody.intro
  intro _ ambient world
  refine ⟨.inl ⟨.value vt, rfl⟩, ?_, .inl ?_⟩
  · intro rt returned
    change some (.value vt) = some rt at returned
    have eq := Option.some.inj returned
    subst rt
    exact ⟨.value vs, src, _, .refl, world,
      Res.initial_return (valid_op_right _ _ world.valid) ret calls⟩
  · intro nxt step
    have impossible := step.toResult_eq_none
    change some (Result.value vt) = none at impossible
    cases impossible

theorem localMain_conf {fs ft : FunctionEnv} (main : HasMain fs) (funs : SimLocalFuns fs ft) :
    SimLocalConf fs ft 1 ThreadConfig.initial ThreadConfig.initial := by
  obtain ⟨_, _, _, _, stepT, _, _⟩ := localMain_entry main funs
  have body : LocalBody fs ft (FunctionPost []) Res.initial 1
      ThreadConfig.initial ThreadConfig.initial := by
    apply LocalBody.intro
    intro _ ambient world
    refine ⟨.inr ⟨_, stepT⟩, ?_, .inr ?_⟩
    · intro rt returned
      change none = some rt at returned
      cases returned
    · refine ⟨[], [], "main", [], [], State.initial, Res.initial, unit, rfl, .refl, ?_,
        .nil, ?_⟩
      · rwa [unit_right_id]
      · intro r vs vt src tgt ret _ calls
        exact ⟨1, main_return_body ret calls.symm⟩
  have world : Res.Wsat ((unit : Res) • Res.initial) State.initial State.initial := by
    rw [unit_left_id]
    exact Res.wsat_initial
  exact SimLocalConf.intro (.nil unit) body world

theorem sim_prog_sim_classical {fs ft : FunctionEnv}
    (update : EndCallWorldUpdate) (main : HasMain fs) (funs : SimLocalFuns fs ft)
    {obs : Observation} (behavior : BehavesProgram ft obs) : BehavesProgram fs obs :=
  behavesProgram_of_globalSim (sim_local_conf_sim update funs (localMain_conf main funs)) behavior

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.LocalAdequacy
