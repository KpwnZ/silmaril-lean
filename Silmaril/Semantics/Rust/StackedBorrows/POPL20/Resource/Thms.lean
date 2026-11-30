module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Resource.Defs
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Resource

public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

open Iris Iris.Algebra Iris.ORA Iris.Std.PartialMap

/-- Frozen `arel_eq`. -/
theorem scalarRel_eq {r : Res} {ss st : Scalar} (rel : ScalarRel r ss st) : ss = st :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.Res.scalarRel_eq rel

/-- Frozen [`rrel_eq`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/instance.v#L99-106). -/
theorem resultRel_eq {r : Res} {rs rt : Result} (rel : ResultRel r rs rt) : rs = rt :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.Res.resultRel_eq rel

/-- The empty-world calculation of frozen [`wsat_init_state`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/invariant.v#L122-140). -/
theorem wsat_initial : Wsat initial State.initial State.initial :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.Res.wsat_initial

/-- A compatible frame preserves the exclusive call entry. -/
theorem call_lookup_op_left {r frame : Res} {call : CallId} {protection : TagLocations}
    (valid : ✓ (r • frame)) (lookup : get? r.2 call = some (.excl (DiscreteO.mk protection))) :
    get? (r • frame).2 call = some (.excl (DiscreteO.mk protection)) :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.Res.call_lookup_op_left valid lookup

/-- The outer postcondition of [`sim_prog_sim_classical`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/program.v#L32-41)
after the call to `main` restores the initial call stack. -/
theorem initial_return {r : Res} {vs vt : Value} {tgt : State}
    (valid : ✓ (initial • r)) (ret : ValueRel r vs vt) (calls : tgt.calls = [0]) :
    (∃ call, tgt.calls = call :: [] ∧ EndCallSat (initial • r) call) ∧
      ResultRel (initial • r) (.value vs) (.value vt) :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.Res.initial_return valid ret calls

/-- The fresh exclusive call allocation in frozen [`sim_body_init_call`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/refl_mem_step.v#L2004-2015). -/
theorem initCall_localUpdate {r : Res} {src tgt : State} (world : Wsat r src tgt) :
    (r, (unit : Res)) ~l~> (r • callToken tgt.nextCall ∅, callToken tgt.nextCall ∅) :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.Res.initCall_localUpdate world

/-- Synchronized call entry reestablishes the world with a fresh empty call token.
Here `r` may already include the ambient frame. -/
theorem wsat_initCall {r : Res} {src tgt : State} (world : Wsat r src tgt) :
    Wsat (r • callToken tgt.nextCall ∅) src.initCall.2 tgt.initCall.2 :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.Res.wsat_initCall world

end Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res
