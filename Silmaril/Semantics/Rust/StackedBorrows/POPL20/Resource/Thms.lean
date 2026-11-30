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

/-- A frame compatible with the exiting call's exclusive entry has no entry at that ID. -/
theorem endCall_frame_lookup {frame r : Res} {call : CallId}
    (valid : ✓ (frame • r)) (token : EndCallSat r call) : get? frame.2 call = none :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.Res.endCall_frame_lookup valid token

/-- Deleting from the callee alone deletes exactly the same entry in the composed resource. -/
theorem eraseCall_op {frame r : Res} {call : CallId} (absent : get? frame.2 call = none) :
    eraseCall (frame • r) call = frame • eraseCall r call :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.Res.eraseCall_op absent

/-- The exclusive deletion in frozen [`sim_body_end_call`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/refl_mem_step.v#L2115-2135). -/
theorem endCall_localUpdate {frame r : Res} {call : CallId}
    (valid : ✓ (frame • r)) (token : EndCallSat r call) :
    (frame • r, r) ~l~> (frame • eraseCall r call, eraseCall r call) :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.Res.endCall_localUpdate valid token

theorem valueRel_eraseCall {r : Res} {call : CallId} {vs vt : Value} (rel : ValueRel r vs vt) :
    ValueRel (eraseCall r call) vs vt :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.Res.valueRel_eraseCall rel

/-- World preservation after paired lifecycle pops, as in frozen
[`sim_body_end_call`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/refl_mem_step.v#L2124-2156).
The empty token cannot witness privacy for any live heap location. -/
theorem wsat_endCall {frame r : Res} {src tgt src' tgt' : State} {call : CallId} {vs vt : Value}
    (world : Wsat (frame • r) src tgt) (token : EndCallSat r call)
    (source : LifecycleStep src (.endCall call vs) src')
    (target : LifecycleStep tgt (.endCall call vt) tgt') :
    Wsat (frame • eraseCall r call) src' tgt' :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.Res.wsat_endCall world token source target

end Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res
