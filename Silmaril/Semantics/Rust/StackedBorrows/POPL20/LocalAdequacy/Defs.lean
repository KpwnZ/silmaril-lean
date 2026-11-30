module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.LocalSimulation.Defs

/-!
# POPL 2020 local adequacy

The suspended frames and filled configurations follow frozen
[`sim_local_frames` and `sim_local_conf`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/local_adequacy.v#L22-80).
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

open Iris Iris.ORA
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

structure LocalFrame where
  resource : Res
  calls : ActiveCalls
  srcContext : Context
  tgtContext : Context

/-- A suspended caller resumes in its own contexts when its callee returns
related values and restores the caller's active call stack. -/
inductive SimLocalFrames (fs ft : FunctionEnv) :
    Res → ActiveCalls → Context → Context → List LocalFrame → Prop where
  | nil (ambient : Res) : SimLocalFrames fs ft ambient [] [] [] []
  | cons {ambient calls ks kt stack} (frame : LocalFrame)
      (outer : SimLocalFrames fs ft ambient calls ks kt stack)
      (resume : ∀ r vs vt src tgt, Res.ValueRel r vs vt →
        Res.Wsat (ambient • (frame.resource • r)) src tgt →
        tgt.calls = frame.calls →
        ∃ idx, LocalBody fs ft (FunctionPost calls) (frame.resource • r) idx
          (frame.srcContext.plug (.value vs), src) (frame.tgtContext.plug (.value vt), tgt)) :
      SimLocalFrames fs ft (ambient • frame.resource) frame.calls
        (.endCall :: frame.srcContext ++ ks) (.endCall :: frame.tgtContext ++ kt) (frame :: stack)

/-- The active body is filled into the paired suspended contexts. Its world
combines the stack's resource with the active body's resource. -/
inductive SimLocalConf (fs ft : FunctionEnv) : Nat → ThreadConfig → ThreadConfig → Prop where
  | intro {ambient calls ks kt stack r idx} {src tgt : ThreadConfig}
      (frames : SimLocalFrames fs ft ambient calls ks kt stack)
      (body : LocalBody fs ft (FunctionPost calls) r idx src tgt)
      (world : Res.Wsat (ambient • r) src.2 tgt.2) :
      SimLocalConf fs ft idx (ks.plug src.1, src.2) (kt.plug tgt.1, tgt.2)

/-- The world-satisfaction obligation of synchronized `EndCall` in the frozen
[`sim_body_end_call`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/refl_mem_step.v#L2063-2160).
The two states pop the same call and the active resource erases its empty
exclusive token under the ambient frame. -/
def EndCallWorldUpdate : Prop :=
  ∀ (ambient r : Res) (src tgt : State) (call : CallId) (callerCalls : ActiveCalls),
    Res.Wsat (ambient • r) src tgt → Res.EndCallSat r call →
    tgt.calls = call :: callerCalls →
    Res.Wsat (ambient • (r.1, r.2.erase call)) { src with calls := callerCalls }
      { tgt with calls := callerCalls }

end Silmaril.Semantics.Rust.StackedBorrows.POPL20
