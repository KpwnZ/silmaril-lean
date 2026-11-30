module

public import Silmaril.Servers.Redis.Data.AdmissibleHistory.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Data.TypedExec

abbrev Request := AdmissibleHistory.Request

/-- The standalone scheduling boundary. An EXEC carries the FIFO from a clean queue
whose decoded commands have already been admitted. -/
inductive Action (Req : Type := Request) where
  | command (request : Req)
  | exec (fifo : List Req)
  deriving DecidableEq, Repr

/-- EXEC returns one typed response per slot, including handler errors and nested arrays. -/
inductive ActionReply (Resp : Type := Response) where
  | command (reply : Resp)
  | exec (replies : List Resp)

/-- Pair the queued requests with the recorded replies in order. IDs are indices local to
this EXEC. The handler below checks lengths so every request and reply is represented. -/
def batchLog {Req Resp : Type} (fifo : List Req) (replies : List Resp) :
    List (State.Op Req Resp) :=
  (fifo.zip replies).mapIdx fun index (request, reply) => ⟨index, request, reply⟩

/-- A singleton handler or a clean EXEC, on the same logical store. The EXEC takes the store
at dispatch and publishes the entire reply list and final store in one outer transition. -/
def atomicWith {Req Resp : Type} (step : State.Atomic Store Req Resp) :
    State.Atomic Store (Action Req) (ActionReply Resp) :=
  fun initial action reply final =>
    match action, reply with
    | .command request, .command reply => step initial request reply final
    | .exec fifo, .exec replies =>
      fifo.length = replies.length ∧ State.Legal step initial (batchLog fifo replies) final
    | _, _ => False

def atomic (limits : Limits) : State.Atomic Store Action ActionReply :=
  atomicWith (AdmissibleHistory.atomic limits)

end Silmaril.Servers.Redis.Data.TypedExec

end
