module

public import Silmaril.Servers.Redis.Data.AdmissibleHistory.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Data.TypedExec

abbrev Request := AdmissibleHistory.Request

/-- The standalone scheduling boundary. An EXEC carries the FIFO from a clean queue
whose decoded commands have already been admitted. -/
inductive Action where
  | command (request : Request)
  | exec (fifo : List Request)
  deriving DecidableEq, Repr

/-- EXEC returns one typed response per slot, including handler errors and nested arrays. -/
inductive ActionReply where
  | command (reply : Response)
  | exec (replies : List Response)

/-- Pair the queued requests with the recorded replies in order. IDs are indices local to
this EXEC. The handler below checks lengths so every request and reply is represented. -/
def batchLog (fifo : List Request) (replies : List Response) : List (State.Op Request Response) :=
  (fifo.zip replies).mapIdx fun index (request, reply) => ⟨index, request, reply⟩

/-- A singleton handler or a clean EXEC, on the same logical store. The EXEC takes the store
at dispatch and publishes the entire reply list and final store in one outer transition. -/
def atomic (limits : Limits) : State.Atomic Store Action ActionReply :=
  fun initial action reply final =>
    match action, reply with
    | .command request, .command reply => AdmissibleHistory.atomic limits initial request reply final
    | .exec fifo, .exec replies =>
      fifo.length = replies.length ∧
        State.Legal (AdmissibleHistory.atomic limits) initial (batchLog fifo replies) final
    | _, _ => False

end Silmaril.Servers.Redis.Data.TypedExec

end
