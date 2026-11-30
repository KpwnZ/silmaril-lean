module

public import Silmaril.Servers.Redis.Data.TypedExec.Defs
public import Silmaril.Servers.Redis.Data.AdmissibleHistory.Thms
import Silmaril.Proofs.Servers.Redis.Data.TypedExec.Basic

public section

namespace Silmaril.Servers.Redis.Data.TypedExec

/-- Observed slots recover the entire FIFO and the entire reply list in their original order. -/
theorem batchLog_exact {Req Resp : Type} {fifo : List Req} {replies : List Resp}
    (slots : fifo.length = replies.length) :
    (batchLog fifo replies).map State.Op.req = fifo ∧
      (batchLog fifo replies).map State.Op.resp = replies :=
  Proofs.Servers.Redis.Data.TypedExec.batchLog_exact slots

/-- Every handler error leaves the store at its slot intact. A legal batch threads that store
to the next slot, retaining writes from earlier slots and continuing with later ones. -/
theorem error_preserves_store {limits : Limits} {initial next : Store}
    {request : Request} {reason : Error}
    (h : AdmissibleHistory.atomic limits initial request (.error reason) next) :
    next = initial :=
  Proofs.Servers.Redis.Data.TypedExec.error_preserves_store h

/-- Singleton-only logs have exactly the baseline typed runs, with the same IDs, concrete
replies and ending store. -/
theorem legal_singletons_iff (limits : Limits) (initial final : Store)
    (log : List (State.Op Request Response)) :
    State.Legal (atomic limits) initial (log.map (State.Op.map .command .command)) final ↔
      State.Legal (AdmissibleHistory.atomic limits) initial log final :=
  Proofs.Servers.Redis.Data.TypedExec.legal_singletons_iff limits initial final log

theorem legal_execWith_iff {Req Resp : Type} (step : State.Atomic Store Req Resp)
    (initial final : Store) (front back : List (State.Op (Action Req) (ActionReply Resp))) (id : Nat)
    (fifo : List Req) (replies : List Resp) :
    State.Legal (atomicWith step) initial (front ++ ⟨id, .exec fifo, .exec replies⟩ :: back) final ↔
      ∃ before after, State.Legal (atomicWith step) initial front before ∧
        fifo.length = replies.length ∧ State.Legal step before (batchLog fifo replies) after ∧
        State.Legal (atomicWith step) after back final :=
  Proofs.Servers.Redis.Data.TypedExec.legal_execWith_iff step initial final front back id fifo replies

/-- A designated EXEC occupies one outer position. Its entire typed segment runs from the
prefix's ending store to the suffix's starting store. -/
theorem legal_exec_iff (limits : Limits) (initial final : Store)
    (front back : List (State.Op Action ActionReply)) (id : Nat)
    (fifo : List Request) (replies : List Response) :
    State.Legal (atomic limits) initial (front ++ ⟨id, .exec fifo, .exec replies⟩ :: back) final ↔
      ∃ before after, State.Legal (atomic limits) initial front before ∧
        fifo.length = replies.length ∧
        State.Legal (AdmissibleHistory.atomic limits) before (batchLog fifo replies) after ∧
        State.Legal (atomic limits) after back final :=
  legal_execWith_iff (AdmissibleHistory.atomic limits) initial final front back id fifo replies

/-- A replay of completed outer calls expands the observed EXEC into contiguous typed handler
steps with the exact FIFO and replies, while preserving the replay's final store. -/
theorem replay_exec {limits : Limits} {initial final : Store}
    {history : AdmissibleHistory.Completed Action ActionReply} {choices : List Nat}
    {front back : List (State.Op Action ActionReply)} {id : Nat}
    {fifo : List Request} {replies : List Response}
    (h : AdmissibleHistory.replay (atomic limits) initial (history, choices)
      (front ++ ⟨id, .exec fifo, .exec replies⟩ :: back, final)) :
    ∃ before after, State.Legal (atomic limits) initial front before ∧
      (batchLog fifo replies).map State.Op.req = fifo ∧
      (batchLog fifo replies).map State.Op.resp = replies ∧
      State.Legal (AdmissibleHistory.atomic limits) before (batchLog fifo replies) after ∧
      State.Legal (atomic limits) after back final :=
  Proofs.Servers.Redis.Data.TypedExec.replay_exec h

end Silmaril.Servers.Redis.Data.TypedExec
