module

public import Silmaril.Servers.Redis.ClockedTransaction.Overlap.Defs
import Silmaril.Servers.Redis.ClockedSession.Overlap.Thms
import Silmaril.Servers.Redis.ClockedSession.Wire.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.ClockedTransaction.Overlap

open Silmaril.Servers.Redis hiding Reply Observation run
open Silmaril.Servers.Redis.ClockedTransaction hiding Handler toRequest
open Silmaril.Servers.Redis.ClockedTransaction.Overlap.Legacy
open Silmaril.Servers.Redis.Data (Limits)
open Silmaril.Servers.Redis.Lifetime (Millis)

private theorem execute_legacy (limits : Limits) (now : Millis) (s : Session.ServerState Store)
    (client : Nat) (handler : Handler) :
    execute limits (ClockedSession.Overlap.ofSession now s) client (liftHandler handler) =
      let (reply, next) := SessionTransaction.executeWith Silmaril.Servers.Redis.step client s handler
      (liftHandlerReply reply, ClockedSession.Overlap.ofSession now next) := by
  cases handler with
  | handlerError => rfl
  | session command =>
    have eq := ClockedSession.Overlap.command_ofSession limits now s ⟨client, command⟩
    cases step : Session.step s ⟨client, command⟩ with
    | mk reply next =>
      simp only [step] at eq
      simp only [liftHandler, execute, ClockedSession.Wire.execute_session, eq,
        SessionTransaction.executeWith, step, liftHandlerReply]

private theorem batch_legacy (limits : Limits) (position : Position) (now : Millis)
    (s : Session.ServerState Store) (client : Nat) (fifo : List (SessionTransaction.Entry Silmaril.Servers.Redis.Command)) :
    let result := runBatch limits client (ClockedSession.Overlap.ofSession now s)
      (fifo.map (liftOrigin position client))
    (result.1.map ExecutedSlot.reply, result.2) =
      let expected := SessionTransaction.executeQueue Silmaril.Servers.Redis.step client s fifo
      (expected.1.map (fun op => liftHandlerReply op.resp), ClockedSession.Overlap.ofSession now expected.2) := by
  induction fifo generalizing s with
  | nil => rfl
  | cons entry fifo ih =>
    obtain ⟨id, handler⟩ := entry
    cases step : SessionTransaction.executeWith Silmaril.Servers.Redis.step client s handler with
    | mk reply next =>
      have tail := ih next
      cases ran : runBatch limits client (ClockedSession.Overlap.ofSession now next)
        (fifo.map (liftOrigin position client)) with
      | mk slots after =>
        cases legacy : SessionTransaction.executeQueue Silmaril.Servers.Redis.step client next fifo with
        | mk replies final =>
          simp only [ran, legacy, Prod.mk.injEq] at tail
          simp only [List.map_cons, runBatch, liftOrigin, execute_legacy, step, ran,
            SessionTransaction.executeQueue, Silmaril.Servers.Redis.runSchedule, legacy, Prod.mk.injEq]
          exact ⟨congrArg (liftHandlerReply reply :: ·) tail.1, tail.2⟩

local macro "agree_queue " actor:ident : tactic =>
  `(tactic| (funext other; by_cases same : other = $actor <;> simp [same] <;> rfl))

theorem dispatch_legacy (limits : Limits) (position : Position) (now : Millis) (s : Server)
    (call : Call) :
    let result := dispatch limits (liftState position now s) (liftCall position call)
    let expected := s.dispatch call.2.1 (toRequest call.1 call.2.2)
    (result.1, result.2.2) = (liftReply expected.1, liftState position now expected.2) := by
  obtain ⟨id, client, request⟩ := call
  cases request with
  | multi | discard =>
    cases state : s.queues client <;>
      simp [dispatch, dispatchUsing, ClockedTransaction.toRequest, liftCall, liftState, liftAction,
        liftQueue, state, Transaction.Dispatch.stepWith, SessionTransaction.Server.dispatch,
        SessionTransaction.Server.dispatchWith, SessionTransaction.dispatchClientWith,
        toRequest, liftReply] <;> agree_queue client
  | command handler =>
    cases state : s.queues client with
    | idle =>
      cases one : SessionTransaction.executeWith Silmaril.Servers.Redis.step client s.session handler with
      | mk reply next =>
        simp [dispatch, dispatchUsing, ClockedTransaction.toRequest, liftCall, liftState, liftAction,
          liftQueue, state, Transaction.Dispatch.stepWith, SessionTransaction.Server.dispatch,
          SessionTransaction.Server.dispatchWith, SessionTransaction.dispatchClientWith,
          toRequest, Invocation.map, execute_legacy, one, liftReply]
        agree_queue client
    | multi rev dirty =>
      cases dirty <;>
        simp [dispatch, dispatchUsing, ClockedTransaction.toRequest, liftCall, liftState, liftAction,
          liftQueue, state, Transaction.Dispatch.stepWith, SessionTransaction.Server.dispatch,
          SessionTransaction.Server.dispatchWith, SessionTransaction.dispatchClientWith,
          toRequest, Invocation.map, liftReply] <;> agree_queue client
  | exec =>
    cases state : s.queues client with
    | idle =>
      simp [dispatch, dispatchUsing, ClockedTransaction.toRequest, liftCall, liftState, liftAction,
        liftQueue, state, Transaction.Dispatch.stepWith, SessionTransaction.Server.dispatch,
        SessionTransaction.Server.dispatchWith, SessionTransaction.dispatchClientWith,
        toRequest, liftReply]
      agree_queue client
    | multi rev dirty =>
      cases dirty with
      | true =>
        simp [dispatch, dispatchUsing, ClockedTransaction.toRequest, liftCall, liftState, liftAction,
          liftQueue, state, Transaction.Dispatch.stepWith, SessionTransaction.Server.dispatch,
          SessionTransaction.Server.dispatchWith, SessionTransaction.dispatchClientWith,
          toRequest, liftReply]
        agree_queue client
      | false =>
        have batch := batch_legacy limits position now s.session client rev.reverse
        simp only [Prod.mk.injEq] at batch
        simp [dispatch, dispatchUsing, ClockedTransaction.toRequest, liftCall, liftState, liftAction,
          liftQueue, state, Transaction.Dispatch.stepWith, SessionTransaction.Server.dispatch,
          SessionTransaction.Server.dispatchWith, SessionTransaction.dispatchClientWith,
          toRequest, liftReply, ← List.map_reverse, List.map_map, Function.comp_def,
          batch.1, batch.2]
        agree_queue client
  | rejected reason =>
    cases reason with
    | selectWrongArity | echoWrongArity =>
      cases state : s.queues client <;>
        simp [dispatch, dispatchUsing, ClockedTransaction.toRequest, liftCall, liftState, liftAction,
          liftQueue, state, Transaction.Dispatch.stepWith, SessionTransaction.Server.dispatch,
          SessionTransaction.Server.dispatchWith, SessionTransaction.dispatchClientWith,
          toRequest, liftReply, liftRejection, Rejection.aborts, SessionTransaction.Rejection.aborts,
          Transaction.Dispatch.Queue.markDirty] <;> agree_queue client
    | transaction reason =>
      cases reason with
      | unknownCommand | wrongArity =>
        first
        | rename_i name
          cases name <;> cases state : s.queues client <;>
            simp [dispatch, dispatchUsing, ClockedTransaction.toRequest, liftCall, liftState, liftAction,
              liftQueue, state, Transaction.Dispatch.stepWith, SessionTransaction.Server.dispatch,
              SessionTransaction.Server.dispatchWith, SessionTransaction.dispatchClientWith,
              toRequest, liftReply, liftRejection, Rejection.aborts, SessionTransaction.Rejection.aborts,
              Transaction.Rejection.aborts, Transaction.Dispatch.Queue.markDirty] <;> agree_queue client
        | cases state : s.queues client <;>
            simp [dispatch, dispatchUsing, ClockedTransaction.toRequest, liftCall, liftState, liftAction,
              liftQueue, state, Transaction.Dispatch.stepWith, SessionTransaction.Server.dispatch,
              SessionTransaction.Server.dispatchWith, SessionTransaction.dispatchClientWith,
              toRequest, liftReply, liftRejection, Rejection.aborts, SessionTransaction.Rejection.aborts,
              Transaction.Rejection.aborts, Transaction.Dispatch.Queue.markDirty] <;> agree_queue client


theorem run_legacy (limits : Limits) (position : Position) (now : Millis) (s : Server)
    (calls : List Call) :
    ∃ log final, run limits (liftState position now s) (tape position calls) = some (log, final) ∧
      let expected := s.run (schedule calls)
      observedReplies log = expected.1.map (fun op => (op.id, op.req.1, some (liftReply op.resp))) ∧
        final = liftState position now expected.2 := by
  induction calls generalizing s with
  | nil => exact ⟨[], liftState position now s, rfl, rfl, rfl⟩
  | cons call calls ih =>
    have agrees := dispatch_legacy limits position now s call
    cases got : dispatch limits (liftState position now s) (liftCall position call) with
    | mk reply tail =>
      rcases tail with ⟨slots, next⟩
      cases expected : s.dispatch call.2.1 (toRequest call.1 call.2.2) with
      | mk answer ending =>
        simp only [got, expected, Prod.mk.injEq] at agrees
        obtain ⟨log, final, ran, replies, state⟩ := ih ending
        have consRun : s.run (schedule (call :: calls)) =
            let tail := ending.run (schedule calls)
            (⟨call.1, (call.2.1, toRequest call.1 call.2.2), answer⟩ :: tail.1, tail.2) := by
          change (let head := s.dispatch call.2.1 (toRequest call.1 call.2.2)
                  let tail := head.2.run (schedule calls)
                  (⟨call.1, (call.2.1, toRequest call.1 call.2.2), head.1⟩ :: tail.1, tail.2)) = _
          rw [expected]
        refine ⟨⟨.call (liftCall position call), some reply, slots, next⟩ :: log, final, ?_, ?_⟩
        · simp only [tape, List.map_cons, run, runStep, got, agrees.2]
          change (run limits (liftState position now ending) (tape position calls) >>= _) = _
          rw [ran]
          rfl
        · rw [consRun]
          refine ⟨?_, state⟩
          simp [observedReplies, liftCall, agrees.1]
          exact replies

end Silmaril.Proofs.Servers.Redis.ClockedTransaction.Overlap
