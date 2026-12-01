module

public import Silmaril.Servers.Redis.ClockedTransaction.Overlap.Defs
import Silmaril.Servers.Redis.ClockedTransaction.Thms
import Silmaril.Servers.Redis.ClockedSession.Wire.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.ClockedTransaction.Overlap

open Silmaril.Servers.Redis hiding Reply Observation run
open Silmaril.Servers.Redis.ClockedTransaction hiding Input
open Silmaril.Servers.Redis.ClockedTransaction.Overlap.Clean
open Silmaril.Servers.Redis.Data (Limits)
open Silmaril.Servers.Redis.ClockedSession (Server)

private theorem runBatch_clean (limits : Limits) (client : Nat) (s : Server)
    (fifo : History ClockedSession.Wire.Request) :
    runBatch limits client s (fifo.map (Invocation.map Handler.session)) =
      let (slots, next) := ClockedSession.Wire.runBatch limits client s fifo
      (slots.map liftSlot, next) := by
  induction fifo generalizing s with
  | nil => rfl
  | cons origin fifo ih =>
    cases step : ClockedSession.Wire.execute limits s client origin.command with
    | mk reply next =>
      cases batch : ClockedSession.Wire.runBatch limits client next fifo with
      | mk slots final =>
        simp only [List.map_cons, runBatch, ClockedSession.Wire.runBatch, Invocation.map, execute,
          step, ih, batch, liftSlot]

private theorem clean_atomic {limits : Limits} {s next : ClockedSession.Wire.State} {event : Input}
    {reply : Option ClockedSession.Wire.FrameReply} {slots : List ClockedSession.Wire.ExecutedSlot}
    (step : ClockedSession.Wire.Atomic limits s event reply slots next) :
    Atomic limits (liftState s) (liftInput event) (reply.map liftReply) (slots.map liftSlot)
      (liftState next) := by
  apply (runStep_iff ..).mp
  cases step with
  | command action idle eval =>
    simp [liftState, liftInput, Invocation.map, liftAction, action, liftQueue, idle, liftReply,
      runStep, dispatch, dispatchUsing, toRequest, Transaction.Dispatch.stepWith, execute, eval]
    funext other
    split
    · rename_i same
      subst other
      rw [idle]
    · rfl
  | multi action idle =>
    simp [liftInput, Invocation.map, liftAction, action, liftQueue, idle, liftReply, runStep,
      dispatch, dispatchUsing, toRequest, Transaction.Dispatch.stepWith, ClockedSession.Wire.State.setQueue, liftState]
    funext other
    split <;> simp_all
  | enqueue action pending =>
    simp [liftInput, Invocation.map, liftAction, action, liftQueue, pending, liftReply, runStep,
      dispatch, dispatchUsing, toRequest, Transaction.Dispatch.stepWith, ClockedSession.Wire.State.setQueue, liftState]
    funext other
    split <;> simp_all [Invocation.map]
  | exec action pending replay =>
    have batch := (ClockedSession.Wire.runBatch_iff ..).mpr replay
    simp [liftInput, Invocation.map, liftAction, action, pending, liftReply, runStep,
      dispatch, dispatchUsing, toRequest, Transaction.Dispatch.stepWith, ClockedSession.Wire.State.setQueue,
      liftState, liftQueue, ← List.map_reverse, runBatch_clean, batch, List.map_map, liftSlot,
      Function.comp_def]
    funext other
    split <;> simp_all
  | advance ordered => simp [liftInput, runStep, liftState, ordered]
  | sample => rfl

theorem replay_b3 {limits : Limits} {s final : ClockedSession.Wire.State} {events : List Input}
    {log : List ClockedSession.Wire.Observation}
    (h : ClockedSession.Wire.Replay limits s events log final) :
    run limits (liftState s) (events.map liftInput) =
      some (log.map liftObservation, liftState final) := by
  apply (run_iff ..).mpr
  induction h with
  | nil => exact .nil
  | cons step _ ih => exact .cons (clean_atomic step) ih

end Silmaril.Proofs.Servers.Redis.ClockedTransaction.Overlap
