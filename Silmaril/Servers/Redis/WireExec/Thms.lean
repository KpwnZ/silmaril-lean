module

public import Silmaril.Servers.Redis.WireExec.Defs
public import Silmaril.Servers.Redis.Data.TypedExec.Thms
public import Silmaril.Servers.Redis.Transaction.Defs
public import Batteries.Data.List.Basic
import Silmaril.Proofs.Servers.Redis.WireExec.Bridge

public section

namespace Silmaril.Servers.Redis.WireExec

open WireHistory (Request Slot)
open Data (Limits Response)
open Data.AdmissibleHistory (Completed Outcome)
open Data.TypedExec (Action ActionReply)

theorem control_read_iff (control : Control) (bytes rest : Bytes) :
    control.read bytes = some rest ↔ control.Prefix bytes rest :=
  Proofs.Servers.Redis.WireExec.control_read_iff control bytes rest

theorem decodePrefix_iff (client : Nat) (bytes : Bytes) (slots : List Slot)
    (calls : History Request) (rest : Bytes) :
    decodePrefix client bytes slots = some (calls, rest) ↔
      CommandPrefix client bytes slots calls rest :=
  Proofs.Servers.Redis.WireExec.decodePrefix_iff client bytes slots calls rest

theorem decodeClient_iff (log : ClientLog) (decoded : Decoded) :
    decodeClient log = some decoded ↔ Decodes log.client log.bytes log.layout decoded :=
  Proofs.Servers.Redis.WireExec.decodeClient_iff log decoded

/-- Admitted frames keep their occurrence IDs and both event positions in byte order. -/
theorem prefix_slots {client : Nat} {bytes rest : Bytes} {slots : List Slot}
    {calls : History Request} (h : CommandPrefix client bytes slots calls rest) :
    calls.map (fun call => (⟨call.id, call.invoked, call.returned⟩ : Slot)) = slots :=
  Proofs.Servers.Redis.WireExec.prefix_slots h

/-- The finite clean-log premises give the exact outer history and its recorded replies. -/
theorem complete_iff (clients : List ClientLog) (reply : Nat → FrameReply)
    (history : Completed Action ActionReply) :
    complete clients reply = some history ↔
      Clean clients reply ∧ ∃ calls,
        List.Forall₂ (fun log actions => ∃ decoded,
          Decodes log.client log.bytes log.layout decoded ∧ actions = decoded.calls log.client)
          clients calls ∧ history = ⟨calls.flatten, FrameReply.actionReply ∘ reply⟩ :=
  Proofs.Servers.Redis.WireExec.complete_iff clients reply history

/-- The FIFO from the framed batch is the one sent to the runner at #5936's
clean EXEC preflight boundary. Dispatch uses the store supplied at EXEC. -/
theorem clean_preflight {σ Reply Rejection : Type} (batch : Batch) (store : σ)
    (runOne : σ → Request → Reply × σ)
    (runBatch : σ → List Request → List Reply × σ) (aborts : Rejection → Bool) :
    Transaction.Dispatch.stepWith runOne runBatch aborts store
      (.multi batch.fifo.reverse false) .exec =
      (.exec (runBatch store batch.fifo).1, .idle, (runBatch store batch.fifo).2) := by
  simp [Transaction.Dispatch.stepWith]

theorem observedAtomic_eq (limits : Limits) : observedAtomic limits = Data.TypedExec.atomic limits :=
  Proofs.Servers.Redis.WireExec.observedAtomic_eq limits

/-- Each choice list yields exactly the identified typed outer log and full final
store allowed by the typed EXEC replay. -/
theorem wireReplay_iff (limits : Limits) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → FrameReply) (choices : List Nat) (outcome : Outcome Action ActionReply)
    {history : Completed Action ActionReply} (clean : complete clients reply = some history) :
    wireReplay limits initial clients reply choices outcome ↔
      Data.AdmissibleHistory.replay (Data.TypedExec.atomic limits) initial (history, choices) outcome :=
  Proofs.Servers.Redis.WireExec.wireReplay_iff limits initial clients reply choices outcome clean

theorem wireOutcomes_iff (limits : Limits) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → FrameReply) (outcome : Outcome Action ActionReply)
    {history : Completed Action ActionReply} (clean : complete clients reply = some history) :
    (∃ choices, wireReplay limits initial clients reply choices outcome) ↔
      Data.AdmissibleHistory.admissible (Data.TypedExec.atomic limits) initial history outcome :=
  Proofs.Servers.Redis.WireExec.wireOutcomes_iff limits initial clients reply outcome clean

/-- Each inner operation is paired with its queued frame ID at the same position. -/
theorem occurrences_exact (batch : Batch) (replies : List Response)
    (lengths : batch.fifo.length = replies.length) :
    (batch.occurrences replies).map Prod.fst = batch.queued.map Invocation.id ∧
      (batch.occurrences replies).map Prod.snd = Data.TypedExec.batchLog batch.fifo replies :=
  Proofs.Servers.Redis.WireExec.occurrences_exact batch replies lengths

/-- Expand a replayed EXEC from a decoded client log into its contiguous typed
handler segment, with the framed occurrence IDs, concrete replies and final store. -/
theorem replay_exec {limits : Limits} {initial final : Data.Store} {clients : List ClientLog}
    {reply : Nat → FrameReply} {choices : List Nat} {front back : List (State.Op Action ActionReply)}
    {batch : Batch} {replies : List Response} {log : ClientLog}
    {beforeSlots queuedSlots afterSlots : List Slot} {unbatchedBefore unbatchedAfter : History Request}
    (member : log ∈ clients)
    (layout : log.layout = .transaction beforeSlots batch.multi queuedSlots batch.exec afterSlots)
    (source : Decodes log.client log.bytes
      (.transaction beforeSlots batch.multi queuedSlots batch.exec afterSlots)
      ⟨unbatchedBefore, some batch, unbatchedAfter⟩)
    (h : wireReplay limits initial clients reply choices
      (front ++ ⟨batch.exec.id, .exec batch.fifo, .exec replies⟩ :: back, final)) :
    reply batch.multi.id = .multiOK ∧ (∀ slot ∈ queuedSlots, reply slot.id = .queued) ∧
      reply batch.exec.id = .exec replies ∧
      ∃ before after, State.Legal (Data.TypedExec.atomic limits) initial front before ∧
        (batch.occurrences replies).map Prod.fst = queuedSlots.map Slot.id ∧
        ((batch.occurrences replies).map Prod.snd).map State.Op.req = batch.fifo ∧
        ((batch.occurrences replies).map Prod.snd).map State.Op.resp = replies ∧
        State.Legal (Data.AdmissibleHistory.atomic limits) before
          ((batch.occurrences replies).map Prod.snd) after ∧
        State.Legal (Data.TypedExec.atomic limits) after back final :=
  Proofs.Servers.Redis.WireExec.replay_exec member layout source h

end Silmaril.Servers.Redis.WireExec
