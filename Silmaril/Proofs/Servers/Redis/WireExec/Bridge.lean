module

public import Silmaril.Servers.Redis.WireExec.Defs
public import Silmaril.Servers.Redis.Data.TypedExec.Thms
public import Batteries.Data.List.Basic
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.Wire.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.WireExec

open Silmaril.Servers Silmaril.Servers.Redis Silmaril.Servers.Redis.WireExec
open WireHistory (Request Slot)
open Data (Limits Response)
open Data.AdmissibleHistory (Completed Outcome)
open Data.TypedExec (Action ActionReply)

theorem control_read_iff (control : Control) (bytes rest : Bytes) :
    control.read bytes = some rest ↔ control.Prefix bytes rest := by
  constructor
  · intro h
    cases framed : Wire.readFrame bytes with
    | error reason => simp [Control.read, framed] at h
    | ok result =>
      obtain ⟨argv, tail⟩ := result
      rcases argv with _ | ⟨word, _ | ⟨arg, args⟩⟩
      · simp [Control.read, framed] at h
      · by_cases token : foldName word = control.token
        · have same : tail = rest := by simpa [Control.read, framed, token] using h
          subst tail
          obtain ⟨wire, frame, joined⟩ := (Wire.readFrame_iff ..).mp framed
          exact ⟨wire, word, frame, token, joined⟩
        · simp [Control.read, framed, token] at h
      · simp [Control.read, framed] at h
  · rintro ⟨wire, word, frame, token, joined⟩
    have framed := (Wire.readFrame_iff bytes [word] rest).mpr ⟨wire, frame, joined⟩
    simp [Control.read, framed, token]

theorem decodePrefix_iff (client : Nat) (bytes : Bytes) (slots : List Slot)
    (calls : History Request) (rest : Bytes) :
    decodePrefix client bytes slots = some (calls, rest) ↔
      CommandPrefix client bytes slots calls rest := by
  constructor
  · induction slots generalizing bytes calls rest with
    | nil =>
      rintro ⟨rfl⟩
      exact ⟨[], .nil, rfl⟩
    | cons slot slots ih =>
      unfold decodePrefix WireHistory.decodeFrame
      cases framing : Wire.readFrame bytes with
      | error reason => simp
      | ok result =>
        obtain ⟨argv, tail⟩ := result
        cases parsed : WireHistory.decode argv with
        | error reason => simp [parsed]
        | ok request =>
          cases prefixResult : decodePrefix client tail slots with
          | none => simp [parsed, prefixResult, bind, Option.bind]
          | some result =>
            obtain ⟨decoded, suffix⟩ := result
            simp only [parsed, prefixResult, bind, Option.bind, pure]
            rintro ⟨rfl⟩
            obtain ⟨wire, frame, rfl⟩ := (Wire.readFrame_iff ..).mp framing
            obtain ⟨frames, decodes, rfl⟩ := ih _ _ _ prefixResult
            exact ⟨wire ++ frames, .cons frame ((WireHistory.decode_iff ..).mp parsed) decodes,
              (List.append_assoc ..).symm⟩
  · rintro ⟨frames, h, rfl⟩
    induction h with
    | nil => rfl
    | @cons wire argv request frames slot slots calls frame parsed _ ih =>
      have framed := (Wire.readFrame_iff (wire ++ (frames ++ rest)) argv (frames ++ rest)).mpr
        ⟨wire, frame, rfl⟩
      simp [List.append_assoc, decodePrefix, WireHistory.decodeFrame, framed,
        (WireHistory.decode_iff ..).mpr parsed, ih, invoke, bind, Option.bind, pure]

theorem decodeClient_iff (log : ClientLog) (decoded : Decoded) :
    decodeClient log = some decoded ↔ Decodes log.client log.bytes log.layout decoded := by
  obtain ⟨client, bytes, layout⟩ := log
  cases layout with
  | commands slots =>
    change (WireHistory.decodeLog client bytes slots).bind (fun calls => some ⟨calls, none, []⟩)
      = some decoded ↔ Decodes client bytes (.commands slots) decoded
    simp only [Option.bind_eq_some_iff, Option.some.injEq, WireHistory.decodeLog_iff]
    constructor
    · rintro ⟨calls, framed, rfl⟩
      exact .commands framed
    · intro h
      cases h with
      | commands framed => exact ⟨_, framed, rfl⟩
  | transaction before multi queued exec after =>
    constructor
    · simp only [decodeClient, bind, Option.bind_eq_some_iff, pure, Option.some.injEq]
      rintro ⟨⟨front, atMulti⟩, hFront, atQueue, hMulti,
        ⟨fifo, atExec⟩, hFifo, atAfter, hExec, back, hBack, rfl⟩
      exact .transaction ((decodePrefix_iff ..).mp hFront) ((control_read_iff ..).mp hMulti)
        ((decodePrefix_iff ..).mp hFifo) ((control_read_iff ..).mp hExec)
        ((WireHistory.decodeLog_iff ..).mp hBack)
    · intro h
      cases h with
      | transaction front multi fifo exec back =>
        simp [decodeClient, (decodePrefix_iff ..).mpr front, (control_read_iff ..).mpr multi,
          (decodePrefix_iff ..).mpr fifo, (control_read_iff ..).mpr exec,
          (WireHistory.decodeLog_iff ..).mpr back, bind, Option.bind, pure]

theorem prefix_slots {client : Nat} {bytes rest : Bytes} {slots : List Slot}
    {calls : History Request} (h : CommandPrefix client bytes slots calls rest) :
    calls.map (fun call => (⟨call.id, call.invoked, call.returned⟩ : Slot)) = slots := by
  obtain ⟨_, framed, rfl⟩ := h
  induction framed with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

private theorem decodeCalls_iff (clients : List ClientLog) (calls : List (History Action)) :
    clients.mapM (fun log => (decodeClient log).map (Decoded.calls log.client)) = some calls ↔
      List.Forall₂ (fun log actions => ∃ decoded,
        Decodes log.client log.bytes log.layout decoded ∧ actions = decoded.calls log.client)
        clients calls := by
  induction clients generalizing calls with
  | nil =>
    cases calls <;> simp [pure]
  | cons log clients ih =>
    cases calls with
    | nil =>
      simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure]
      refine ⟨?_, fun h => by cases h⟩
      rintro ⟨_, _, _, _, h⟩
      cases h
    | cons head tail =>
      simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
        pure, Option.some.injEq, List.cons.injEq, decodeClient_iff, ih, List.forall₂_cons]
      constructor
      · rintro ⟨_, ⟨decoded, framed, rfl⟩, _, rest, rfl, rfl⟩
        exact ⟨⟨decoded, framed, rfl⟩, rest⟩
      · rintro ⟨⟨decoded, framed, rfl⟩, rest⟩
        exact ⟨_, ⟨decoded, framed, rfl⟩, _, rest, rfl, rfl⟩

theorem complete_iff (clients : List ClientLog) (reply : Nat → FrameReply)
    (history : Completed Action ActionReply) :
    complete clients reply = some history ↔
      Clean clients reply ∧ ∃ calls,
        List.Forall₂ (fun log actions => ∃ decoded,
          Decodes log.client log.bytes log.layout decoded ∧ actions = decoded.calls log.client)
          clients calls ∧ history = ⟨calls.flatten, FrameReply.actionReply ∘ reply⟩ := by
  by_cases clean : Clean clients reply
  · simp only [complete, clean, ite_true, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq, decodeCalls_iff, true_and]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  · simp [complete, clean]

theorem observedAtomic_eq (limits : Limits) : observedAtomic limits = Data.TypedExec.atomic limits := by
  unfold observedAtomic Data.TypedExec.atomic
  rw [WireHistory.observedStep_eq]
  rfl

theorem wireReplay_iff (limits : Limits) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → FrameReply) (choices : List Nat) (outcome : Outcome Action ActionReply)
    {history : Completed Action ActionReply} (clean : complete clients reply = some history) :
    wireReplay limits initial clients reply choices outcome ↔
      Data.AdmissibleHistory.replay (Data.TypedExec.atomic limits) initial (history, choices) outcome := by
  simp [wireReplay, clean, observedAtomic_eq]

theorem wireOutcomes_iff (limits : Limits) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → FrameReply) (outcome : Outcome Action ActionReply)
    {history : Completed Action ActionReply} (clean : complete clients reply = some history) :
    (∃ choices, wireReplay limits initial clients reply choices outcome) ↔
      Data.AdmissibleHistory.admissible (Data.TypedExec.atomic limits) initial history outcome := by
  constructor
  · rintro ⟨choices, replay⟩
    exact Data.AdmissibleHistory.replay_sound ((wireReplay_iff limits initial clients reply choices outcome clean).mp replay)
  · intro admitted
    obtain ⟨choices, replay⟩ := Data.AdmissibleHistory.replay_complete admitted
    exact ⟨choices, (wireReplay_iff limits initial clients reply choices outcome clean).mpr replay⟩

theorem occurrences_exact (batch : Batch) (replies : List Response)
    (lengths : batch.fifo.length = replies.length) :
    (batch.occurrences replies).map Prod.fst = batch.queued.map Invocation.id ∧
      (batch.occurrences replies).map Prod.snd = Data.TypedExec.batchLog batch.fifo replies := by
  have same : (batch.queued.map Invocation.id).length =
      (Data.TypedExec.batchLog batch.fifo replies).length := by
    simp [Data.TypedExec.batchLog, ← lengths, Batch.fifo]
  exact ⟨List.map_fst_zip same.le, List.map_snd_zip same.ge⟩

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
        State.Legal (Data.TypedExec.atomic limits) after back final := by
  have queueIds : batch.queued.map Invocation.id = queuedSlots.map Slot.id := by
    obtain ⟨multiSlot, queuedCalls, execSlot⟩ := batch
    cases source with
    | transaction _ _ fifo _ _ =>
      simpa [List.map_map, Function.comp_def] using congrArg (List.map Slot.id) (prefix_slots fifo)
  obtain ⟨history, clean, replay⟩ := h
  obtain ⟨⟨_, _, cleanLogs⟩, _, _, rfl⟩ := (complete_iff ..).mp clean
  have tags := (cleanLogs log member).2
  rw [layout] at tags
  simp only [Layout.acceptsReplies, Bool.and_eq_true, List.all_eq_true] at tags
  have multiOK : reply batch.multi.id = .multiOK := by
    cases seen : reply batch.multi.id <;> simp_all [FrameReply.isMultiOK]
  have queued (slot : Slot) (mem : slot ∈ queuedSlots) : reply slot.id = .queued := by
    have tag := tags.1.1.2 slot mem
    cases seen : reply slot.id <;> simp_all [FrameReply.isQueued]
  rw [observedAtomic_eq] at replay
  obtain ⟨_, _, _, agrees, legal⟩ := Data.AdmissibleHistory.replay_sound replay
  have projection := agrees ⟨batch.exec.id, .exec batch.fifo, .exec replies⟩ (by simp)
  have execReply : reply batch.exec.id = .exec replies := by
    cases seen : reply batch.exec.id <;>
      simp_all [Function.comp_def, FrameReply.actionReply]
  obtain ⟨before, after, ranFront, lengths, ranBatch, ranBack⟩ :=
    (Data.TypedExec.legal_exec_iff ..).mp legal
  obtain ⟨ids, inner⟩ := occurrences_exact _ _ lengths
  obtain ⟨requests, responses⟩ := Data.TypedExec.batchLog_exact lengths
  exact ⟨multiOK, queued, execReply, before, after, ranFront, ids.trans queueIds,
    inner ▸ requests, inner ▸ responses, inner ▸ ranBatch, ranBack⟩

end Silmaril.Proofs.Servers.Redis.WireExec
