module

public import Silmaril.Servers.Redis.WireExec.Clocked.Defs
import Silmaril.Servers.Redis.Data.ClockedStore.Thms
import Silmaril.Servers.Redis.Trace.Thms
import Silmaril.Servers.Redis.WireExec.Thms
import Silmaril.Servers.Redis.WireHistory.Clocked.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.WireExec.Clocked

open Silmaril.Servers.Redis hiding Observation Reply run
open Silmaril.Servers.Redis.WireExec (ClientLog FrameReply Layout Decoded)
open Silmaril.Servers.Redis.WireExec.Clocked
open Silmaril.Servers.Redis.WireHistory (Slot)
open Silmaril.Servers.Redis.WireHistory.Clocked (Event Schedule)
open Data (Limits)
open Data.ClockedStore (Database Error)

theorem decodeClient_iff (limits : Limits) (log : ClientLog) (decoded : Decoded Request) :
    decodeClient limits log = some decoded ↔ Decodes limits log.client log.bytes log.layout decoded :=
  WireExec.decodeClientWithAt_iff (WireHistory.Clocked.decodeLog_iff limits) log decoded

private theorem decodedSlots {Req : Type} {maxBulkLen : Nat} {parses : List Bytes → Req → Prop}
    {client : Nat} {bytes : Bytes} {slots : List Slot} {calls : History Req}
    (h : WireHistory.DecodesWithAt maxBulkLen parses client bytes slots calls) :
    calls.map frameSlot = slots := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [frameSlot, ih]

theorem decoded_fifo_slots {limits : Limits} {client : Nat} {bytes : Bytes}
    {before queued after : List Slot} {batch : WireExec.Batch Request}
    {front back : History Request}
    (h : Decodes limits client bytes (.transaction before batch.multi queued batch.exec after)
      ⟨front, some batch, back⟩) : batch.queued.map frameSlot = queued := by
  cases batch with
  | mk multi fifo exec =>
    cases h with
    | transaction _ _ queuedPrefix _ _ =>
      obtain ⟨_, framed, _⟩ := queuedPrefix
      exact decodedSlots framed

private theorem frameSlot_map {Req : Type} (f : Req → Action Req) :
    frameSlot ∘ Invocation.map f = frameSlot := rfl

private theorem frameSlot_invoke {Req : Type} (client : Nat) (slot : Slot) (action : Action Req) :
    frameSlot (WireExec.invoke client slot action) = slot := rfl

private theorem frames_slots {Req : Type} {maxBulkLen : Nat} {parses : List Bytes → Req → Prop}
    {client : Nat} {bytes : Bytes} {layout : Layout} {decoded : Decoded Req}
    (h : WireExec.DecodesWithAt maxBulkLen (WireHistory.DecodesWithAt maxBulkLen parses)
      client bytes layout decoded) :
    (frames client decoded).map frameSlot = layout.slots := by
  cases h with
  | commands framed =>
    simpa only [frames, Layout.slots, Option.elim, List.map_nil, List.append_nil, List.map_map, frameSlot_map]
      using decodedSlots framed
  | transaction before _ queued _ after =>
    obtain ⟨_, front, _⟩ := before
    obtain ⟨_, fifo, _⟩ := queued
    simp only [frames, Layout.slots, Option.elim, List.map_append, List.map_map, List.map_cons,
      List.nil_append, List.cons_append, List.append_assoc, frameSlot_map, frameSlot_invoke,
      decodedSlots front, decodedSlots fifo, decodedSlots after]

theorem decodeHistoryWith_iff {Req : Type}
    {decode : ClientLog → Option (Decoded Req)} {decodes : Nat → Bytes → Layout → Decoded Req → Prop}
    (agrees : ∀ log decoded, decode log = some decoded ↔ decodes log.client log.bytes log.layout decoded)
    (clients : List ClientLog) (history : History (Action Req)) :
    decodeHistoryWith decode clients = some history ↔ FramedWith decodes clients history := by
  have scanned (clients : List ClientLog) (logs : List (History (Action Req))) :
      clients.mapM (fun log => (decode log).map (frames log.client)) = some logs ↔
        List.Forall₂ (fun log calls => ∃ decoded,
          decodes log.client log.bytes log.layout decoded ∧ calls = frames log.client decoded)
          clients logs := by
    induction clients generalizing logs with
    | nil => cases logs <;> simp [pure]
    | cons log rest ih =>
      cases logs with
      | nil => simp [List.mapM_cons, bind, Option.bind_eq_some_iff, pure]
      | cons head tail =>
        simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, pure,
          Option.some.injEq, List.cons.injEq, agrees, ih, List.forall₂_cons]
        constructor
        · rintro ⟨_, ⟨decoded, parsed, rfl⟩, _, ht, rfl, rfl⟩
          exact ⟨⟨decoded, parsed, rfl⟩, ht⟩
        · rintro ⟨⟨decoded, parsed, rfl⟩, ht⟩
          exact ⟨_, ⟨decoded, parsed, rfl⟩, _, ht, rfl, rfl⟩
  by_cases order : ClientOrder clients
  · rw [decodeHistoryWith, ite_eq_left order]
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, FramedWith, order, true_and, scanned]
    exact exists_congr (fun _ => and_congr_right (fun _ => eq_comm))
  · simp [decodeHistoryWith, FramedWith, order]

theorem decodeHistory_iff (limits : Limits) (clients : List ClientLog) (history : History Action) :
    decodeHistory limits clients = some history ↔ Framed limits clients history :=
  decodeHistoryWith_iff (decodeClient_iff limits) clients history

theorem framed_slots {Req : Type} {maxBulkLen : Nat} {parses : List Bytes → Req → Prop}
    {clients : List ClientLog} {history : History (Action Req)}
    (h : FramedWith (WireExec.DecodesWithAt maxBulkLen (WireHistory.DecodesWithAt maxBulkLen parses))
      clients history) :
    history.map frameSlot = clients.flatMap (fun log => log.layout.slots) := by
  obtain ⟨ordered, logs, parsed, rfl⟩ := h
  clear ordered
  induction parsed with
  | nil => rfl
  | cons head _ ih =>
    obtain ⟨decoded, legal, rfl⟩ := head
    simp only [List.flatten_cons, List.map_append, List.flatMap_cons, frames_slots legal, ih]

theorem tape_exact {schedule : Schedule} {order : History Action} {events : List Input}
    (h : tape schedule order = some events) :
    events.filterMap Event.call? = order ∧
      events.map (Event.map fun _ => ()) = schedule.map (Event.map fun _ => ()) := by
  induction schedule generalizing order events with
  | nil =>
    cases order <;> simp [tape] at h
    subst events
    exact ⟨rfl, rfl⟩
  | cons event schedule ih =>
    cases event with
    | call i =>
      cases order with
      | nil => simp [tape] at h
      | cons call order =>
        obtain ⟨rest, ht, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨rfl, exactTape⟩ := ih ht
        simp [Event.call?, Event.map, exactTape]
    | advance now =>
      obtain ⟨rest, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, exactTape⟩ := ih ht
      simp [Event.call?, Event.map, List.filterMap_cons, exactTape]
    | sample key =>
      obtain ⟨rest, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, exactTape⟩ := ih ht
      simp [Event.call?, Event.map, List.filterMap_cons, exactTape]

theorem runBatch_iff (limits : Limits) (db final : Database) (fifo : History Request)
    (slots : List ExecutedSlot) :
    runBatch limits db fifo = (slots, final) ↔ BatchReplay limits db fifo slots final := by
  constructor
  · induction fifo generalizing db slots final with
    | nil =>
      rintro ⟨rfl⟩
      exact .nil
    | cons origin fifo ih =>
      cases stepped : Data.ClockedStore.step limits db origin.command with
      | mk reply next =>
        cases rest : runBatch limits next fifo with
        | mk tail ending =>
          simp only [runBatch, stepped, rest, Prod.mk.injEq]
          rintro ⟨rfl, rfl⟩
          exact .cons (.call stepped) (ih _ _ _ rest)
  · intro h
    induction h with
    | nil => rfl
    | cons step _ ih =>
      cases step with
      | call stepped => simp [runBatch, stepped, ih]

theorem batch_origins {limits : Limits} {db final : Database} {fifo : History Request}
    {slots : List ExecutedSlot} (h : BatchReplay limits db fifo slots final) :
    slots.map ExecutedSlot.origin = fifo := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem batch_snapshot {limits : Limits} {db final : Database} {fifo : History Request}
    {slots : List ExecutedSlot} (h : BatchReplay limits db fifo slots final) :
    final.now = db.now ∧ ∀ slot ∈ slots, slot.after.now = db.now := by
  induction h with
  | nil => simp
  | cons step _ ih =>
    cases step with
    | call stepped =>
      have fixed := congrArg (fun result : Data.ClockedStore.Response × Database => result.2.now) stepped
      simp only [Data.ClockedStore.step_now] at fixed
      have fixed := fixed.symm
      exact ⟨ih.1.trans fixed, fun slot member => by
        rcases List.mem_cons.mp member with rfl | member
        · exact fixed
        · exact (ih.2 slot member).trans fixed⟩

theorem runStep_iff (limits : Limits) (s next : Session) (event : Input)
    (reply : Option (FrameReply Error)) (slots : List ExecutedSlot) :
    runStep limits s event = some (reply, slots, next) ↔ Atomic limits s event reply slots next := by
  constructor
  · cases event with
    | call call =>
      cases action : call.command with
      | command request =>
        cases queue : s.pending call.client with
        | some rev => simp [runStep, action, queue]
        | none =>
          cases stepped : Data.ClockedStore.step limits s.db request with
          | mk response db =>
            simp only [runStep, action, queue, stepped, Option.some.injEq, Prod.mk.injEq]
            rintro ⟨rfl, rfl, rfl⟩
            exact .command action queue (.call stepped)
      | multi =>
        cases queue : s.pending call.client with
        | some rev => simp [runStep, action, queue]
        | none =>
          simp only [runStep, action, queue, Option.some.injEq, Prod.mk.injEq]
          rintro ⟨rfl, rfl, rfl⟩
          exact .multi action queue
      | enqueue request =>
        cases queue : s.pending call.client with
        | none => simp [runStep, action, queue]
        | some rev =>
          simp only [runStep, action, queue, Option.some.injEq, Prod.mk.injEq]
          rintro ⟨rfl, rfl, rfl⟩
          exact .enqueue action queue
      | exec =>
        cases queue : s.pending call.client with
        | none => simp [runStep, action, queue]
        | some rev =>
          cases batch : runBatch limits s.db rev.reverse with
          | mk executed db =>
            simp only [runStep, action, queue, batch, Option.some.injEq, Prod.mk.injEq]
            rintro ⟨rfl, rfl, rfl⟩
            exact .exec action queue ((runBatch_iff ..).mp batch)
    | advance now =>
      by_cases mono : s.db.now.val ≤ now.val
      · simp only [runStep, ite_eq_left mono, Option.some.injEq, Prod.mk.injEq]
        rintro ⟨rfl, rfl, rfl⟩
        exact .advance mono
      · simp [runStep, mono]
    | sample key =>
      simp only [runStep, Option.some.injEq, Prod.mk.injEq]
      rintro ⟨rfl, rfl, rfl⟩
      exact .sample
  · intro stepped
    cases stepped with
    | command action queue step =>
      cases step with
      | call h =>
        simp only [Invocation.map] at h
        simp [runStep, action, queue, h]
    | multi action queue => simp [runStep, action, queue]
    | enqueue action queue => simp [runStep, action, queue]
    | exec action queue batch => simp [runStep, action, queue, (runBatch_iff ..).mpr batch]
    | advance h => simp [runStep, h]
    | sample => rfl

theorem run_iff (limits : Limits) (s final : Session) (events : List Input)
    (observations : List Observation) :
    run limits s events = some (observations, final) ↔ Replay limits s events observations final := by
  constructor
  · induction events generalizing s observations final with
    | nil =>
      rintro ⟨rfl⟩
      exact .nil
    | cons event rest ih =>
      simp only [run, bind, Option.bind_eq_some_iff, pure]
      rintro ⟨⟨reply, slots, next⟩, stepped, ⟨tail, ending⟩, replayed, ⟨⟩⟩
      exact .cons ((runStep_iff ..).mp stepped) (ih _ _ _ replayed)
  · intro h
    induction h with
    | nil => rfl
    | cons stepped _ ih => simp [run, (runStep_iff ..).mpr stepped, ih, bind, pure]

theorem replay_append {limits : Limits} {start mid final : Session}
    {left right : List Input} {before after : List Observation}
    (first : Replay limits start left before mid) (suffix : Replay limits mid right after final) :
    Replay limits start (left ++ right) (before ++ after) final := by
  induction first with
  | nil => exact suffix
  | cons step _ ih => exact .cons step (ih suffix)

theorem replay_events {limits : Limits} {start final : Session} {events : List Input}
    {observations : List Observation} (h : Replay limits start events observations final) :
    observations.map Observation.event = events := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem replay_split {limits : Limits} {start final : Session} {events : List Input}
    {before after : List Observation} (h : Replay limits start events (before ++ after) final) :
    ∃ mid, Replay limits start (before.map Observation.event) before mid ∧
      Replay limits mid (after.map Observation.event) after final := by
  induction before generalizing start events with
  | nil => exact ⟨start, .nil, replay_events h ▸ h⟩
  | cons o before ih =>
    cases h with
    | cons step rest =>
      obtain ⟨mid, pref, suffix⟩ := ih rest
      exact ⟨mid, .cons step pref, suffix⟩

private theorem atomic_queue {limits : Limits} {s next : Session} {event : Input}
    {reply : Option (FrameReply Error)} {slots : List ExecutedSlot}
    (h : Atomic limits s event reply slots next) (client : Nat) :
    (next.pending client).map List.reverse = queueFrame client ((s.pending client).map List.reverse) event := by
  cases h with
  | command action _ _ => simp [queueFrame, Action.queueCall, action]
  | multi action closed =>
    rename_i call
    by_cases same : client = call.client
    · subst client
      simp [Session.setQueue, queueFrame, Action.queueCall, action]
    · simp [Session.setQueue, queueFrame, Action.queueCall, same, Ne.symm same]
  | enqueue action queue =>
    rename_i call request rev
    by_cases same : client = call.client
    · subst client
      simp [Session.setQueue, queueFrame, Action.queueCall, action, queue]
    · simp [Session.setQueue, queueFrame, Action.queueCall, same, Ne.symm same]
  | exec action opened batch =>
    rename_i call rev nextDb
    by_cases same : client = call.client
    · subst client
      simp [Session.setQueue, queueFrame, Action.queueCall, action]
    · simp [Session.setQueue, queueFrame, Action.queueCall, same, Ne.symm same]
  | advance _ => rfl
  | sample => rfl

theorem replay_queue {limits : Limits} {start final : Session} {events : List Input}
    {observations : List Observation} (h : Replay limits start events observations final) (client : Nat) :
    (final.pending client).map List.reverse =
      events.foldl (queueFrame client) ((start.pending client).map List.reverse) := by
  induction h with
  | nil => rfl
  | cons step _ ih => rw [List.foldl_cons, ← atomic_queue step client, ih]

theorem replay_exec_split {limits : Limits} {start final : Session} {events : List Input}
    {before after : List Observation} {call : Invocation Action} {reply slots db}
    (exec : call.command = .exec)
    (h : Replay limits start events (before ++ ⟨.call call, reply, slots, db⟩ :: after) final) :
    ∃ mid rev,
      Replay limits start (before.map Observation.event) before mid ∧
      mid.pending call.client = some rev ∧
      BatchReplay limits mid.db rev.reverse slots db ∧
      reply = some (.exec (slots.map ExecutedSlot.reply)) ∧
      Replay limits { (mid.setQueue call.client none) with db := db }
        (after.map Observation.event) after final := by
  obtain ⟨mid, pref, hs⟩ := replay_split h
  cases hs with
  | cons step tail =>
    cases step with
    | command action _ _ => simp [exec] at action
    | multi action _ => simp [exec] at action
    | enqueue action _ => simp [exec] at action
    | exec _ queue batch => exact ⟨mid, _, pref, queue, batch, rfl, tail⟩

theorem replay_exec_origins {limits : Limits} {start final : Session} {events : List Input}
    {before after : List Observation} {call : Invocation Action} {reply slots db}
    (exec : call.command = .exec)
    (h : Replay limits start events (before ++ ⟨.call call, reply, slots, db⟩ :: after) final) :
    ∃ mid,
      Replay limits start (before.map Observation.event) before mid ∧
      (before.map Observation.event).foldl (queueFrame call.client)
        ((start.pending call.client).map List.reverse) = some (slots.map ExecutedSlot.origin) ∧
      BatchReplay limits mid.db (slots.map ExecutedSlot.origin) slots db ∧
      reply = some (.exec (slots.map ExecutedSlot.reply)) ∧
      db.now = mid.db.now ∧ (∀ slot ∈ slots, slot.after.now = mid.db.now) ∧
      Replay limits { (mid.setQueue call.client none) with db := db }
        (after.map Observation.event) after final := by
  obtain ⟨mid, rev, pref, stored, batch, response, suffix⟩ := replay_exec_split exec h
  have origins := batch_origins batch
  have queue := replay_queue pref call.client
  rw [stored, Option.map_some, ← origins] at queue
  rw [← origins] at batch
  exact ⟨mid, pref, queue.symm, batch, response, (batch_snapshot batch).1, (batch_snapshot batch).2, suffix⟩

private theorem batch_project {limits : Limits} {db final : Database} {fifo : History Request}
    {slots : List ExecutedSlot} (h : BatchReplay limits db fifo slots final) :
    WireHistory.Clocked.Replay limits db (fifo.map Event.call)
      (slots.map ExecutedSlot.observation) final := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h ih

private theorem atomic_project {limits : Limits} {s next : Session} {event : Input}
    {reply : Option (FrameReply Error)} {slots : List ExecutedSlot}
    (h : Atomic limits s event reply slots next) :
    let projected := (Observation.mk event reply slots next.db).execution
    WireHistory.Clocked.Replay limits s.db (projected.map WireHistory.Clocked.Observation.event)
      projected next.db := by
  cases h with
  | command action _ step =>
    simp only [Observation.execution, action, List.map_cons, List.map_nil]
    exact .cons step .nil
  | multi => exact .nil
  | enqueue => exact .nil
  | exec _ _ batch =>
    simp only [Observation.execution]
    have projected := batch_project batch
    rw [WireHistory.Clocked.replay_events projected]
    exact projected
  | advance mono => exact .cons (.advance mono) .nil
  | sample => exact .cons .sample .nil

theorem replay_project {limits : Limits} {s final : Session} {events : List Input}
    {observations : List Observation} (h : Replay limits s events observations final) :
    let projected := observations.flatMap Observation.execution
    WireHistory.Clocked.Replay limits s.db (projected.map WireHistory.Clocked.Observation.event)
      projected final.db := by
  induction h with
  | nil => exact .nil
  | cons step _ ih =>
    simpa only [List.flatMap_cons, List.map_append] using
      WireHistory.Clocked.replay_append (atomic_project step) ih

theorem runWire_iff (limits : Limits) (db final : Database) (clients : List ClientLog)
    (schedule : Schedule) (observations : List Observation) :
    runWire limits db clients schedule = some (observations, final) ↔
      wireReplay limits db clients schedule observations final := by
  simp only [runWire, wireReplay, bind, Option.bind_eq_some_iff, pure, Prod.exists, Option.some.injEq,
    Prod.mk.injEq, decodeHistory_iff, run_iff]
  grind

theorem wireReplay_order {limits : Limits} {db final : Database} {clients : List ClientLog}
    {schedule : Schedule} {observations : List Observation}
    (h : wireReplay limits db clients schedule observations final) :
    ∃ history order, Framed limits clients history ∧ SCOrder history order ∧
      observations.filterMap (Event.call? ∘ Observation.event) = order ∧
      observations.map (Event.map (fun _ => ()) ∘ Observation.event) =
        schedule.map (Event.map fun _ => ()) ∧
      (order.map frameSlot).Perm (clients.flatMap fun log => log.layout.slots) := by
  obtain ⟨history, order, events, ending, framed, picked, installed, replayed, _⟩ := h
  obtain ⟨calls, clock⟩ := tape_exact installed
  have exactEvents := replay_events replayed
  have ordered := (Trace.scSchedule_sound picked).1
  refine ⟨history, order, framed, ordered, ?_, ?_, (ordered.2.1.map frameSlot).trans ?_⟩
  · simpa only [← exactEvents, List.filterMap_map] using calls
  · simpa only [← exactEvents, List.map_map] using clock
  · rw [framed_slots framed]

end Silmaril.Proofs.Servers.Redis.WireExec.Clocked

end
