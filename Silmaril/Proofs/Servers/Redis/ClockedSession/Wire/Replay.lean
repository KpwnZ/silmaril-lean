module

public import Silmaril.Servers.Redis.ClockedSession.Wire.Defs
import Silmaril.Servers.Redis.ClockedArgv.Thms
import Silmaril.Servers.Redis.ClockedSession.Thms
import Silmaril.Servers.Redis.Trace.Thms
import Silmaril.Servers.Redis.WireExec.Clocked.Thms
import Silmaril.Servers.Redis.WireExec.Thms
import Silmaril.Servers.Redis.WireHistory.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.ClockedSession.Wire

open Silmaril.Servers.Redis.ClockedSession (Event Server)
open Silmaril.Servers.Redis.ClockedSession.Wire
open Silmaril.Servers.Redis.WireExec (ClientLog Decoded)
open Silmaril.Servers.Redis.Data (Limits)
open Silmaril.Servers.Redis hiding Observation run

theorem decode_iff (limits : Limits) (argv : List Bytes) (request : Request) :
    decode limits argv = .ok request ↔ Parses limits argv request := by
  cases control : decodeControl argv with
  | none =>
    cases data : ClockedArgv.decode limits argv <;>
      simp [decode, Parses, control, ← ClockedArgv.decode_iff, data, Except.map, Except.mapError]
  | some admission =>
    cases admission <;> by_cases fits : ClockedArgv.Fits limits argv <;>
      simp [decode, Parses, control, fits, Except.mapError]

theorem decodeClient_iff (limits : Limits) (log : ClientLog) (decoded : Decoded Request) :
    decodeClient limits log = some decoded ↔ Decodes limits log.client log.bytes log.layout decoded :=
  WireExec.decodeClientWithAt_iff (WireHistory.decodeLogWithAt_iff (decode_iff limits)) log decoded

theorem decodeHistory_iff (limits : Limits) (clients : List ClientLog) (history : History Action) :
    decodeHistory limits clients = some history ↔ Framed limits clients history :=
  WireExec.Clocked.decodeHistoryWith_iff (decodeClient_iff limits) clients history

theorem tape_iff (schedule : Schedule) (order : History Action) (events : List Input) :
    tape schedule order = some events ↔
      events.filterMap call? = order ∧ events.map shape = schedule.map shape := by
  induction schedule generalizing order events with
  | nil =>
    cases order <;> cases events <;> simp [tape]
  | cons position rest ih =>
    cases position <;> cases events with
    | nil => cases order <;> simp [tape, shape]
    | cons event tail =>
      cases event <;> cases order <;>
        simp [tape, List.filterMap_cons, call?, shape, Option.map_eq_some_iff, ih, and_assoc] <;> grind

private theorem schedule_for (events : List Input) (choices : List Nat)
    (count : choices.length = (events.filterMap call?).length) :
    ∃ schedule : Schedule, schedule.filterMap call? = choices ∧ schedule.map shape = events.map shape := by
  induction events generalizing choices with
  | nil =>
    have empty : choices = [] := List.length_eq_zero_iff.mp count
    subst choices
    exact ⟨[], rfl, rfl⟩
  | cons event rest ih =>
    cases event with
    | call call =>
      cases choices with
      | nil => simp [call?] at count
      | cons index tail =>
        obtain ⟨schedule, selected, same⟩ := ih tail (by simpa [List.filterMap_cons, call?] using count)
        exact ⟨.call index :: schedule, by simp [call?, selected], by simp [shape, same]⟩
    | advance now =>
      obtain ⟨schedule, selected, same⟩ := ih choices (by simpa [List.filterMap_cons, call?] using count)
      exact ⟨.advance now :: schedule, selected, by simp [shape, same]⟩
    | sample db key =>
      obtain ⟨schedule, selected, same⟩ := ih choices (by simpa [List.filterMap_cons, call?] using count)
      exact ⟨.sample db key :: schedule, selected, by simp [shape, same]⟩

theorem execute_select_ok (limits : Limits) {s : Server} (wf : s.WellFormed)
    (client : Nat) (index : Int32) (nonneg : 0 ≤ index.toInt)
    (configured : index.toInt.toNat < s.session.dbCount) :
    execute limits s client (.session (.select index)) =
      (.session .ok, { s with session := s.session.select client index.toInt.toNat }) := by
  have present := (wf.2.2.1 _).mpr configured
  simp only [execute, SessionTransaction.executeWith, Session.stepWith, present,
    Int.not_lt.mpr nonneg, Nat.not_le.mpr configured, false_or, ite_false, ite_true]

private theorem execute_other_connection (limits : Limits) (s : Server) (client other : Nat)
    (request : Request) (different : other ≠ client) :
    (execute limits s client request).2.session.connections other = s.session.connections other := by
  cases request with
  | session cmd => exact ClockedSession.command_other_connection limits s ⟨client, cmd⟩ different
  | handlerError => rfl

theorem runBatch_iff (limits : Limits) (client : Nat) (s final : Server) (fifo : History Request)
    (slots : List ExecutedSlot) :
    runBatch limits client s fifo = (slots, final) ↔ BatchReplay limits client s fifo slots final := by
  constructor
  · induction fifo generalizing s slots final with
    | nil =>
      rintro ⟨rfl⟩
      exact .nil
    | cons origin fifo ih =>
      cases h : execute limits s client origin.command with
      | mk reply next =>
        cases ht : runBatch limits client next fifo with
        | mk rest ending =>
          simp only [runBatch, h, ht, Prod.mk.injEq]
          rintro ⟨rfl, rfl⟩
          exact .cons h (ih _ _ _ ht)
  · intro h
    induction h with
    | nil => rfl
    | cons step _ ih => simp [runBatch, step, ih]

theorem batch_origins {limits : Limits} {client : Nat} {s final : Server} {fifo : History Request}
    {slots : List ExecutedSlot} (h : BatchReplay limits client s fifo slots final) :
    slots.map ExecutedSlot.origin = fifo := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem batch_snapshot {limits : Limits} {client : Nat} {s final : Server} {fifo : History Request}
    {slots : List ExecutedSlot} (h : BatchReplay limits client s fifo slots final) :
    final.now = s.now ∧ ∀ slot ∈ slots, slot.after.now = s.now := by
  induction h with
  | nil => simp
  | cons step _ ih =>
    have fixed := (congrArg (fun result : HandlerReply × Server => result.2.now) step).symm
    exact ⟨ih.1.trans fixed, fun slot member => by
      rcases List.mem_cons.mp member with rfl | member
      · exact fixed
      · exact (ih.2 slot member).trans fixed⟩

theorem batch_other_connection {limits : Limits} {client other : Nat} {s final : Server}
    {fifo : History Request} {slots : List ExecutedSlot}
    (h : BatchReplay limits client s fifo slots final) (different : other ≠ client) :
    final.session.connections other = s.session.connections other ∧
    ∀ slot ∈ slots, slot.after.session.connections other = s.session.connections other := by
  induction h with
  | nil => simp
  | cons step _ ih =>
    have fixed := congrArg (fun result : HandlerReply × Server => result.2.session.connections other) step
    rw [execute_other_connection _ _ _ _ _ different] at fixed
    exact ⟨ih.1.trans fixed.symm, fun slot member => by
      rcases List.mem_cons.mp member with rfl | member
      · exact fixed.symm
      · exact (ih.2 slot member).trans fixed.symm⟩

theorem runStep_iff (limits : Limits) (s next : State) (event : Input)
    (reply : Option FrameReply) (slots : List ExecutedSlot) :
    runStep limits s event = some (reply, slots, next) ↔ Atomic limits s event reply slots next := by
  constructor
  · cases event with
    | call call =>
      cases action : call.command with
      | command request =>
        cases queue : s.pending call.client with
        | some rev => simp [runStep, action, queue]
        | none =>
          cases stepped : execute limits s.server call.client request with
          | mk response server =>
            simp only [runStep, action, queue, stepped, Option.some.injEq, Prod.mk.injEq]
            rintro ⟨rfl, rfl, rfl⟩
            exact .command action queue stepped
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
          cases batch : runBatch limits call.client s.server rev.reverse with
          | mk executed server =>
            simp only [runStep, action, queue, batch, Option.some.injEq, Prod.mk.injEq]
            rintro ⟨rfl, rfl, rfl⟩
            exact .exec action queue ((runBatch_iff ..).mp batch)
    | advance now =>
      by_cases mono : s.server.now.val ≤ now.val
      · simp only [runStep, ite_eq_left mono, Option.some.injEq, Prod.mk.injEq]
        rintro ⟨rfl, rfl, rfl⟩
        exact .advance mono
      · simp [runStep, mono]
    | sample db key =>
      simp only [runStep, Option.some.injEq, Prod.mk.injEq]
      rintro ⟨rfl, rfl, rfl⟩
      exact .sample
  · intro stepped
    cases stepped with
    | command action queue step => simp [runStep, action, queue, step]
    | multi action queue => simp [runStep, action, queue]
    | enqueue action queue => simp [runStep, action, queue]
    | exec action queue batch => simp [runStep, action, queue, (runBatch_iff ..).mpr batch]
    | advance h => simp [runStep, h]
    | sample => rfl

theorem run_iff (limits : Limits) (s final : State) (events : List Input)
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

private theorem replay_events {limits : Limits} {s final : State} {events : List Input}
    {observations : List Observation} (h : Replay limits s events observations final) :
    observations.map Observation.event = events := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem replay_split {limits : Limits} {s final : State} {events : List Input}
    {before after : List Observation} (h : Replay limits s events (before ++ after) final) :
    ∃ mid, Replay limits s (before.map Observation.event) before mid ∧
      Replay limits mid (after.map Observation.event) after final := by
  induction before generalizing s events with
  | nil => exact ⟨s, .nil, replay_events h ▸ h⟩
  | cons o before ih =>
    cases h with
    | cons step rest =>
      obtain ⟨mid, pref, suffix⟩ := ih rest
      exact ⟨mid, .cons step pref, suffix⟩

private theorem atomic_queue {limits : Limits} {s next : State} {event : Input}
    {reply : Option FrameReply} {slots : List ExecutedSlot}
    (h : Atomic limits s event reply slots next) (client : Nat) :
    (next.pending client).map List.reverse = queueFrame client ((s.pending client).map List.reverse) event := by
  cases h with
  | command action _ _ => simp [queueFrame, WireExec.Clocked.Action.queueCall, action]
  | multi action closed =>
    rename_i call
    by_cases same : client = call.client
    · subst client
      simp [State.setQueue, queueFrame, WireExec.Clocked.Action.queueCall, action]
    · simp [State.setQueue, queueFrame, WireExec.Clocked.Action.queueCall, same, Ne.symm same]
  | enqueue action queue =>
    rename_i call request rev
    by_cases same : client = call.client
    · subst client
      simp [State.setQueue, queueFrame, WireExec.Clocked.Action.queueCall, action, queue]
    · simp [State.setQueue, queueFrame, WireExec.Clocked.Action.queueCall, same, Ne.symm same]
  | exec action opened batch =>
    rename_i call rev nextServer
    by_cases same : client = call.client
    · subst client
      simp [State.setQueue, queueFrame, WireExec.Clocked.Action.queueCall, action]
    · simp [State.setQueue, queueFrame, WireExec.Clocked.Action.queueCall, same, Ne.symm same]
  | advance _ => rfl
  | sample => rfl

theorem replay_queue {limits : Limits} {s final : State} {events : List Input}
    {observations : List Observation} (h : Replay limits s events observations final) (client : Nat) :
    (final.pending client).map List.reverse =
      events.foldl (queueFrame client) ((s.pending client).map List.reverse) := by
  induction h with
  | nil => rfl
  | cons step _ ih => rw [List.foldl_cons, ← atomic_queue step client, ih]

private def Owned (client : Nat) (pending : Option (History Request)) : Prop :=
  ∀ fifo, pending = some fifo → ∀ origin ∈ fifo, origin.client = client

private theorem owned_queueFrame (client : Nat) (pending : Option (History Request)) (event : Input)
    (owned : Owned client pending) : Owned client (queueFrame client pending event) := by
  cases event with
  | advance | sample => exact owned
  | call call =>
    by_cases same : call.client = client
    · cases action : call.command with
      | command => simpa [queueFrame, WireExec.Clocked.Action.queueCall, same, action] using owned
      | multi | exec => simp [Owned, queueFrame, WireExec.Clocked.Action.queueCall, same, action]
      | enqueue request =>
        cases pending with
        | none => simp [Owned, queueFrame, WireExec.Clocked.Action.queueCall, same, action]
        | some prior =>
          have priorOwned := owned prior rfl
          simp only [Owned, queueFrame, WireExec.Clocked.Action.queueCall, same, ite_true, action,
            Option.map_some, Option.some.injEq, forall_eq']
          intro origin member
          rcases List.mem_append.mp member with old | new
          · exact priorOwned origin old
          · obtain rfl := List.mem_singleton.mp new
            exact same
    · simpa [queueFrame, WireExec.Clocked.Action.queueCall, same] using owned

private theorem replay_pending_client {limits : Limits} {s : Server} {final : State} {events : List Input}
    {observations : List Observation} (h : Replay limits (.start s) events observations final)
    (client : Nat) {rev : History Request} (stored : final.pending client = some rev) :
    ∀ origin ∈ rev, origin.client = client := by
  have fold_owned (events : List Input) (pending : Option (History Request)) (owned : Owned client pending) :
      Owned client (events.foldl (queueFrame client) pending) := by
    induction events generalizing pending with
    | nil => exact owned
    | cons event rest ih => exact ih _ (owned_queueFrame client pending event owned)
  have tracked := replay_queue h client
  have owned := fold_owned events none (by simp [Owned])
  change (final.pending client).map List.reverse = events.foldl (queueFrame client) none at tracked
  rw [← tracked, stored] at owned
  intro origin member
  exact owned rev.reverse rfl origin (by simpa using member)

theorem replay_exec_origins {limits : Limits} {s final : State} {events : List Input}
    {before after : List Observation} {call : Invocation Action} {reply slots next}
    (exec : call.command = .exec)
    (h : Replay limits s events (before ++ ⟨.call call, reply, slots, next⟩ :: after) final) :
    ∃ mid,
      Replay limits s (before.map Observation.event) before mid ∧
      (before.map Observation.event).foldl (queueFrame call.client)
        ((s.pending call.client).map List.reverse) = some (slots.map ExecutedSlot.origin) ∧
      BatchReplay limits call.client mid.server (slots.map ExecutedSlot.origin) slots next.server ∧
      reply = some (.exec (slots.map ExecutedSlot.reply)) ∧
      next.pending = (mid.setQueue call.client none).pending ∧
      Replay limits next (after.map Observation.event) after final := by
  obtain ⟨mid, pref, hs⟩ := replay_split h
  cases hs with
  | cons step tail =>
    cases step with
    | command action _ _ => simp [exec] at action
    | multi action _ => simp [exec] at action
    | enqueue action _ => simp [exec] at action
    | exec _ stored batch =>
      have origins := batch_origins batch
      have queue := (replay_queue pref call.client).symm
      rw [stored, Option.map_some, ← origins] at queue
      rw [← origins] at batch
      exact ⟨mid, pref, queue, batch, rfl, rfl, tail⟩

theorem runWire_iff (limits : Limits) (s : Server) (clients : List ClientLog)
    (schedule : Schedule) (observations : List Observation) (final : State) :
    runWire limits s clients schedule = some (observations, final) ↔
      wireReplay limits s clients schedule observations final := by
  simp only [runWire, wireReplay, bind, Option.bind_eq_some_iff, decodeHistory_iff, tape_iff, run_iff]
  grind

theorem wireReplay_order {limits : Limits} {s : Server} {clients : List ClientLog}
    {schedule : Schedule} {observations : List Observation} {final : State}
    (h : wireReplay limits s clients schedule observations final) :
    ∃ history order, Framed limits clients history ∧ SCOrder history order ∧
      observations.filterMap (call? ∘ Observation.event) = order ∧
      observations.map (shape ∘ Observation.event) = schedule.map shape ∧
      (order.map WireExec.Clocked.frameSlot).Perm (clients.flatMap fun log => log.layout.slots) := by
  obtain ⟨history, order, events, framed, picked, calls, tapeShape, replayed⟩ := h
  have exactEvents := replay_events replayed
  have ordered := (Trace.scSchedule_sound picked).1
  refine ⟨history, order, framed, ordered, ?_, ?_, (ordered.2.1.map _).trans ?_⟩
  · simpa only [← exactEvents, List.filterMap_map] using calls
  · simpa only [← exactEvents, List.map_map] using tapeShape
  · rw [WireExec.Clocked.framed_slots framed]

theorem wireReplay_exec {limits : Limits} {s : Server} {clients : List ClientLog}
    {schedule : Schedule} {final : State} {before after : List Observation}
    {call : Invocation Action} {reply : Option FrameReply} {slots : List ExecutedSlot} {next : State}
    (exec : call.command = .exec)
    (h : wireReplay limits s clients schedule (before ++ ⟨.call call, reply, slots, next⟩ :: after) final) :
    ∃ mid,
      Replay limits (.start s) (before.map Observation.event) before mid ∧
      (before.map Observation.event).foldl (queueFrame call.client) none =
        some (slots.map ExecutedSlot.origin) ∧
      (∀ slot ∈ slots, slot.origin.client = call.client) ∧
      BatchReplay limits call.client mid.server (slots.map ExecutedSlot.origin) slots next.server ∧
      next.server.now = mid.server.now ∧ (∀ slot ∈ slots, slot.after.now = mid.server.now) ∧
      reply = some (.exec (slots.map ExecutedSlot.reply)) ∧ next.pending call.client = none ∧
      (∀ other, other ≠ call.client →
        next.pending other = mid.pending other ∧
        next.server.session.connections other = mid.server.session.connections other) ∧
      Replay limits next (after.map Observation.event) after final := by
  obtain ⟨_, _, _, _, _, _, _, replayed⟩ := h
  obtain ⟨mid, pref, fifo, batch, replies, pending, suffix⟩ := replay_exec_origins exec replayed
  have snapshot := batch_snapshot batch
  have ready := replay_queue pref call.client
  change _ = (before.map Observation.event).foldl (queueFrame call.client) none at ready
  change (before.map Observation.event).foldl (queueFrame call.client) none = _ at fifo
  rw [fifo] at ready
  obtain ⟨rev, stored, origins⟩ := Option.map_eq_some_iff.mp ready
  refine ⟨mid, pref, fifo, ?_, batch, snapshot.1, snapshot.2, replies, ?_, ?_, suffix⟩
  · intro slot member
    exact replay_pending_client pref call.client stored slot.origin (by
      apply List.mem_reverse.mp
      rw [origins]
      exact List.mem_map_of_mem member)
  · rw [pending]
    simp [State.setQueue]
  · intro other different
    exact ⟨by rw [pending]; simp [State.setQueue, different],
      (batch_other_connection batch different).1⟩

theorem wireReplay_complete {limits : Limits} {s : Server} {clients : List ClientLog}
    {history : History Action} {events : List Input} {observations : List Observation} {final : State}
    (framed : Framed limits clients history) (ordered : SCOrder history (events.filterMap call?))
    (replayed : Replay limits (.start s) events observations final) :
    ∃ schedule, schedule.map shape = events.map shape ∧
      runWire limits s clients schedule = some (observations, final) := by
  obtain ⟨choices, picked⟩ := Trace.scSchedule_complete ordered
  have count := (Trace.scSchedule_sound picked).2.trans ordered.2.1.length_eq.symm
  obtain ⟨schedule, selected, same⟩ := schedule_for events choices count
  exact ⟨schedule, same, (runWire_iff ..).mpr
    ⟨history, _, events, framed, selected ▸ picked, rfl, same.symm, replayed⟩⟩

end Silmaril.Proofs.Servers.Redis.ClockedSession.Wire

end
