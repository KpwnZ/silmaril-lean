module

public import Silmaril.Servers.Redis.WireHistory.Clocked.Defs
import Silmaril.Servers.Redis.ClockedArgv.Thms
import Silmaril.Servers.Redis.Data.ClockedStore.Thms
import Silmaril.Servers.Redis.Trace.Thms
import Silmaril.Servers.Redis.Wire.Thms
import Silmaril.Servers.Redis.WireHistory.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.WireHistory.Clocked

open Silmaril.Servers.Redis hiding Observation run
open Silmaril.Servers.Redis.WireHistory (ClientLog Slot)
open Silmaril.Servers.Redis.WireHistory.Clocked
open Data (Limits)
open Data.ClockedStore (Database)

theorem decodeFrame_iff (limits : Limits) (bytes rest : Bytes)
    (result : Except ClockedArgv.Error Data.ClockedStore.Command) :
    decodeFrame limits bytes = .ok (result, rest) ↔
      ∃ frame argv, Wire.FrameAt limits.maxBulkLen frame argv ∧
        bytes = frame ++ rest ∧ ClockedArgv.decode limits argv = result := by
  constructor
  · unfold decodeFrame _root_.Silmaril.Servers.Redis.WireHistory.decodeFrameWithAt
    split
    · simp
    · rename_i argv suffix read
      rintro ⟨rfl⟩
      obtain ⟨frame, framed, joined⟩ := (Wire.readFrameAt_iff ..).mp read
      exact ⟨frame, argv, framed, joined, rfl⟩
  · rintro ⟨frame, argv, framed, joined, rfl⟩
    have read := (Wire.readFrameAt_iff limits.maxBulkLen bytes argv rest).mpr ⟨frame, framed, joined⟩
    simp [decodeFrame, _root_.Silmaril.Servers.Redis.WireHistory.decodeFrameWithAt, read]

theorem runStep_iff (limits : Limits) (db next : Database) (event : Input)
    (reply : Option Data.ClockedStore.Response) :
    runStep limits db event = some (reply, next) ↔ Atomic limits db event reply next := by
  constructor
  · cases event with
    | call call =>
      cases h : Data.ClockedStore.step limits db call.command with
      | mk response after =>
        simp only [runStep, h, Option.some.injEq, Prod.mk.injEq]
        rintro ⟨rfl, rfl⟩
        exact .call h
    | advance now =>
      by_cases h : db.now.val ≤ now.val
      · simp only [runStep, ite_eq_left h, Option.some.injEq, Prod.mk.injEq]
        rintro ⟨rfl, rfl⟩
        exact .advance h
      · simp [runStep, h]
    | sample key =>
      simp only [runStep, Option.some.injEq, Prod.mk.injEq]
      rintro ⟨rfl, rfl⟩
      exact .sample
  · intro ran
    cases ran with
    | call h => simp [runStep, h]
    | advance h => simp [runStep, h]
    | sample => rfl

theorem atomic_mono {limits : Limits} {db next : Database} {event : Input}
    {reply : Option Data.ClockedStore.Response} (h : Atomic limits db event reply next) :
    db.now.val ≤ next.now.val := by
  cases h with
  | @call db call reply next stepped =>
    have fixed := Data.ClockedStore.step_now limits db call.command
    rw [stepped] at fixed
    change next.now = db.now at fixed
    rw [fixed]
  | advance _ => exact Data.ClockedStore.advance_mono ..
  | sample => exact Nat.le_refl _

theorem run_iff (limits : Limits) (db final : Database) (inputs : List Input)
    (observations : List Observation) :
    run limits db inputs = some (observations, final) ↔
      Replay limits db inputs observations final := by
  constructor
  · induction inputs generalizing db observations final with
    | nil =>
      rintro ⟨rfl⟩
      exact .nil
    | cons event events ih =>
      simp only [run, bind, Option.bind_eq_some_iff, pure]
      rintro ⟨⟨reply, next⟩, stepped, ⟨trace, last⟩, tail, ⟨⟩⟩
      exact .cons ((runStep_iff ..).mp stepped) (ih _ _ _ tail)
  · intro replayed
    induction replayed with
    | nil => rfl
    | cons h _ ih => simp [run, (runStep_iff ..).mpr h, ih, bind, pure]

theorem replay_append {limits : Limits} {db mid final : Database}
    {left right : List Input} {before after : List Observation}
    (first : Replay limits db left before mid) (suffix : Replay limits mid right after final) :
    Replay limits db (left ++ right) (before ++ after) final := by
  induction first with
  | nil => exact suffix
  | cons h _ ih => exact .cons h (ih suffix)

theorem replay_events {limits : Limits} {db final : Database} {inputs : List Input}
    {observations : List Observation} (h : Replay limits db inputs observations final) :
    observations.map Observation.event = inputs := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem interleave_iff (schedule : Schedule) (calls : History Data.ClockedStore.Command)
    (inputs : List Input) : interleave schedule calls = some inputs ↔ Interleaves schedule calls inputs := by
  constructor
  · induction schedule generalizing calls inputs with
    | nil =>
      cases calls with
      | nil => rintro ⟨rfl⟩; exact .nil
      | cons _ _ => simp [interleave]
    | cons event events ih =>
      cases event with
      | call index =>
        cases calls with
        | nil => simp [interleave]
        | cons call calls =>
          simp only [interleave, Option.map_eq_some_iff]
          rintro ⟨tail, filled, rfl⟩
          exact .call (ih _ _ filled)
      | advance now =>
        simp only [interleave, Option.map_eq_some_iff]
        rintro ⟨tail, filled, rfl⟩
        exact .advance (ih _ _ filled)
      | sample key =>
        simp only [interleave, Option.map_eq_some_iff]
        rintro ⟨tail, filled, rfl⟩
        exact .sample (ih _ _ filled)
  · intro h
    induction h <;> simp [interleave, *]

theorem interleaves_exact {schedule : Schedule} {calls : History Data.ClockedStore.Command}
    {inputs : List Input} (h : Interleaves schedule calls inputs) :
    inputs.filterMap Event.call? = calls ∧
      inputs.map (Event.map fun _ => ()) = schedule.map (Event.map fun _ => ()) := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | call _ ih => simp [Event.call?, Event.map, ih.1, ih.2]
  | advance _ ih => simp [List.filterMap_cons, Event.call?, Event.map, ih.1, ih.2]
  | sample _ ih => simp [List.filterMap_cons, Event.call?, Event.map, ih.1, ih.2]

theorem runWire_iff (limits : Limits) (db final : Database) (clients : List ClientLog)
    (schedule : Schedule) (observations : List Observation) :
    runWire limits db clients schedule = some (observations, final) ↔
      wireReplay limits db clients schedule observations final := by
  simp [runWire, wireReplay, bind, Option.bind_eq_some_iff, interleave_iff, run_iff]

private theorem decodedSlots {limits : Limits} {client : Nat} {bytes : Bytes} {slots : List Slot}
    {calls : History Data.ClockedStore.Command} (h : Decodes limits client bytes slots calls) :
    calls.map Invocation.id = slots.map Slot.id := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

theorem decodeHistory_ids {limits : Limits} {clients : List ClientLog}
    {calls : History Data.ClockedStore.Command} (h : decodeHistory limits clients = some calls) :
    calls.map Invocation.id = clients.flatMap (fun log => log.slots.map Slot.id) := by
  have flatten {logs : List (History Data.ClockedStore.Command)}
      (decoded : clients.mapM (fun log =>
        if log.slots.Pairwise (fun first second => first.invoked < second.invoked) then
          decodeLog limits log.client log.bytes log.slots else none) = some logs) :
      logs.flatten.map Invocation.id = clients.flatMap (fun log => log.slots.map Slot.id) := by
    clear h
    induction clients generalizing logs with
    | nil =>
      simp [pure] at decoded
      subst logs
      rfl
    | cons log rest ih =>
      by_cases order : log.slots.Pairwise (fun first second => first.invoked < second.invoked)
      · simp only [List.mapM_cons, ite_eq_left order, bind, Option.bind_eq_some_iff, pure,
          Option.some.injEq] at decoded
        obtain ⟨head, parsed, tail, scanned, rfl⟩ := decoded
        have frames := (_root_.Silmaril.Servers.Redis.WireHistory.decodeLogWithAt_iff (ClockedArgv.decode_iff limits)
          log.client log.bytes log.slots head).mp parsed
        simp [decodedSlots frames, ih scanned]
      · simp [List.mapM_cons, order, bind, Option.bind] at decoded
  unfold decodeHistory at h
  obtain ⟨complete, completed, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold _root_.Silmaril.Servers.Redis.WireHistory.completeWithAt at completed
  split at completed
  · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at completed
    obtain ⟨logs, framed, rfl⟩ := completed
    exact flatten framed
  · cases completed

theorem wireReplay_order {limits : Limits} {db final : Database} {clients : List ClientLog}
    {schedule : Schedule} {observations : List Observation}
    (h : wireReplay limits db clients schedule observations final) :
    ∃ history order, decodeHistory limits clients = some history ∧
      SCOrder history order ∧ observations.filterMap (Event.call? ∘ Observation.event) = order ∧
      observations.map (Event.map (fun _ => ()) ∘ Observation.event) =
        schedule.map (Event.map fun _ => ()) := by
  obtain ⟨history, order, inputs, decoded, accepted, laidOut, replayed⟩ := h
  obtain ⟨calls, layout⟩ := interleaves_exact laidOut
  rw [← replay_events replayed] at calls layout
  refine ⟨history, order, decoded, (Trace.scSchedule_sound accepted).1, ?_, ?_⟩
  · simpa only [List.filterMap_map] using calls
  · simpa only [List.map_map] using layout

theorem wireReplay_ids {limits : Limits} {db final : Database} {clients : List ClientLog}
    {schedule : Schedule} {observations : List Observation}
    (h : wireReplay limits db clients schedule observations final) :
    ((observations.filterMap (Event.call? ∘ Observation.event)).map Invocation.id).Perm
      (clients.flatMap (fun log => log.slots.map Slot.id)) := by
  obtain ⟨history, order, decoded, ordered, exactOrder, _⟩ := wireReplay_order h
  rw [exactOrder, ← decodeHistory_ids decoded]
  exact ordered.2.1.map Invocation.id

end Silmaril.Proofs.Servers.Redis.WireHistory.Clocked

end
