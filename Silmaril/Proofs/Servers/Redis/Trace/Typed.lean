module

public import Silmaril.Servers.Redis.Trace.Typed.Defs
import all Silmaril.Servers.Redis.Data.Hash.Defs
import Silmaril.Servers.Redis.Data.AdmissibleHistory.Thms
import Silmaril.Servers.Redis.Trace.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.Trace.Typed

open Silmaril.Servers Silmaril.Servers.Redis
open Silmaril.Servers.Redis.Trace.Typed
open Silmaril.Servers.Redis.Trace.Typed.Internal
open Data (Response Limits)
open Data.AdmissibleHistory (Completed Outcome Request serialLog)

private theorem hash_execute (store : Data.Store) (key : Key) :
    Data.Hash.execute store (.hgetall key) = .error .wrongType ∨
      ∃ entries, Data.Hash.execute store (.hgetall key) =
        .ok (.permutation entries .pairs, store) := by
  cases found : store key with
  | none => exact .inr ⟨[], by simp [Data.Hash.execute, Data.Hash.readHash,
      Data.Hash.lookup, Data.Hash.entries, found]⟩
  | some value =>
    cases value with
    | hash hash => exact .inr ⟨hash.entries, by simp [Data.Hash.execute, Data.Hash.readHash,
        Data.Hash.lookup, Data.Hash.entries, found]⟩
    | _ => exact .inl (by simp [Data.Hash.execute, Data.Hash.readHash, Data.Hash.lookup, found])

private abbrev Flat (reply : Response) : Prop :=
  (∃ reason, reply = .error reason) ∨
    ∃ bytes : List Bytes, reply = .ok (.array (bytes.map Data.Reply.bulk))

private theorem pop_flat {store next : Data.Store} {key : Key} {count : Int}
    {members : List Bytes} {reply : Response} (bounds : 0 ≤ count ∧ count < 2 ^ 63)
    (stepped : Data.Sets.stepWith store (.spop key (some count)) members = some (reply, next)) :
    Flat reply := by
  have valid : ¬ (count < 0 ∨ (2 : Int) ^ 63 ≤ count) :=
    not_or.mpr ⟨not_lt.mpr bounds.1, not_le.mpr bounds.2⟩
  simp only [Int.reducePow] at valid
  cases read : Data.Sets.Internal.readMembers store key with
  | error reason =>
    simp [Data.Sets.stepWith, Data.Sets.Internal.execute, valid, read] at stepped
    exact .inl ⟨reason, stepped.1.symm⟩
  | ok set =>
    simp [Data.Sets.stepWith, Data.Sets.Internal.execute, valid, read,
      Data.Sets.Internal.sample] at stepped
    exact .inr ⟨members, stepped.2.1.symm⟩

private theorem step_sound {store next : Data.Store} {request : Request} {choice : Choice}
    {reply : Response} (limits : Limits)
    (stepped : stepWith store request choice = some (reply, next)) :
    Supported request ∧ Data.AdmissibleHistory.atomic limits store request reply next ∧ Flat reply := by
  unfold stepWith at stepped
  split at stepped
  next key order =>
    refine ⟨.hgetall key, ?_⟩
    change Data.Hash.atomic store (.hgetall key) reply next ∧ Flat reply
    rcases hash_execute store key with read | ⟨entries, read⟩
    · rw [read] at stepped
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj stepped)
      exact ⟨by simp [Data.Hash.atomic, read], .inl ⟨_, rfl⟩⟩
    · rw [read] at stepped
      change (if order.isPerm entries then _ else none) = some (reply, next) at stepped
      split at stepped
      next checked =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj stepped)
        refine ⟨?_, .inr ⟨order.flatMap (fun (field, value) => [field, value]), ?_⟩⟩
        · simp only [Data.Hash.atomic, read]
          exact ⟨_, rfl, ⟨order, List.isPerm_iff.mp checked, rfl⟩, trivial⟩
        · simp [Data.Hash.Projection.reply, List.map_flatMap]
      next => simp at stepped
  next key count members =>
    split at stepped
    next bounds =>
      exact ⟨.spop key count bounds.1 bounds.2, ⟨members, stepped⟩, pop_flat bounds stepped⟩
    next => simp at stepped
  next => simp at stepped

private theorem step_complete {limits : Limits} {store next : Data.Store} {request : Request}
    {reply : Response} (supported : Supported request)
    (legal : Data.AdmissibleHistory.atomic limits store request reply next) :
    ∃ choice, stepWith store request choice = some (reply, next) := by
  cases supported with
  | hgetall key =>
    change Data.Hash.atomic store (.hgetall key) reply next at legal
    rcases hash_execute store key with read | ⟨entries, read⟩
    · simp only [Data.Hash.atomic, read] at legal
      obtain ⟨rfl, rfl⟩ := legal
      exact ⟨.hashOrder [], by simp [stepWith, read]⟩
    · simp only [Data.Hash.atomic, read, Data.Hash.ReplySpec.Allows] at legal
      obtain ⟨_, rfl, ⟨order, permutation, rfl⟩, rfl⟩ := legal
      exact ⟨.hashOrder order, by simp [stepWith, read, List.isPerm_iff.mpr permutation]⟩
  | spop key count lower upper =>
    obtain ⟨members, realized⟩ := legal
    exact ⟨.sample members, by simpa only [stepWith, ite_eq_left (And.intro lower upper)] using realized⟩

private theorem bulkItems_eq {items : List Data.Reply} {bytes : List Bytes} :
    bulkItems? items = some bytes ↔ items = bytes.map Data.Reply.bulk := by
  induction items generalizing bytes with
  | nil => cases bytes <;> simp [bulkItems?]
  | cons item tail ih =>
    cases item <;> cases bytes <;> simp [bulkItems?, Option.map_eq_some_iff, ih, and_comm]

private theorem matches_sound {actual recorded : Response} (h : matchesReply actual recorded) :
    actual = recorded := by
  unfold matchesReply at h
  split at h
  next reason expected => simp_all
  next items expected =>
    split at h
    next bytes expectedBytes actualEq recordedEq =>
      obtain rfl : bytes = expectedBytes := of_decide_eq_true h
      rw [bulkItems_eq.mp actualEq, bulkItems_eq.mp recordedEq]
    next => simp at h
  next => simp at h

private theorem matches_self {reply : Response} (flat : Flat reply) : matchesReply reply reply := by
  rcases flat with ⟨reason, rfl⟩ | ⟨bytes, rfl⟩
  · simp [matchesReply]
  · have flattened : bulkItems? (bytes.map Data.Reply.bulk) = some bytes := bulkItems_eq.mpr rfl
    simp [matchesReply, flattened]

private theorem runOrder_sound {limits : Limits} {initial final : Data.Store}
    {recorded : Nat → Response} {order : History Request} {choices : List Choice}
    {log : List (State.Op Request Response)}
    (accepted : runOrder recorded initial order choices = some (log, final)) :
    (∀ call ∈ order, Supported call.command) ∧ choices.length = order.length ∧
      serialLog recorded order = log ∧
      (Data.AdmissibleHistory.atomic limits).machine.Run initial (State.opsHistory log) final := by
  induction order generalizing initial choices log with
  | nil =>
    cases choices <;> simp [runOrder] at accepted
    obtain ⟨rfl, rfl⟩ := accepted
    exact ⟨by simp, rfl, rfl, .nil _⟩
  | cons call tail ih =>
    cases choices with
    | nil => simp [runOrder] at accepted
    | cons choice choices =>
      cases step : stepWith initial call.command choice with
      | none => simp [runOrder, step] at accepted
      | some result =>
        obtain ⟨reply, next⟩ := result
        simp only [runOrder, step] at accepted
        split at accepted
        next checked =>
          cases rest : runOrder recorded next tail choices with
          | none => simp [rest] at accepted
          | some result =>
            obtain ⟨tailLog, ending⟩ := result
            simp [rest] at accepted
            obtain ⟨rfl, rfl⟩ := accepted
            obtain ⟨supported, atomic, _⟩ := step_sound limits step
            obtain ⟨tailSupported, length, tailEq, ran⟩ := ih rest
            refine ⟨?_, by simp [length], ?_, .cons atomic ran⟩
            · simpa using ⟨supported, tailSupported⟩
            · simp [serialLog, ← tailEq, matches_sound checked]
        next => simp at accepted

private theorem runOrder_complete {limits : Limits} {initial final : Data.Store}
    {recorded : Nat → Response} {order : History Request}
    (supported : ∀ call ∈ order, Supported call.command)
    (ran : (Data.AdmissibleHistory.atomic limits).machine.Run initial
      (State.opsHistory (serialLog recorded order)) final) :
    ∃ choices, runOrder recorded initial order choices = some (serialLog recorded order, final) := by
  induction order generalizing initial with
  | nil => cases ran; exact ⟨[], rfl⟩
  | cons call tail ih =>
    cases ran with
    | cons step rest =>
      obtain ⟨choice, chosen⟩ := step_complete (supported call (List.mem_cons_self ..)) step
      obtain ⟨choices, continuation⟩ := ih (fun call h => supported call (List.mem_cons_of_mem _ h)) rest
      have checked := matches_self (step_sound limits chosen).2.2
      exact ⟨choice :: choices, by simp [runOrder, chosen, checked, continuation, serialLog]⟩

theorem run_replay {limits : Limits} {bindings : List (Key × Data.Value)}
    {history : Completed Request Response} {schedule : List Nat}
    {log : List (State.Op Request Response)} {final : Data.Store} :
    (∃ choices, run bindings history schedule choices = some (log, final)) ↔
      (∀ call ∈ history.calls, Supported call.command) ∧
        Data.AdmissibleHistory.replay (Data.AdmissibleHistory.atomic limits)
          (initialStore bindings) (history, schedule) (log, final) := by
  constructor
  · rintro ⟨choices, accepted⟩
    cases decoded : Redis.Trace.scSchedule? history.calls schedule with
    | none => simp [Redis.Trace.Typed.run, decoded] at accepted
    | some order =>
      have orderPerm := (Redis.Trace.scSchedule_sound decoded).1.2.1
      obtain ⟨supported, _, logEq, ran⟩ := runOrder_sound (limits := limits)
        (by simpa [Redis.Trace.Typed.run, decoded] using accepted)
      exact ⟨fun call h => supported call (orderPerm.mem_iff.mpr h), order, decoded, logEq, ran⟩
  · rintro ⟨supported, order, decoded, rfl, ran⟩
    have orderPerm := (Redis.Trace.scSchedule_sound decoded).1.2.1
    obtain ⟨choices, accepted⟩ := runOrder_complete
      (fun call h => supported call (orderPerm.mem_iff.mp h)) ran
    exact ⟨choices, by simpa [Redis.Trace.Typed.run, decoded] using accepted⟩

theorem run_choice_count {bindings : List (Key × Data.Value)} {history : Completed Request Response}
    {schedule : List Nat} {choices : List Choice} {outcome : Outcome Request Response}
    (accepted : run bindings history schedule choices = some outcome) :
    schedule.length = history.calls.length ∧ choices.length = history.calls.length := by
  obtain ⟨log, final⟩ := outcome
  cases decoded : Redis.Trace.scSchedule? history.calls schedule with
  | none => simp [Redis.Trace.Typed.run, decoded] at accepted
  | some order =>
    obtain ⟨ordered, count⟩ := Redis.Trace.scSchedule_sound decoded
    obtain ⟨_, localCount, _, _⟩ := runOrder_sound (limits := Limits.default)
      (by simpa [Redis.Trace.Typed.run, decoded] using accepted)
    exact ⟨count, localCount.trans ordered.2.1.length_eq⟩

end Silmaril.Proofs.Servers.Redis.Trace.Typed
