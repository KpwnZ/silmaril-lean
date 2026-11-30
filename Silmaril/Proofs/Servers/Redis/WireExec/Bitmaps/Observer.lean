module

public import Silmaril.Servers.Redis.WireExec.Bitmaps.Defs
import Silmaril.Servers.Redis.Data.AdmissibleHistory.Thms
import Silmaril.Servers.Redis.Trace.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.WireExec.Bitmaps

open Silmaril.Servers
open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.WireExec.Bitmaps
open Data (Limits Response)
open Data.AdmissibleHistory (Completed serialLog)
open Data.TypedExec (ActionReply batchLog)

private theorem pair_order {α : Type} {order : List α} {first second : α}
    (perm : order.Perm [first, second]) : order = [first, second] ∨ order = [second, first] := by
  cases order with
  | nil => cases perm.length_eq
  | cons head tail =>
    have member := perm.mem_iff.mp (List.mem_cons_self ..)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact .inl (congrArg _ perm.cons_inv.eq_singleton)
    · have swapped := perm.trans (List.Perm.swap _ _ [])
      exact .inr (congrArg _ swapped.cons_inv.eq_singleton)

theorem observer_before_or_after {limits : Limits} {initial final : Data.Store}
    {history : Completed Action ActionReply} {choices : List Nat}
    {outer : List (State.Op Action ActionReply)} {client : Nat}
    {batch : WireExec.Batch Request} {observer : Invocation Action}
    {read : Request} {observation : Response} {replies : List Response}
    (calls : history.calls = [batch.call client, observer])
    (reads : observer.command = .command read)
    (readReply : history.reply observer.id = .command observation)
    (execReply : history.reply batch.exec.id = .exec replies)
    (readOnly : ∀ store next, WireHistory.Bitmaps.atomic limits store read observation next → next = store)
    (h : Data.AdmissibleHistory.replay (WireExec.Bitmaps.atomic limits) initial (history, choices) (outer, final)) :
    State.Legal (WireHistory.Bitmaps.atomic limits) initial (batchLog batch.fifo replies) final ∧
      ((outer = serialLog history.reply [observer, batch.call client] ∧
        WireHistory.Bitmaps.atomic limits initial read observation initial) ∨
       (outer = serialLog history.reply [batch.call client, observer] ∧
        WireHistory.Bitmaps.atomic limits final read observation final)) := by
  obtain ⟨_, _, _, _, legal⟩ := Data.AdmissibleHistory.replay_sound h
  obtain ⟨order, scheduled, identified, _⟩ := h
  have perm := (Trace.scSchedule_sound scheduled).1.2.1
  rw [calls] at perm
  have execTag : history.reply (batch.call client).id = .exec replies := execReply
  have execCommand : (batch.call client).command = .exec batch.fifo := rfl
  rcases pair_order perm with rfl | rfl
  · rw [← identified] at legal
    simp only [serialLog, List.map_cons, List.map_nil, State.Legal, WireExec.Bitmaps.atomic,
      Data.TypedExec.atomicWith, execTag, execCommand, readReply, reads] at legal
    obtain ⟨after, ⟨_, fifo⟩, ending, observed, rfl⟩ := legal
    obtain rfl := readOnly _ _ observed
    exact ⟨fifo, .inr ⟨identified.symm, observed⟩⟩
  · rw [← identified] at legal
    simp only [serialLog, List.map_cons, List.map_nil, State.Legal, WireExec.Bitmaps.atomic,
      Data.TypedExec.atomicWith, execTag, execCommand, readReply, reads] at legal
    obtain ⟨before, observed, ending, ⟨_, fifo⟩, rfl⟩ := legal
    obtain rfl := readOnly _ _ observed
    exact ⟨fifo, .inl ⟨identified.symm, observed⟩⟩

end Silmaril.Proofs.Servers.Redis.WireExec.Bitmaps
