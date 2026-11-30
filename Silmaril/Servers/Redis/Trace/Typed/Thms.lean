module

public import Silmaril.Servers.Redis.Trace.Typed.Defs
import Silmaril.Proofs.Servers.Redis.Trace.Typed
import Silmaril.Servers.Redis.Data.AdmissibleHistory.Thms

public section

namespace Silmaril.Servers.Redis.Trace.Typed

open Data (Response Limits)
open Data.AdmissibleHistory (Completed Outcome Request)

/-- Appending a binding acts as an ordinary logical store write on every key. -/
theorem initialStore_snoc (bindings : List (Key × Data.Value)) (key : Key) (value : Data.Value) :
    initialStore (bindings ++ [(key, value)]) = (initialStore bindings).write key (some value) := by
  funext lookup
  by_cases same : lookup = key
  · simp [initialStore, Data.Store.write, List.lookup_cons, same]
  · simp [initialStore, Data.Store.write, List.lookup_cons, same, beq_false_of_ne same]

/-- For a fixed schedule, successful local witnesses yield exactly the landed typed replay
outcomes on the supported fragment. The equality covers the whole log and final store. -/
theorem run_replay {limits : Limits} {bindings : List (Key × Data.Value)}
    {history : Completed Request Response} {schedule : List Nat}
    {log : List (State.Op Request Response)} {final : Data.Store} :
    (∃ choices, run bindings history schedule choices = some (log, final)) ↔
      (∀ call ∈ history.calls, Supported call.command) ∧
        Data.AdmissibleHistory.replay (Data.AdmissibleHistory.atomic limits)
          (initialStore bindings) (history, schedule) (log, final) :=
  Proofs.Servers.Redis.Trace.Typed.run_replay

/-- An accepted run explains the completed history with its exact replies and final store. -/
theorem run_sound {limits : Limits} {bindings : List (Key × Data.Value)}
    {history : Completed Request Response} {schedule : List Nat} {choices : List Choice}
    {log : List (State.Op Request Response)} {final : Data.Store}
    (accepted : run bindings history schedule choices = some (log, final)) :
    Data.AdmissibleHistory.admissible (Data.AdmissibleHistory.atomic limits)
      (initialStore bindings) history (log, final) :=
  Data.AdmissibleHistory.replay_sound (run_replay.mp ⟨choices, accepted⟩).2

/-- Every admissible outcome of a completed history in the fragment has successful schedule
indices and local witnesses, including for an empty history. -/
theorem run_complete {limits : Limits} {bindings : List (Key × Data.Value)}
    {history : Completed Request Response} {log : List (State.Op Request Response)}
    {final : Data.Store} (supported : ∀ call ∈ history.calls, Supported call.command)
    (admissible : Data.AdmissibleHistory.admissible (Data.AdmissibleHistory.atomic limits)
      (initialStore bindings) history (log, final)) :
    ∃ schedule choices, run bindings history schedule choices = some (log, final) := by
  obtain ⟨schedule, replayed⟩ := Data.AdmissibleHistory.replay_complete admissible
  exact ⟨schedule, run_replay.mpr ⟨supported, replayed⟩⟩

/-- Acceptance consumes one schedule index and one local witness per completed call. -/
theorem run_choice_count {bindings : List (Key × Data.Value)} {history : Completed Request Response}
    {schedule : List Nat} {choices : List Choice} {outcome : Outcome Request Response}
    (accepted : run bindings history schedule choices = some outcome) :
    schedule.length = history.calls.length ∧ choices.length = history.calls.length :=
  Proofs.Servers.Redis.Trace.Typed.run_choice_count accepted

end Silmaril.Servers.Redis.Trace.Typed
