module

public import Silmaril.Servers.Redis.WireHistory.Clocked.Overlap.Defs
import Silmaril.Servers.Redis.Data.ClockedStore.Thms
import Silmaril.Servers.Redis.WireHistory.Clocked.Thms
import Silmaril.Servers.Redis.WireHistory.Foundation.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.WireHistory.Clocked.Overlap

open Silmaril.Servers.Redis hiding Observation run
open _root_.Silmaril.Servers.Redis.WireHistory hiding Event wireReplay
open Silmaril.Servers.Redis.WireHistory.Clocked
open Silmaril.Servers
open Data (Limits)
open Data.ClockedStore (Database)
open Lifetime (Millis)
open Data.AdmissibleHistory (Completed serialLog)

theorem step_foundation (limits : Limits) (now : Millis) (store : Data.Store)
    (request : FoundationCall) :
    Data.ClockedStore.step limits (Database.ofStore now store) request.toClocked =
      let (reply, next) := Data.step limits store request.toData
      (reply.mapError Data.ClockedStore.Error.data, Database.ofStore now next) := by
  cases request with
  | value key command => exact Data.ClockedStore.stepValue_ofStore limits now store key command
  | del key more => exact Data.ClockedStore.stepDel_ofStore limits now store key more

private theorem sample_ofStore (now : Millis) (store : Data.Store) (key : Key) :
    (Database.ofStore now store).sample key = Database.ofStore now store := by
  unfold Database.sample Database.cleanup Database.write Database.ofStore
  congr 1
  funext probe
  by_cases eq : probe = key
  · subst probe
    cases h : store key <;> simp [h]
  · simp [eq]

theorem replay_foundation {limits : Limits} {now : Millis} {store : Data.Store}
    {inputs : List FoundationInput} {observations : List Observation} {final : Database}
    (h : Replay limits (Database.ofStore now store) (inputs.map FoundationInput.toClocked)
      observations final) :
    ∃ next, final = Database.ofStore final.now next ∧
      State.Legal (Foundation.observedStep limits) store (foundationLog inputs observations) next ∧
      (foundationLog inputs observations).map (fun op => (op.id, op.req)) =
        (foundationOrder inputs).schedule := by
  induction inputs generalizing now store observations with
  | nil =>
    cases h
    exact ⟨store, rfl, rfl, rfl⟩
  | cons input inputs ih =>
    cases input with
    | call call =>
      cases h with
      | cons atomic tail =>
        cases atomic with
        | call stepped =>
          change Data.ClockedStore.step limits (Database.ofStore now store) call.command.toClocked = _ at stepped
          rw [step_foundation] at stepped
          cases handled : Data.step limits store call.command.toData with
          | mk reply updated =>
            rw [handled] at stepped
            cases stepped
            obtain ⟨next, ending, legal, ordered⟩ := ih tail
            refine ⟨next, ending, ?_, ?_⟩
            · have transition := (Foundation.foundation_step_iff limits store updated
                  call.command.toData reply).mpr handled
              cases reply <;> exact ⟨updated, transition, legal⟩
            · cases reply <;>
                change (call.id, Foundation.ofFoundation call.command.toData) :: _ =
                  (call.id, Foundation.ofFoundation call.command.toData) :: (foundationOrder inputs).schedule <;>
                rw [← ordered] <;> rfl
    | advance latest =>
      cases h with
      | cons atomic tail =>
        cases atomic with
        | advance le =>
          have advanced : (Database.ofStore now store).advance latest = Database.ofStore latest store :=
            ite_eq_left le
          rw [advanced] at tail
          obtain ⟨next, ending, legal, ordered⟩ := ih tail
          exact ⟨next, ending, legal, ordered⟩
    | sample key =>
      cases h with
      | cons atomic tail =>
        cases atomic
        rw [sample_ofStore] at tail
        obtain ⟨next, ending, legal, ordered⟩ := ih tail
        exact ⟨next, ending, legal, ordered⟩

private theorem legal_run {handler : State.Atomic Data.Store Foundation.Request Data.Response}
    {store next : Data.Store} {log : List (State.Op Foundation.Request Data.Response)}
    (h : State.Legal handler store log next) :
    handler.machine.Run store (State.opsHistory log) next := by
  induction log generalizing store with
  | nil => exact h ▸ .nil _
  | cons op rest ih =>
    obtain ⟨_, stepped, legal⟩ := h
    exact .cons stepped (ih legal)

private theorem serialLog_for {reply : Nat → Data.Response}
    {order : History Foundation.Request} {log : List (State.Op Foundation.Request Data.Response)}
    (exactOrder : log.map (fun op => (op.id, op.req)) = order.schedule)
    (recorded : MatchesReplies reply log) : serialLog reply order = log := by
  have restored :
      (order.schedule.map fun pair => (⟨pair.1, pair.2, reply pair.1⟩ :
        State.Op Foundation.Request Data.Response)) = serialLog reply order := by
    simp [serialLog, History.schedule, List.map_map, Function.comp_def]
  rw [← restored, ← exactOrder, List.map_map]
  conv_rhs => rw [← List.map_id log]
  apply List.map_congr_left
  rintro ⟨id, req, resp⟩ member
  exact congrArg (State.Op.mk id req) (recorded _ member).symm

theorem foundation_wireReplay {limits : Limits} {now : Millis} {store : Data.Store}
    {clients : List ClientLog} {schedule : Schedule} {inputs : List FoundationInput}
    {observations : List Observation} {final : Database} {reply : Nat → Data.Response}
    {history : Completed Foundation.Request Data.Response}
    (clocked : wireReplay limits (Database.ofStore now store) clients schedule observations final)
    (typed : observations.map Observation.event = inputs.map FoundationInput.toClocked)
    (clean : Foundation.complete clients reply = some history)
    (ordered : Trace.scSchedule? history.calls (schedule.filterMap Event.call?) =
      some (foundationOrder inputs))
    (recorded : MatchesReplies reply (foundationLog inputs observations)) :
    final = Database.ofStore final.now final.store ∧
      Foundation.wireReplay limits store clients reply (schedule.filterMap Event.call?)
        (foundationLog inputs observations, final.store) := by
  obtain ⟨_, _, actual, _, _, _, replayed⟩ := clocked
  have same := (replay_events replayed).symm.trans typed
  rw [same] at replayed
  obtain ⟨next, ending, legal, exactOrder⟩ := replay_foundation replayed
  have stores : final.store = next := by
    rw [ending]
    funext key
    change ((next key).map _).map _ = next key
    cases next key <;> rfl
  refine ⟨by rwa [stores], ?_⟩
  rw [stores, Foundation.wireReplay_iff limits store clients reply _ _ clean]
  rw [Foundation.observedStep_eq] at legal
  refine ⟨foundationOrder inputs, ordered, ?_, legal_run legal⟩
  have sameReply : history.reply = reply := by
    unfold Foundation.complete completeWith completeWithAt at clean
    split at clean
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at clean
      obtain ⟨_, _, rfl⟩ := clean
      rfl
    · cases clean
  rw [sameReply]
  exact serialLog_for exactOrder recorded

end Silmaril.Proofs.Servers.Redis.WireHistory.Clocked.Overlap

end
