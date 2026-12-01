module

public import Silmaril.Servers.Redis.ClockedTransaction.Defs
import Silmaril.Servers.Redis.ClockedSession.Thms
import Silmaril.Servers.Redis.ClockedSession.Wire.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.ClockedTransaction

open Silmaril.Servers.Redis hiding Reply Observation run
open Silmaril.Servers.Redis.ClockedSession (Server)
open Silmaril.Servers.Redis.ClockedTransaction
open Silmaril.Servers.Redis.Data (Limits)
open Silmaril.Servers.Redis.Lifetime (Millis)

theorem runBatch_iff (limits : Limits) (client : Nat) (s final : Server)
    (fifo : History Handler) (slots : List ExecutedSlot) :
    runBatch limits client s fifo = (slots, final) ↔ BatchReplay limits client s fifo slots final := by
  constructor
  · induction fifo generalizing s slots final with
    | nil =>
      rintro ⟨rfl⟩
      exact .nil
    | cons origin fifo ih =>
      intro eq
      cases one : execute limits s client origin.command with
      | mk reply next =>
        cases rest : runBatch limits client next fifo with
        | mk tail ending =>
          simp only [runBatch, one, rest] at eq
          cases eq
          exact .cons one (ih _ _ _ rest)
  · intro replay
    induction replay with
    | nil => rfl
    | cons one _ ih => simp only [runBatch, one, ih]

theorem execute_now (limits : Limits) (s : Server) (client : Nat) (handler : Handler) :
    (execute limits s client handler).2.now = s.now := by
  cases handler <;> rfl

theorem execute_other_connection (limits : Limits) (s : Server) (client other : Nat)
    (handler : Handler) (different : other ≠ client) :
    (execute limits s client handler).2.session.connections other = s.session.connections other := by
  cases handler with
  | session request =>
    cases request with
    | session command => exact ClockedSession.command_other_connection limits s ⟨client, command⟩ different
    | handlerError => rfl
  | invalidRangeInteger | invalidScoreBound => rfl

theorem execute_other_database (limits : Limits) (s : Server) (client db : Nat)
    (handler : Handler) (different : db ≠ (s.session.connections client).db) :
    (execute limits s client handler).2.database db = s.database db := by
  cases handler with
  | session request =>
    cases request with
    | session command => exact ClockedSession.command_other_database limits s ⟨client, command⟩ different
    | handlerError => rfl
  | invalidRangeInteger | invalidScoreBound => rfl

theorem batch_origins {limits : Limits} {client : Nat} {s final : Server} {fifo : History Handler}
    {slots : List ExecutedSlot} (h : BatchReplay limits client s fifo slots final) :
    slots.map ExecutedSlot.origin = fifo := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem batch_now {limits : Limits} {client : Nat} {s final : Server} {fifo : History Handler}
    {slots : List ExecutedSlot} (h : BatchReplay limits client s fifo slots final) :
    final.now = s.now ∧ ∀ slot ∈ slots, slot.after.now = s.now := by
  induction h with
  | nil => simp
  | @cons start next final origin reply fifo slots one tail ih =>
    have same := execute_now limits start client origin.command
    rw [one] at same
    refine ⟨ih.1.trans same, ?_⟩
    intro slot mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact same
    · exact (ih.2 slot mem).trans same

theorem batch_peer {limits : Limits} {client other : Nat} {s final : Server} {fifo : History Handler}
    {slots : List ExecutedSlot} (h : BatchReplay limits client s fifo slots final)
    (different : other ≠ client) :
    final.session.connections other = s.session.connections other ∧
      ∀ slot ∈ slots, slot.after.session.connections other = s.session.connections other := by
  induction h with
  | nil => simp
  | @cons start next final origin reply fifo slots one tail ih =>
    have same := execute_other_connection limits start client other origin.command different
    rw [one] at same
    refine ⟨ih.1.trans same, ?_⟩
    intro slot mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact same
    · exact (ih.2 slot mem).trans same

private theorem dispatchUsing_congr (limits : Limits) (s : State) (call : Invocation Action)
    (a b : Server → History Handler → List ExecutedSlot × Server)
    (agrees : ∀ fifo, execFIFO call.command (s.queues call.client) = some fifo →
      a s.server fifo = b s.server fifo) :
    dispatchUsing limits s call a = dispatchUsing limits s call b := by
  cases action : call.command <;> cases queue : s.queues call.client <;>
    simp [dispatchUsing, action, queue, toRequest, Transaction.Dispatch.stepWith]
  case exec.multi rev dirty =>
    cases dirty <;> simp [agrees, execFIFO, action, queue] at *

private theorem dispatch_iff (limits : Limits) (s : State) (call : Invocation Action)
    (reply : Reply) (slots : List ExecutedSlot) (next : State) :
    dispatch limits s call = (reply, slots, next) ↔
      ∃ batch, BatchResult limits s call batch ∧
        dispatchUsing limits s call (fun _ _ => batch) = (reply, slots, next) := by
  constructor
  · intro h
    cases ready : execFIFO call.command (s.queues call.client) with
    | none =>
      refine ⟨_, .other ready, ?_⟩
      rw [← h, dispatch]
      exact dispatchUsing_congr limits s call _ _ (by simp [ready])
    | some fifo =>
      cases eval : runBatch limits call.client s.server fifo with
      | mk results after =>
        refine ⟨_, .exec ready ((runBatch_iff ..).mp eval), ?_⟩
        rw [← h, dispatch]
        apply dispatchUsing_congr
        intro other eq
        rw [ready] at eq
        cases eq
        exact eval.symm
  · rintro ⟨batch, result, h⟩
    rw [← h, dispatch]
    apply dispatchUsing_congr
    intro fifo eq
    cases result with
    | other none => rw [none] at eq; cases eq
    | exec ready replay =>
      rw [eq] at ready
      cases ready
      exact (runBatch_iff ..).mpr replay

theorem runStep_iff (limits : Limits) (s next : State) (event : Input)
    (reply : Option Reply) (slots : List ExecutedSlot) :
    runStep limits s event = some (reply, slots, next) ↔ Atomic limits s event reply slots next := by
  constructor
  · intro h
    cases event with
    | call call =>
      cases eval : dispatch limits s call with
      | mk response rest =>
        rcases rest with ⟨results, ending⟩
        simp only [runStep, eval] at h
        cases h
        obtain ⟨_, result, eq⟩ := (dispatch_iff ..).mp eval
        exact .call result eq
    | advance now =>
      by_cases ordered : s.server.now.val ≤ now.val
      · simp only [runStep, ordered, ite_true] at h
        cases h
        exact .advance ordered
      · simp [runStep, ordered] at h
    | sample db key =>
      cases h
      exact .sample
  · intro h
    cases h with
    | call batch uses =>
      rw [runStep, (dispatch_iff ..).mpr ⟨_, batch, uses⟩]
    | advance ordered => simp [runStep, ordered]
    | sample => rfl

theorem run_iff (limits : Limits) (s final : State) (events : List Input)
    (log : List Observation) :
    run limits s events = some (log, final) ↔ Replay limits s events log final := by
  constructor
  · induction events generalizing s log final with
    | nil =>
      rintro ⟨rfl⟩
      exact .nil
    | cons event events ih =>
      simp only [run, bind, Option.bind_eq_some_iff, pure, Option.some.injEq]
      rintro ⟨⟨reply, slots, next⟩, one, ⟨tail, ending⟩, rest, eq⟩
      cases eq
      exact .cons ((runStep_iff ..).mp one) (ih _ _ _ rest)
  · intro h
    induction h with
    | nil => rfl
    | cons one _ ih => simp [run, (runStep_iff ..).mpr one, ih]

theorem dispatch_exec (limits : Limits) (s : State) (call : Invocation Action)
    (rev : History Handler)
    (action : call.command = .exec) (queue : s.queues call.client = .multi rev false) :
    dispatch limits s call =
      let (slots, next) := runBatch limits call.client s.server rev.reverse
      (.exec (slots.map ExecutedSlot.reply), slots,
        ⟨next, fun client => if client = call.client then .idle else s.queues client⟩) := by
  simp [dispatch, dispatchUsing, toRequest, Transaction.Dispatch.stepWith, action, queue]

theorem dispatch_closes (limits : Limits) (s : State) (call : Invocation Action)
    (closes : Closes call.command) : (dispatch limits s call).2.2.queues call.client = .idle := by
  cases action : call.command <;> cases queue : s.queues call.client <;>
    simp [Closes, action] at closes <;>
    simp [dispatch, dispatchUsing, toRequest, Transaction.Dispatch.stepWith, action, queue, closes]
  case exec.multi rev dirty => cases dirty <;> simp

theorem dispatch_no_batch (limits : Limits) (s : State) (call : Invocation Action)
    (notExecutes : execFIFO call.command (s.queues call.client) = none) :
    (dispatch limits s call).2.1 = [] := by
  cases action : call.command <;> cases queue : s.queues call.client <;>
    simp [dispatch, dispatchUsing, toRequest, Transaction.Dispatch.stepWith, action, queue]
  case exec.multi rev dirty =>
    cases dirty <;> simp [execFIFO, action, queue] at notExecutes ⊢
  all_goals split <;> rfl

theorem dispatch_queue (limits : Limits) (s : State) (call : Invocation Action) (client : Nat) :
    (dispatch limits s call).2.2.queues client = queueFrame client (s.queues client) (.call call) := by
  by_cases same : client = call.client
  · subst client
    cases action : call.command <;> cases queue : s.queues call.client <;>
      simp [dispatch, dispatchUsing, queueFrame, toRequest, Transaction.Dispatch.stepWith, action, queue]
    case command.multi handler rev dirty => cases dirty <;> rfl
    case exec.multi rev dirty => cases dirty <;> rfl
    all_goals split <;> rfl
  · simp [dispatch, dispatchUsing, queueFrame, same]

theorem replay_queue {limits : Limits} {s final : State} {events : List Input}
    {log : List Observation} (h : Replay limits s events log final) (client : Nat) :
    final.queues client = events.foldl (queueFrame client) (s.queues client) := by
  induction h with
  | nil => rfl
  | cons one _ ih =>
    rw [ih, List.foldl_cons]
    congr 1
    cases one with
    | call result uses =>
      have eq := (dispatch_iff ..).mpr ⟨_, result, uses⟩
      exact (congrArg (fun r : Reply × List ExecutedSlot × State => r.2.2.queues client) eq).symm.trans
        (dispatch_queue limits _ _ client)
    | advance | sample => rfl

theorem dispatch_peer (limits : Limits) (s : State) (call : Invocation Action) (other : Nat)
    (different : other ≠ call.client) :
    (dispatch limits s call).2.2.queues other = s.queues other ∧
    (dispatch limits s call).2.2.server.session.connections other = s.server.session.connections other := by
  constructor
  · simp [dispatch_queue, queueFrame, different]
  · cases action : call.command <;> cases queue : s.queues call.client <;>
      simp [dispatch, dispatchUsing, toRequest, Transaction.Dispatch.stepWith, action, queue]
    case command.idle handler => exact execute_other_connection _ _ _ _ handler different
    case command.multi handler rev dirty => cases dirty <;> rfl
    case exec.multi rev dirty =>
      cases dirty
      · exact (batch_peer ((runBatch_iff ..).mp rfl) different).1
      · rfl
    all_goals split <;> rfl

theorem dispatch_cold_close (limits : Limits) (s : State) (call : Invocation Action)
    (closes : Closes call.command) (noBatch : execFIFO call.command (s.queues call.client) = none) :
    (dispatch limits s call).2.1 = [] ∧ (dispatch limits s call).2.2.server = s.server := by
  refine ⟨dispatch_no_batch limits s call noBatch, ?_⟩
  cases action : call.command <;> cases queue : s.queues call.client <;>
    simp [Closes, action] at closes <;>
    simp [dispatch, dispatchUsing, toRequest, Transaction.Dispatch.stepWith, action, queue, closes]
  case exec.multi rev dirty => cases dirty <;> simp [execFIFO, action, queue] at noBatch ⊢

private theorem queueFrame_owner (client : Nat) (queue : Queue) (event : Input)
    (owned : ∀ origin ∈ retainedOrigins queue, (origin : Invocation Handler).client = client) :
    ∀ origin ∈ retainedOrigins (queueFrame client queue event), origin.client = client := by
  cases event with
  | advance | sample => exact owned
  | call call =>
    by_cases same : client = call.client
    · subst client
      cases action : call.command <;> cases queue <;>
        simp [queueFrame, action, toRequest, Transaction.Dispatch.stepWith, retainedOrigins,
          Transaction.Dispatch.Queue.markDirty] at owned ⊢
      case multi.multi => exact owned
      case command.multi handler rev dirty =>
        cases dirty <;> simp_all [Invocation.map]
      case exec.multi rev dirty => cases dirty <;> simp
      case rejected.idle reason => by_cases rejected : reason.aborts = true <;> simp [rejected]
      case rejected.multi reason rev dirty =>
        by_cases rejected : reason.aborts = true
        · simp [rejected]
        · simpa [rejected] using owned
    · simpa [queueFrame, same] using owned

private theorem fold_queue_owner (client : Nat) (queue : Queue) (events : List Input)
    (owned : ∀ origin ∈ retainedOrigins queue, (origin : Invocation Handler).client = client) :
    ∀ origin ∈ retainedOrigins (events.foldl (queueFrame client) queue), origin.client = client := by
  induction events generalizing queue with
  | nil => exact owned
  | cons event events ih => exact ih _ (queueFrame_owner client queue event owned)

theorem replay_queue_owner {limits : Limits} {initial : Server} {final : State} {events : List Input}
    {log : List Observation} (h : Replay limits (.start initial) events log final) (client : Nat) :
    ∀ origin ∈ retainedOrigins (final.queues client), (origin : Invocation Handler).client = client := by
  rw [replay_queue h client]
  exact fold_queue_owner client .idle events (by simp [retainedOrigins])

theorem exec_from_prefix {limits : Limits} {initial : Server} {prior : List Input}
    {log : List Observation} {mid : State} (h : Replay limits (.start initial) prior log mid)
    (call : Invocation Action) (action : call.command = .exec) (rev : History Handler)
    (clean : prior.foldl (queueFrame call.client) .idle = .multi rev false) :
    let (reply, slots, next) := dispatch limits mid call
    BatchReplay limits call.client mid.server rev.reverse slots next.server ∧
      slots.map ExecutedSlot.origin = rev.reverse ∧
      (∀ slot ∈ slots, slot.origin.client = call.client ∧ slot.after.now = mid.server.now) ∧
      reply = .exec (slots.map ExecutedSlot.reply) ∧ next.queues call.client = .idle ∧
      next.server.now = mid.server.now ∧
      (∀ other, other ≠ call.client → next.queues other = mid.queues other ∧
        next.server.session.connections other = mid.server.session.connections other) := by
  have queue : mid.queues call.client = .multi rev false := (replay_queue h call.client).trans clean
  rw [dispatch_exec limits mid call rev action queue]
  cases eval : runBatch limits call.client mid.server rev.reverse with
  | mk slots next =>
    have batch := (runBatch_iff ..).mp eval
    have clocks := batch_now batch
    refine ⟨batch, batch_origins batch, ?_, rfl, by simp, clocks.1, ?_⟩
    · intro slot mem
      have inFifo : slot.origin ∈ rev.reverse := by
        rw [← batch_origins batch]
        exact List.mem_map.mpr ⟨slot, mem, rfl⟩
      have inQueue : slot.origin ∈ retainedOrigins (mid.queues call.client) := by
        simpa [queue, retainedOrigins] using inFifo
      exact ⟨replay_queue_owner h call.client slot.origin inQueue, clocks.2 slot mem⟩
    · intro other different
      exact ⟨ite_eq_right different, (batch_peer batch different).1⟩

theorem execute_data (limits : Limits) {s : Server} (client : Nat)
    (command : Data.ClockedStore.Command) {db : Data.ClockedStore.Database}
    (selected : s.database (s.session.connections client).db = some db) :
    let (reply, next) := execute limits s client (.session (.session (.data command)))
    let (expected, after) := Data.ClockedStore.step limits db command
    (reply, next.database (s.session.connections client).db, next.session.connections) =
      (.session (.session (.data expected)), some after, s.session.connections) := by
  exact congrArg
    (fun r : ClockedSession.Reply × Option Data.ClockedStore.Database × (Nat → Session.Connection) =>
      (HandlerReply.session (.session r.1), r.2))
    (ClockedSession.command_data limits client command selected)

theorem execute_select_ok (limits : Limits) {s : Server} (wf : s.WellFormed)
    (client : Nat) (index : Int32) (nonneg : 0 ≤ index.toInt)
    (configured : index.toInt.toNat < s.session.dbCount) :
    execute limits s client (.session (.session (.select index))) =
      (.session (.session .ok), { s with session := s.session.select client index.toInt.toNat }) := by
  simp only [execute, ClockedSession.Wire.execute_select_ok limits wf client index nonneg configured]

theorem dispatch_dirty_command (limits : Limits) (s : State) (call : Invocation Action)
    (handler : Handler) (rev : History Handler)
    (action : call.command = .command handler) (dirty : s.queues call.client = .multi rev true) :
    let (reply, slots, next) := dispatch limits s call
    (reply, slots, next.server, next.queues call.client) = (.queued, [], s.server, .multi rev true) := by
  simp [dispatch, dispatchUsing, toRequest, Transaction.Dispatch.stepWith, action, dirty]

theorem dispatch_dirty_exec (limits : Limits) (s : State) (call : Invocation Action)
    (rev : History Handler)
    (action : call.command = .exec) (dirty : s.queues call.client = .multi rev true) :
    let (reply, slots, next) := dispatch limits s call
    (reply, slots, next.server, next.queues call.client) =
      (.error (.execAbort .previousErrors), [], s.server, .idle) := by
  simp [dispatch, dispatchUsing, toRequest, Transaction.Dispatch.stepWith, action, dirty]

theorem dispatch_bad_exec (limits : Limits) (s : State) (call : Invocation Action)
    (action : call.command = .rejected (.session (.transaction (.wrongArity .exec)))) :
    let (reply, slots, next) := dispatch limits s call
    (reply, slots, next.server, next.queues call.client) =
      (.error (.execAbort .wrongArity), [], s.server, .idle) := by
  simp [dispatch, dispatchUsing, toRequest, Transaction.Dispatch.stepWith, action, Rejection.aborts,
    SessionTransaction.Rejection.aborts, Transaction.Rejection.aborts]

theorem execute_select_outOfRange (limits : Limits) (s : Server) (client : Nat) (index : Int32)
    (invalid : index.toInt < 0 ∨ s.session.dbCount ≤ index.toInt.toNat) :
    execute limits s client (.session (.session (.select index))) =
      (.session (.session (.error .databaseOutOfRange)), s) := by
  simp only [execute, ClockedSession.Wire.execute, SessionTransaction.executeWith, Session.stepWith, invalid, ite_true]

end Silmaril.Proofs.Servers.Redis.ClockedTransaction
