module

public import Silmaril.Servers.Redis.ClockedSession.Overlap.Defs
import Silmaril.Servers.Redis.Data.ClockedStore.Thms
import Silmaril.Servers.Redis.Lifetime.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.ClockedSession.Overlap

open Silmaril.Servers.Redis hiding Command Reply Observation run
open Silmaril.Servers.Redis.ClockedSession
open Silmaril.Servers.Redis.ClockedSession.Overlap
open Data (Limits)
open Data.ClockedStore (Database)
open Lifetime (Millis)

private theorem init_write (entries next : Entries) :
    (Session.ServerState.init 1 entries).write 0 next = Session.ServerState.init 1 next := by
  simp only [Session.ServerState.write, Session.ServerState.init]
  congr
  funext db
  cases db <;> simp

private theorem runStep_b2 (limits : Limits) (db : Database) (event : B2Input) :
    runStep limits (ofB2 db) (liftB2 event) =
      (WireHistory.Clocked.runStep limits db event).map
        (fun (reply, next) => (reply.map .data, ofB2 next)) := by
  cases event with
  | call call =>
    let result := Data.ClockedStore.step limits db call.command
    change some (some (Session.Reply.data result.1),
      (⟨db.now, (Session.ServerState.init 1 db.entries).write 0 result.2.entries⟩ : Server)) =
        some (some (Session.Reply.data result.1), ofB2 result.2)
    rw [init_write]
    have clock := Data.ClockedStore.step_now limits db call.command
    exact congrArg (fun now => some (some (Session.Reply.data result.1), Server.init now 1 result.2.entries))
      clock.symm
  | advance now =>
    by_cases h : db.now.val ≤ now.val <;>
      simp [runStep, liftB2, ofB2, Server.init, WireHistory.Clocked.runStep, Database.advance, h]
  | sample key =>
    change some (none,
      (⟨db.now, (Session.ServerState.init 1 db.entries).write 0 (db.sample key).entries⟩ : Server)) =
        some (none, ofB2 (db.sample key))
    rw [init_write]
    rfl

theorem run_b2 (limits : Limits) (db : Database) (inputs : List B2Input) :
    run limits (ofB2 db) (inputs.map liftB2) =
      (WireHistory.Clocked.run limits db inputs).map
        (fun (log, final) => (log.map liftB2Observation, ofB2 final)) := by
  induction inputs generalizing db with
  | nil => rfl
  | cons event rest ih =>
    cases h : WireHistory.Clocked.runStep limits db event with
    | none => simp [run, runStep_b2, WireHistory.Clocked.run, h]
    | some result =>
      rcases result with ⟨reply, next⟩
      cases tail : WireHistory.Clocked.run limits next rest with
      | none => simp [run, runStep_b2, WireHistory.Clocked.run, h, ih, tail]
      | some result =>
        rcases result with ⟨log, final⟩
        simp [run, runStep_b2, WireHistory.Clocked.run, h, ih, tail, liftB2Observation]

private theorem write_ofSession (now : Millis) (s : Session.ServerState Store)
    (db : Nat) (store : Store) :
    (ofSession now (s.write db store)).session =
      (ofSession now s).session.write db
        (Data.ClockedStore.embedLifetime (Lifetime.Database.ofStore now store)).entries := by
  simp only [ofSession, Session.ServerState.write]
  congr
  funext other
  split <;> rfl

theorem command_ofSession (limits : Limits) (now : Millis) (s : Session.ServerState Store)
    (req : Session.Request Silmaril.Servers.Redis.Command) :
    (ofSession now s).command limits ⟨req.conn, liftCommand req.command⟩ =
      let (reply, next) := Session.step s req
      (liftReply reply, ofSession now next) := by
  rcases req with ⟨conn, cmd⟩
  cases cmd with
  | select index =>
    by_cases bound : index.toInt < 0 ∨ s.dbCount ≤ index.toNatClampNeg
    · simp [Server.command, liftCommand, Session.stepWith, ofSession, liftReply, bound]
    · cases hd : s.databases index.toNatClampNeg <;>
      simp [Server.command, liftCommand, Session.stepWith, ofSession, liftReply, bound, hd,
        Session.ServerState.select]
  | ping msg => cases msg <;> rfl
  | echo _ => rfl
  | data command =>
    cases h : s.databases (s.connections conn).db with
    | none => simp [Server.command, liftCommand, Session.stepWith, ofSession, h, liftReply]
    | some store =>
      have hc := Data.ClockedStore.stepCore_agrees limits (Lifetime.Database.ofStore now store) command
      rw [show Lifetime.stepCore (Lifetime.Database.ofStore now store) command =
        Lifetime.step (Lifetime.Database.ofStore now store) (.core command) from rfl,
        Lifetime.step_core_ofStore] at hc
      change Data.ClockedStore.step limits
        ⟨now, (Data.ClockedStore.embedLifetime (Lifetime.Database.ofStore now store)).entries⟩
        (.ofCore command) = _ at hc
      have left : (ofSession now s).command limits ⟨conn, .data (.ofCore command)⟩ =
          (liftReply (.data (Silmaril.Servers.Redis.step store command).1),
            ofSession now (s.write (s.connections conn).db (Silmaril.Servers.Redis.step store command).2)) := by
        have mapped : (ofSession now s).session.databases (s.connections conn).db =
            some (Data.ClockedStore.embedLifetime (Lifetime.Database.ofStore now store)).entries := by
          simp [ofSession, h]
        have selected : ((ofSession now s).session.connections conn).db =
            (s.connections conn).db := rfl
        have snapshot : (ofSession now s).now = now := rfl
        simp only [Server.command, Session.stepWith, selected, mapped, snapshot,
          handle, hc, liftReply]
        rw [← write_ofSession]
        rfl
      have right : Session.step s ⟨conn, .data command⟩ =
          (.data (Silmaril.Servers.Redis.step store command).1,
            s.write (s.connections conn).db (Silmaril.Servers.Redis.step store command).2) := by
        simp [Session.stepWith, h]
      rw [right]
      exact left

private theorem sample_ofSession (now : Millis) (s : Session.ServerState Store)
    (db : Nat) (key : Key) : (ofSession now s).sample db key = ofSession now s := by
  cases h : s.databases db with
  | none => simp [Server.sample, Server.database, ofSession, h]
  | some store =>
    have entries :
        ((Data.ClockedStore.embedLifetime (Lifetime.Database.ofStore now store)).sample key).entries =
          (Data.ClockedStore.embedLifetime (Lifetime.Database.ofStore now store)).entries := by
      funext other
      by_cases same : other = key
      · subst other
        cases keyValue : store key <;>
          simp [Data.ClockedStore.embedLifetime, Lifetime.Database.ofStore, Database.sample,
            Database.cleanup, Database.write, Lifetime.deadlineExpired, keyValue]
      · simp [Database.sample, Database.cleanup, Database.write, same]
    simp only [Server.sample, Server.database, ofSession, h, Option.map_some]
    change { ofSession now s with session := ((ofSession now s).session.write db
      ((Data.ClockedStore.embedLifetime (Lifetime.Database.ofStore now store)).sample key).entries) } =
      ofSession now s
    have sameWrite : s.write db store = s := by
      cases s
      simp only [Session.ServerState.write, Session.ServerState.mk.injEq, true_and, and_true]
      funext other
      by_cases same : other = db
      · subst other
        simpa using h.symm
      · simp [same]
    rw [entries, ← write_ofSession, sameWrite]

private theorem session_cons (s : Session.ServerState Store) (id : Nat)
    (req : Session.Request Silmaril.Servers.Redis.Command)
    (rest : List (Nat × Session.Request Silmaril.Servers.Redis.Command)) :
    Session.run s ((id, req) :: rest) =
      let (reply, next) := Session.step s req
      let (log, final) := Session.run next rest
      (⟨id, req, reply⟩ :: log, final) := rfl

theorem run_legacy (limits : Limits) (now : Millis) (s : Session.ServerState Store)
    (tape : List LegacyInput) (ordered : ClockOrdered now tape) :
    ∃ log final,
      run limits (ofSession now s) (tape.map liftLegacy) = some (log, final) ∧
      let (legacyLog, legacyFinal) := Session.run s (legacySchedule tape)
      clientReplies log = legacyLog.map (fun op => (op.id, liftReply op.resp)) ∧
        final = ofSession final.now legacyFinal := by
  induction tape generalizing now s with
  | nil => exact ⟨[], ofSession now s, rfl, rfl, rfl⟩
  | cons event rest ih =>
    cases event with
    | call call =>
      obtain ⟨reply, next, stepEq⟩ : ∃ reply next,
          Session.step s ⟨call.client, call.command⟩ = (reply, next) :=
        ⟨_, _, rfl⟩
      obtain ⟨log, final, runEq, replies, after⟩ := ih now next ordered
      let obs : Observation := ⟨liftLegacy (.call call), some (liftReply reply), ofSession now next⟩
      refine ⟨obs :: log, final, ?_, ?_, ?_⟩
      · have commandEq := command_ofSession limits now s ⟨call.client, call.command⟩
        simp [run, runStep, liftLegacy, Invocation.map, commandEq, stepEq, runEq, obs]
      · change (call.id, liftReply reply) :: clientReplies log =
          List.map (fun op => (op.id, liftReply op.resp))
            ((Session.run s (legacySchedule (.call call :: rest))).1)
        have schedule : legacySchedule (.call call :: rest) =
            (call.id, ⟨call.client, call.command⟩) :: legacySchedule rest := rfl
        rw [schedule, session_cons, stepEq]
        simp only [List.map_cons, replies]
      · change final = ofSession final.now (Session.run s (legacySchedule (.call call :: rest))).2
        have schedule : legacySchedule (.call call :: rest) =
            (call.id, ⟨call.client, call.command⟩) :: legacySchedule rest := rfl
        rw [schedule, session_cons, stepEq]
        exact after
    | advance time =>
      obtain ⟨log, final, runEq, replies, after⟩ := ih time s ordered.2
      let obs : Observation := ⟨.advance time, none, ofSession time s⟩
      exact ⟨obs :: log, final,
        by
          change run limits (ofSession now s) (.advance time :: rest.map liftLegacy) = _
          rw [run]
          have stepEq : runStep limits (ofSession now s) (.advance time) =
              some (none, ofSession time s) := by
            change (if now.val ≤ time.val then some (none, ofSession time s) else none) = _
            exact ite_eq_left ordered.1
          simp [stepEq, runEq, obs],
        replies, after⟩
    | sample db key =>
      obtain ⟨log, final, runEq, replies, after⟩ := ih now s ordered
      let obs : Observation := ⟨.sample db key, none, ofSession now s⟩
      exact ⟨obs :: log, final,
        by simp [run, runStep, liftLegacy, sample_ofSession, runEq, obs],
        replies, after⟩

end Silmaril.Proofs.Servers.Redis.ClockedSession.Overlap
