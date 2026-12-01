module

public import Silmaril.Servers.Redis.ClockedSession.Defs
import Silmaril.Servers.Redis.Session.Thms
import Silmaril.Servers.Redis.Data.ClockedStore.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.ClockedSession

open Silmaril.Servers.Redis hiding Command Reply Observation run
open Silmaril.Servers.Redis.ClockedSession
open Data (Limits)
open Data.ClockedStore (Database)
open Lifetime (Millis)

theorem init_wellFormed (now : Millis) (entries : Entries) {count : Nat}
    (positive : 0 < count) (bounded : count ≤ 2147483647) :
    (Server.init now count entries).WellFormed :=
  Session.init_wellFormed entries positive bounded

theorem command_ne_missingStore (limits : Limits) {s : Server} (h : s.WellFormed)
    (req : Request) (db : Nat) : (s.command limits req).1 ≠ .error (.missingStore db) :=
  Session.step_ne_missingStore (handle limits s.now) h req db

theorem command_other_database (limits : Limits) (s : Server) (req : Request) {db : Nat}
    (h : db ≠ (s.session.connections req.conn).db) :
    (s.command limits req).2.database db = s.database db := by
  unfold Server.database Server.command
  rw [Session.step_other_database _ s.session req h]

theorem command_other_connection (limits : Limits) (s : Server) (req : Request) {conn : Nat}
    (h : conn ≠ req.conn) :
    (s.command limits req).2.session.connections conn = s.session.connections conn :=
  Session.step_other_connection (handle limits s.now) s.session req h

theorem command_select_databases (limits : Limits) (s : Server) (conn : Nat) (index : Int32) :
    (s.command limits ⟨conn, .select index⟩).2.session.databases = s.session.databases :=
  Session.step_select_preserves_databases (handle limits s.now) s.session conn index

theorem command_select_error (limits : Limits) (s : Server) (conn : Nat) (index : Int32)
    {error : Session.ExecutionError} (h : (s.command limits ⟨conn, .select index⟩).1 = .error error) :
    (s.command limits ⟨conn, .select index⟩).2 = s := by
  simp only [Server.command, Session.stepWith] at h ⊢
  by_cases bounds : index.toInt < 0 ∨ s.session.dbCount ≤ index.toNatClampNeg
  · simp [bounds]
  · by_cases present : (s.session.databases index.toNatClampNeg).isSome = true
    · simp [bounds, present] at h
    · simp [bounds, present]

theorem command_data (limits : Limits) {s : Server} (conn : Nat)
    (cmd : Data.ClockedStore.Command) {db : Database}
    (h : s.database (s.session.connections conn).db = some db) :
    let (reply, next) := s.command limits ⟨conn, .data cmd⟩
    let (expected, after) := Data.ClockedStore.step limits db cmd
    (reply, next.database (s.session.connections conn).db, next.session.connections) =
      (.data expected, some after, s.session.connections) := by
  cases he : s.session.databases (s.session.connections conn).db with
  | none => simp [Server.database, he] at h
  | some entries =>
    have hd : (⟨s.now, entries⟩ : Database) = db := by simpa [Server.database, he] using h
    subst db
    cases hs : Data.ClockedStore.step limits ⟨s.now, entries⟩ cmd with
    | mk response after =>
      have clock : after.now = s.now := by
        simpa only [hs] using Data.ClockedStore.step_now limits ⟨s.now, entries⟩ cmd
      cases after with
      | mk now entries' =>
        change now = s.now at clock
        subst now
        simp [Server.command, handle, Server.database, Session.stepWith, Session.ServerState.write, he, hs]

theorem sample_database (s : Server) (db : Nat) (key : Key) :
    (s.sample db key).database db = (s.database db).map (·.sample key) := by
  cases he : s.session.databases db <;>
    simp [Server.sample, Server.database, he, Session.ServerState.write,
      Database.sample, Database.cleanup, Database.write]

theorem sample_other_database (s : Server) (target : Nat) (key : Key) {db : Nat}
    (h : db ≠ target) : (s.sample target key).database db = s.database db := by
  unfold Server.sample
  split
  · rfl
  · simp [Server.database, Session.ServerState.write, h]

private theorem sample_wellFormed {s : Server} (wellFormed : s.WellFormed) (db : Nat) (key : Key) :
    (s.sample db key).WellFormed := by
  unfold Server.sample
  cases hd : s.session.databases db with
  | none => simpa [Server.database, hd] using wellFormed
  | some entries =>
    have valid : db < s.session.dbCount := (wellFormed.2.2.1 db).1 (by simp [hd])
    simp only [Server.database, hd, Option.map_some]
    refine ⟨wellFormed.1, wellFormed.2.1, ?_, wellFormed.2.2.2⟩
    intro other
    by_cases same : other = db
    · subst other
      simp [Session.ServerState.write, valid]
    · simpa [Session.ServerState.write, same] using wellFormed.2.2.1 other

theorem runStep_preserves {limits : Limits} {s next : Server} {event : Input} {reply : Option Reply}
    (h : runStep limits s event = some (reply, next)) (wellFormed : s.WellFormed) :
    next.WellFormed ∧ s.now.val ≤ next.now.val := by
  cases event with
  | call call =>
    simp only [runStep, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact ⟨Session.step_preserves_wellFormed (handle limits s.now) wellFormed _, Nat.le_refl _⟩
  | advance now =>
    simp only [runStep] at h
    split at h
    · rename_i le
      cases h
      exact ⟨wellFormed, le⟩
    · contradiction
  | sample db key =>
    cases h
    refine ⟨sample_wellFormed wellFormed db key, ?_⟩
    unfold Server.sample
    split <;> exact Nat.le_refl _

theorem run_preserves {limits : Limits} {s final : Server} {inputs : List Input}
    {log : List Observation} (h : run limits s inputs = some (log, final))
    (wellFormed : s.WellFormed) : final.WellFormed ∧ s.now.val ≤ final.now.val := by
  induction inputs generalizing s log with
  | nil =>
    cases h
    exact ⟨wellFormed, Nat.le_refl _⟩
  | cons event rest ih =>
    cases stepEq : runStep limits s event with
    | none => simp [run, stepEq] at h
    | some pair =>
      rcases pair with ⟨reply, next⟩
      cases tailEq : run limits next rest with
      | none => simp [run, stepEq, tailEq] at h
      | some pair =>
        rcases pair with ⟨tail, ending⟩
        simp [run, stepEq, tailEq] at h
        rcases h with ⟨rfl, rfl⟩
        have first := runStep_preserves stepEq wellFormed
        have rest := ih tailEq first.1
        exact ⟨rest.1, Nat.le_trans first.2 rest.2⟩

end Silmaril.Proofs.Servers.Redis.ClockedSession
