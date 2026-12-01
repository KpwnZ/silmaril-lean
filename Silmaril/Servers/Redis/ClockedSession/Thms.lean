module

public import Silmaril.Servers.Redis.ClockedSession.Defs
import Silmaril.Proofs.Servers.Redis.ClockedSession.Basic

public section

namespace Silmaril.Servers.Redis.ClockedSession

open Data (Limits)
open Data.ClockedStore (Database)
open Lifetime (Millis)

theorem init_wellFormed (now : Millis) (entries : Entries) {count : Nat}
    (positive : 0 < count) (bounded : count ≤ 2147483647) :
    (Server.init now count entries).WellFormed :=
  Proofs.Servers.Redis.ClockedSession.init_wellFormed now entries positive bounded

theorem init_connection (now : Millis) (count : Nat) (entries : Entries) (conn : Nat) :
    ((Server.init now count entries).session.connections conn).db = 0 := rfl

theorem command_ne_missingStore (limits : Limits) {s : Server} (h : s.WellFormed)
    (req : Request) (db : Nat) : (s.command limits req).1 ≠ .error (.missingStore db) :=
  Proofs.Servers.Redis.ClockedSession.command_ne_missingStore limits h req db

/-- Every other database retains its entries and visibility at the same snapshot. -/
theorem command_other_database (limits : Limits) (s : Server) (req : Request) {db : Nat}
    (h : db ≠ (s.session.connections req.conn).db) :
    (s.command limits req).2.database db = s.database db :=
  Proofs.Servers.Redis.ClockedSession.command_other_database limits s req h

theorem command_other_connection (limits : Limits) (s : Server) (req : Request) {conn : Nat}
    (h : conn ≠ req.conn) :
    (s.command limits req).2.session.connections conn = s.session.connections conn :=
  Proofs.Servers.Redis.ClockedSession.command_other_connection limits s req h

theorem command_select_databases (limits : Limits) (s : Server) (conn : Nat) (index : Int32) :
    (s.command limits ⟨conn, .select index⟩).2.session.databases = s.session.databases :=
  Proofs.Servers.Redis.ClockedSession.command_select_databases limits s conn index

theorem command_select_error (limits : Limits) (s : Server) (conn : Nat) (index : Int32)
    {error : Session.ExecutionError} (h : (s.command limits ⟨conn, .select index⟩).1 = .error error) :
    (s.command limits ⟨conn, .select index⟩).2 = s :=
  Proofs.Servers.Redis.ClockedSession.command_select_error limits s conn index h

/-- On a present selected database, dispatch gives the exact B1 reply and
replacement database, including passive cleanup, and preserves all selections. -/
theorem command_data (limits : Limits) {s : Server} (conn : Nat)
    (cmd : Data.ClockedStore.Command) {db : Database}
    (h : s.database (s.session.connections conn).db = some db) :
    let (reply, next) := s.command limits ⟨conn, .data cmd⟩
    let (expected, after) := Data.ClockedStore.step limits db cmd
    (reply, next.database (s.session.connections conn).db, next.session.connections) =
      (.data expected, some after, s.session.connections) :=
  Proofs.Servers.Redis.ClockedSession.command_data limits conn cmd h

theorem sample_database (s : Server) (db : Nat) (key : Key) :
    (s.sample db key).database db = (s.database db).map (·.sample key) :=
  Proofs.Servers.Redis.ClockedSession.sample_database s db key

theorem sample_other_database (s : Server) (target : Nat) (key : Key) {db : Nat}
    (h : db ≠ target) : (s.sample target key).database db = s.database db :=
  Proofs.Servers.Redis.ClockedSession.sample_other_database s target key h

theorem runStep_preserves {limits : Limits} {s next : Server} {event : Input} {reply : Option Reply}
    (h : runStep limits s event = some (reply, next)) (wellFormed : s.WellFormed) :
    next.WellFormed ∧ s.now.val ≤ next.now.val :=
  Proofs.Servers.Redis.ClockedSession.runStep_preserves h wellFormed

theorem run_preserves {limits : Limits} {s final : Server} {inputs : List Input}
    {log : List Observation} (h : run limits s inputs = some (log, final))
    (wellFormed : s.WellFormed) : final.WellFormed ∧ s.now.val ≤ final.now.val :=
  Proofs.Servers.Redis.ClockedSession.run_preserves h wellFormed

end Silmaril.Servers.Redis.ClockedSession
