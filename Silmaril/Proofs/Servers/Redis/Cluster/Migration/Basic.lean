module

public import Silmaril.Servers.Redis.Cluster.Migration.Defs

public section

namespace Silmaril.Proofs.Servers.Redis.Cluster.Migration

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.Cluster (Owners Slot commonSlot)
open Silmaril.Servers.Redis.Cluster.Migration

variable {Node Client : Type} [DecidableEq Node] [DecidableEq Client]

theorem dispatch_core_consumes (view : View Node) (state : State Node Client)
    (connection : Connection Node Client) (command : Command) :
    (dispatch view state ⟨connection, .core command⟩).2.asking connection = false := by
  cases hr : route view connection.1 (state.stores connection.1)
      (state.asking connection) command <;> simp [dispatch, hr]

theorem dispatch_other_connection (view : View Node) (state : State Node Client)
    (request : Request Node Client) {other : Connection Node Client}
    (h : other ≠ request.connection) :
    (dispatch view state request).2.asking other = state.asking other := by
  cases ha : request.action with
  | asking => simp [dispatch, ha, h]
  | core command =>
    cases hr : route view request.connection.1 (state.stores request.connection.1)
        (state.asking request.connection) command <;> simp [dispatch, ha, hr, h]

theorem dispatch_rejected_preserves_stores {view : View Node} {state : State Node Client}
    {request : Request Node Client} {reason : RoutingError Node}
    (h : (dispatch view state request).1 = .rejected reason) :
    (dispatch view state request).2.stores = state.stores := by
  cases ha : request.action with
  | asking => simp [dispatch, ha] at h
  | core command =>
    cases hr : route view request.connection.1 (state.stores request.connection.1)
        (state.asking request.connection) command with
    | error _ => simp [dispatch, ha, hr]
    | ok _ => simp [dispatch, ha, hr] at h

theorem dispatch_nonowner_executes_iff {view : View Node} {state : State Node Client}
    {connection : Connection Node Client} {command : Command} {slot : Slot}
    (hs : commonSlot command = some slot) (hn : connection.1 ≠ view.owners slot) :
    (∃ reply, (dispatch view state ⟨connection, .core command⟩).1 = .executed reply) ↔
      ∃ migration : OpenSlot view.owners, view.openSlot = some migration ∧
        slot = migration.slot ∧ connection.1 = migration.importer ∧
        state.asking connection = true ∧
        (hasDistinctKeys command = false ∨
          allKeysPresent (state.stores connection.1) command = true) := by
  cases hm : view.openSlot with
  | none => simp [dispatch, route, hs, hn, hm]
  | some migration =>
    by_cases hslot : slot = migration.slot
    · subst slot
      simp only [dispatch, route, hs, hm, ne_self_iff_false, ↓reduceIte, ite_eq_right hn]
      by_cases hi : connection.1 = migration.importer
      · cases hf : state.asking connection <;>
          cases hd : hasDistinctKeys command <;>
          cases hp : allKeysPresent (state.stores connection.1) command <;>
          simp_all
      · simp_all
    · simp [dispatch, route, hs, hn, hm, hslot]

theorem dispatch_no_migration (owners : Owners Node) (state : State Node Client)
    (connection : Connection Node Client) (command : Command) :
    let result := dispatch ⟨owners, none⟩ state ⟨connection, .core command⟩
    let stable := Cluster.dispatch owners connection.1 state.stores command
    (result.1, result.2.stores) = (DispatchReply.ofStable stable.1, stable.2) := by
  cases hs : commonSlot command with
  | none => simp [dispatch, route, Cluster.dispatch, Cluster.route, hs,
      DispatchReply.ofStable]
  | some slot =>
    by_cases hn : connection.1 = owners slot <;>
      simp [dispatch, route, Cluster.dispatch, Cluster.route, hs, hn,
        DispatchReply.ofStable]

end Silmaril.Proofs.Servers.Redis.Cluster.Migration

end
