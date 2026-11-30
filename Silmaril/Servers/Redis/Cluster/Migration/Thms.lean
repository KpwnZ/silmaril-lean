module

public import Silmaril.Servers.Redis.Cluster.Migration.Defs
import Silmaril.Proofs.Servers.Redis.Cluster.Migration.Basic

public section

namespace Silmaril.Servers.Redis.Cluster.Migration

variable {Node Client : Type} [DecidableEq Node] [DecidableEq Client]

/-- ASKING arms the issuing connection, even if already armed, and leaves stores intact. -/
theorem dispatch_asking (view : View Node) (state : State Node Client)
    (connection : Connection Node Client) :
    dispatch view state ⟨connection, .asking⟩ =
      (.executed .ok, { state with asking := fun other =>
        if other = connection then true else state.asking other }) := rfl

/-- Every core request consumes the issuing connection's flag. -/
theorem dispatch_core_consumes (view : View Node) (state : State Node Client)
    (connection : Connection Node Client) (command : Command) :
    (dispatch view state ⟨connection, .core command⟩).2.asking connection = false :=
  Proofs.Servers.Redis.Cluster.Migration.dispatch_core_consumes view state connection command

theorem dispatch_other_connection (view : View Node) (state : State Node Client)
    (request : Request Node Client) {other : Connection Node Client}
    (h : other ≠ request.connection) :
    (dispatch view state request).2.asking other = state.asking other :=
  Proofs.Servers.Redis.Cluster.Migration.dispatch_other_connection view state request h

/-- Routing rejections frame the entire map of primary stores. -/
theorem dispatch_rejected_preserves_stores {view : View Node} {state : State Node Client}
    {request : Request Node Client} {reason : RoutingError Node}
    (h : (dispatch view state request).1 = .rejected reason) :
    (dispatch view state request).2.stores = state.stores :=
  Proofs.Servers.Redis.Cluster.Migration.dispatch_rejected_preserves_stores h

/-- Mixed slots are rejected before any migration or ownership decision. -/
theorem dispatch_crossSlot {view : View Node} {state : State Node Client}
    {connection : Connection Node Client} {command : Command} (h : commonSlot command = none) :
    (dispatch view state ⟨connection, .core command⟩).1 = .rejected .crossSlot := by
  simp [dispatch, route, h]

/-- Away from the agreed slot's owner, execution requires the importer of that slot,
the issuing connection's ASKING flag, and the importer's key-presence guard. -/
theorem dispatch_nonowner_executes_iff {view : View Node} {state : State Node Client}
    {connection : Connection Node Client} {command : Command} {slot : Slot}
    (hs : commonSlot command = some slot) (hn : connection.1 ≠ view.owners slot) :
    (∃ reply, (dispatch view state ⟨connection, .core command⟩).1 = .executed reply) ↔
      ∃ migration : OpenSlot view.owners, view.openSlot = some migration ∧
        slot = migration.slot ∧ connection.1 = migration.importer ∧
        state.asking connection = true ∧
        (hasDistinctKeys command = false ∨
          allKeysPresent (state.stores connection.1) command = true) :=
  Proofs.Servers.Redis.Cluster.Migration.dispatch_nonowner_executes_iff hs hn

/-- With no open slot, core replies and the full store map agree with stable dispatch,
regardless of the incoming connection flag. -/
theorem dispatch_no_migration (owners : Owners Node) (state : State Node Client)
    (connection : Connection Node Client) (command : Command) :
    let result := dispatch ⟨owners, none⟩ state ⟨connection, .core command⟩
    let stable := Cluster.dispatch owners connection.1 state.stores command
    (result.1, result.2.stores) = (DispatchReply.ofStable stable.1, stable.2) :=
  Proofs.Servers.Redis.Cluster.Migration.dispatch_no_migration owners state connection command

end Silmaril.Servers.Redis.Cluster.Migration

end
