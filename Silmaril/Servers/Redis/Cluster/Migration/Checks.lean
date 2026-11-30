module

import Silmaril.Servers.Redis.Cluster.Migration.Thms

namespace Silmaril.Servers.Redis.Cluster.Migration

private abbrev Primary := Fin 3
private abbrev Conn := Connection Primary Nat

-- Use the same slots and primary identities as the live probe.
private def owners : Owners Primary := fun slot =>
  if slot.val ≤ 5460 then 0 else if slot.val ≤ 10922 then 1 else 2

private def openView : View Primary :=
  ⟨owners, some ⟨5061, 1, by decide⟩⟩

private def settledView : View Primary :=
  ⟨fun slot => if slot = 5061 then 1 else owners slot, none⟩

private def source : Conn := (0, 0)
private def importer : Conn := (1, 0)
private def other : Conn := (1, 1)

private def bytes (text : String) : Bytes := text.toUTF8.data.toList
private def stays : Key := bytes "{bar}stays"
private def arrives : Key := bytes "{bar}arrives"
private def absent : Key := bytes "{bar}absent"
private def missing : Key := bytes "{bar}missing"
private def value : Bytes := bytes "arrived"

private def initial : State Primary Nat :=
  State.initial (fun node =>
    if node = 0 then Store.empty.write stays (some (.string (bytes "stays"))) else Store.empty)

private def history : List (Request Primary Nat) :=
  [⟨source, .core (.get arrives)⟩,
   ⟨importer, .core (.get arrives)⟩,
   ⟨importer, .asking⟩,
   ⟨importer, .asking⟩,
   ⟨other, .core (.get arrives)⟩,
   ⟨importer, .core (.set arrives value)⟩,
   ⟨importer, .core (.get arrives)⟩,
   ⟨source, .core (.del stays [arrives])⟩,
   ⟨importer, .asking⟩,
   ⟨importer, .core (.del arrives [missing])⟩,
   ⟨importer, .core (.get arrives)⟩,
   ⟨importer, .asking⟩,
   ⟨importer, .core (.get arrives)⟩,
   ⟨importer, .core (.get arrives)⟩]

private def replay := Redis.runSchedule (dispatch openView) initial
  (history.zipIdx.map fun (request, id) => (id, request))

/-- ASK, connection-local arming, two TRYAGAIN replies and re-arming on a fixed owner map. -/
theorem migration_history :
    let moved : DispatchReply Primary := .rejected (.moved 5061 0)
    replay.1.map (·.resp) =
      [.rejected (.ask 5061 1), moved, .executed .ok, .executed .ok, moved,
       .executed .ok, moved, .rejected .tryAgain, .executed .ok, .rejected .tryAgain,
       moved, .executed .ok, .executed (.bulk value), moved] ∧
    replay.2.stores 0 stays = some (.string (bytes "stays")) ∧
    replay.2.stores 1 arrives = some (.string value) ∧
    replay.2.asking importer = false := by
  decide +kernel

theorem presence_and_precedence :
    let armed := (dispatch openView initial ⟨importer, .asking⟩).2
    let mixed := dispatch openView armed ⟨importer, .core (.del absent [bytes "baz"])⟩
    (dispatch openView initial ⟨source, .core (.del absent [missing])⟩).1 =
      .rejected (.ask 5061 1) ∧
    (dispatch openView armed ⟨importer, .core (.del absent [missing])⟩).1 =
      .rejected .tryAgain ∧
    (dispatch openView armed ⟨importer, .core (.del absent [absent])⟩).1 =
      .executed (.integer 0) ∧
    mixed.1 = .rejected .crossSlot ∧
    (dispatch openView mixed.2 ⟨importer, .core (.get absent)⟩).1 =
      .rejected (.moved 5061 0) := by
  decide +kernel

/-- Supply the settled view externally once the source's remaining key is deleted. -/
theorem settled_history :
    let drained := (dispatch openView replay.2 ⟨source, .core (.del stays [])⟩).2
    drained.stores 0 stays = none ∧
    (dispatch settledView drained ⟨source, .core (.get arrives)⟩).1 =
      .rejected (.moved 5061 1) ∧
    (dispatch settledView drained ⟨importer, .core (.get arrives)⟩).1 =
      .executed (.bulk value) := by
  decide +kernel

end Silmaril.Servers.Redis.Cluster.Migration
