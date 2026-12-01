module

import Silmaril.Servers.Redis.ClockedSession.Thms
import Silmaril.Servers.Redis.ClockedSession.Overlap.Thms

namespace Silmaril.Servers.Redis.ClockedSession

private def at100 : Lifetime.Millis := ⟨100, by decide⟩
private def at110 : Lifetime.Millis := ⟨110, by decide⟩
private def at121 : Lifetime.Millis := ⟨121, by decide⟩
private def bytes (s : String) : Bytes := s.toUTF8.data.toList
private def key : Key := [0]
private def limits : Data.Limits := {}

private def call (id client : Nat) (command : Command) : Input :=
  .call ⟨id, client, command, 2 * id, 2 * id + 1⟩

private def inputs : List Input := [
  call 0 0 (.data (.at key (.value (.set [0])))),
  call 1 1 (.data (.at key (.value .get))),
  call 2 1 (.select 1),
  call 3 1 (.data (.at key (.value .get))),
  call 4 1 (.data (.at key (.value (.set [1])))),
  call 5 0 (.data (.at key (.setExpiry .pexpire (bytes "10") []))),
  call 6 1 (.data (.at key (.setExpiry .pexpire (bytes "20") []))),
  call 7 1 (.select 2),
  .advance at110,
  call 8 0 (.data (.at key (.query .pttl))),
  .sample 0 key,
  call 9 0 (.data (.at key (.value .get))),
  call 10 1 (.data (.at key (.query .pttl))),
  .advance at121
]

/-- The same key has independent deadlines. At the shared time 110, passive
lookup sees equality and a sample removes only DB0's entry. At time 121 DB1's
overdue entry is still retained but no longer visible. -/
example :
    (run limits (.init at100 2 (fun _ => none)) inputs).map (fun (log, final) =>
      (log.map (·.reply), final.now, (final.session.connections 1).db,
        (final.database 1).bind (·.store key), (final.database 1).bind (·.logicalStore key))) =
      some ([
        some (.data (.ok .ok)), some (.data (.ok (.bulk [0]))),
        some .ok, some (.data (.ok .null)), some (.data (.ok .ok)),
        some (.data (.ok (.integer 1))), some (.data (.ok (.integer 1))),
        some (.error .databaseOutOfRange), none, some (.data (.ok (.integer 0))),
        none, some (.data (.ok .null)), some (.data (.ok (.integer 10))), none],
        at121, 1, some (.string [1]), none) := rfl

example : run limits (.empty at110) [.advance at100] = none := rfl

/-- The legacy overlap permits SELECT and other control calls even when the
tape includes active samples and advances. -/
example :
    let tape : List Overlap.LegacyInput := [
      .call ⟨0, 0, .select 1, 0, 1⟩,
      .call ⟨1, 0, .data (.set key [1]), 2, 3⟩,
      .advance at121,
      .sample 1 key,
      .call ⟨2, 0, .data (.get key), 4, 5⟩]
    (run limits (Overlap.ofSession at100 (.init 2 Store.empty)) (tape.map Overlap.liftLegacy)).map
        (fun (log, _) => Overlap.clientReplies log) =
      some [(0, .ok), (1, .data (.ok .ok)), (2, .data (.ok (.bulk [1])))] := rfl

end Silmaril.Servers.Redis.ClockedSession
