module

import Silmaril.Servers.Redis.ClockedTransaction.Wire.Defs
meta import Silmaril.Servers.Redis.ClockedTransaction.Wire.Defs

namespace Silmaril.Servers.Redis.ClockedTransaction

open Data (Limits)
open Lifetime (Millis)
open ListArgv (ascii)

private def slot (id : Nat) : WireHistory.Slot := ⟨id, id * 2, id * 2 + 1⟩
private def slots (start n : Nat) := (List.range n).map fun i => slot (start + i)

private def clientA : Wire.ClientLog :=
  ⟨4, ascii ("MULTI\r\nSELECT 1\r\nSET never x\r\nGET\r\nSET never y\r\nEXEC extra\r\n" ++
    "mUlTi\r\nSELECT 1\r\nSET k one\r\nGETRANGE k 01 0\r\nPEXPIRE k 5\r\nPTTL k\r\n" ++
    "*1\r\n$4\r\nEXEC\r\nMULTI\r\nSELECT 0\r\nDISCARD\r\nGET k\r\n"), slots 0 17⟩

private def clientB : Wire.ClientLog :=
  ⟨9, ascii "MULTI\r\nSET k zero\r\nEXEC\r\nGET k\r\n", slots 17 4⟩

private def t10 : Millis := ⟨10, by decide⟩
private def t20 : Millis := ⟨20, by decide⟩
private def t25 : Millis := ⟨25, by decide⟩

private def plan : ClockedSession.Wire.Schedule :=
  [.call 0, .call 16] ++ List.replicate 5 (.call 0) ++
    [.call 11] ++ List.replicate 6 (.call 0) ++
    [.advance t20, .call 5] ++ List.replicate 5 (.call 0) ++
    [.advance t25, .sample 1 (ascii "k"), .call 0]

private def hasValue (s : ClockedSession.Server) (db : Nat) (key value : String)
    (deadline : Option Nat) : Bool :=
  match (s.database db).bind (fun data => data.entries (ascii key)) with
  | some ⟨.string bytes, expires⟩ => bytes == ascii value && expires.map (·.val) == deadline
  | _ => false

private def dbOf (s : State) (client : Nat) : Nat := (s.server.session.connections client).db

private def check (log : List Observation) (final : State) : Bool := Id.run do
  let some dirty := log[5]? | return false
  let some abort := log[6]? | return false
  let some peerExec := log[15]? | return false
  let some exec := log[16]? | return false
  let some discard := log[19]? | return false
  let .multi dirtyRev true := dirty.after.queues 4 | return false
  let some .queued := dirty.reply | return false
  let some (.error (.execAbort .wrongArity)) := abort.reply | return false
  let .idle := abort.after.queues 4 | return false
  let .multi peerRev false := abort.after.queues 9 | return false
  let some (.exec [.session (.session (.data (.ok .ok)))]) := peerExec.reply | return false
  let some (.exec [
      .session (.session .ok), .session (.session (.data (.ok .ok))),
      .session (.session (.data (.error (.data .integerOutOfRange)))),
      .session (.session (.data (.ok (.integer 1)))), .session (.session (.data (.ok (.integer 5))))
    ]) := exec.reply | return false
  let some .ok := discard.reply | return false
  let .idle := final.queues 4 | return false
  let .idle := final.queues 9 | return false
  return dirtyRev.map Invocation.id == [2, 1] && abort.slots.isEmpty &&
    peerRev.isEmpty && dbOf abort.after 4 == 0 &&
    peerExec.slots.map (·.origin.id) == [18] &&
    exec.slots.map (·.origin.id) == [7, 8, 9, 10, 11] &&
    exec.slots.all (fun item => item.origin.client == 4 && item.after.now.val == 20) &&
    dbOf exec.after 4 == 1 && dbOf discard.after 4 == 1 && dbOf final 9 == 0 &&
    hasValue exec.after.server 1 "k" "one" (some 25) &&
    hasValue final.server 0 "k" "zero" none &&
    ((final.server.database 1).bind fun data => data.entries (ascii "k")).isNone

#guard match Wire.runWire Limits.default (.empty t10) [clientA, clientB] plan with
  | some (log, final) => check log final
  | none => false

#guard (Wire.runWire Limits.default (.empty t10) [clientA, clientB] (.call 1 :: plan.tail)).isNone

-- One connection can pipeline invocations, and its replies stay in frame order.
#guard (Wire.decodeClient Limits.default
  ⟨4, ascii "PING\r\nPING\r\n", [⟨0, 0, 3⟩, ⟨1, 1, 2⟩]⟩).isNone

#guard match Wire.decodeFrame Limits.default (ascii "LPOP k 2\r\n") with
  | .ok (.error .outsideProfile, []) => true
  | _ => false

#guard match Wire.decodeFrame Limits.default (ascii "PEXPIRE k\r\n") with
  | .ok (.ok (.rejected (.dataWrongArity name)), []) => name == ascii "PEXPIRE"
  | _ => false

#guard match Wire.decodeFrame Limits.default (ascii "SELECT bad\r\n") with
  | .ok (.ok (.command (.session (.handlerError .invalidSelectInteger))), []) => true
  | _ => false

#guard match Wire.decodeFrame Limits.default (ascii "\r\n") with
  | .ok (.error .emptyArgv, []) => true
  | _ => false

#guard match Wire.decodeFrame Limits.default (ascii "*1\r\n!0\r\n") with
  | .error _ => true
  | _ => false

end Silmaril.Servers.Redis.ClockedTransaction
