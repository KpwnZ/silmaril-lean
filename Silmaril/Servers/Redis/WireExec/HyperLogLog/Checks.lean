module

import Silmaril.Servers.Redis.WireExec.HyperLogLog.Thms
import Silmaril.Servers.Redis.WireHistory.HyperLogLog.Thms
import Silmaril.Servers.Redis.Data.HyperLogLog.Thms
import all Silmaril.Servers.Redis.Data.HyperLogLog.Defs

namespace Silmaril.Servers.Redis.WireExec.HyperLogLog

open Data (Limits)
open Data.AdmissibleHistory (Completed serialLog)
open WireHistory (Slot)
open WireHistory.HyperLogLog (pfaddError)
open ListArgv (ascii)

private def hll : Key := [0, 255]
private def arrayKey := ascii "cells"
private def badKey := ascii "bad"
private def initial := Data.Store.empty.setString badKey (ascii "bad")
private def arraySet : Data.Arrays.Command := .arset arrayKey 2 (ascii "x") []
private def withArray := initial.write arrayKey (some (.array ⟨[(2, ascii "x")]⟩))
private def hllBytes : Bytes := [72, 89, 76, 76, 1] ++ List.replicate 10 0 ++ [128, 87, 49, 132, 104, 204]
private def final := withArray.setString hll hllBytes
private def sparseMaxBytes := 21

private structure Operation where
  slot : Slot
  bytes : Bytes
  request : Request
  reply : Response

private def operations : List Operation :=
  [⟨⟨71, 2, 3⟩, ascii "ARSET cells 2 x\r\n", .inl (.inl (.inr arraySet)), .ok (.integer 1)⟩,
   ⟨⟨13, 4, 5⟩, ascii "*3\r\n$5\r\nPFADD\r\n$5\r\ncells\r\n$0\r\n\r\n",
     .inr (.pfadd arrayKey [[]]), .error (pfaddError .wrongType)⟩,
   ⟨⟨42, 6, 7⟩, ascii "pfadd bad\r\n",
     .inr (.pfadd badKey []), .error (pfaddError .invalidHyperLogLogString)⟩,
   ⟨⟨19, 8, 9⟩, ascii "pFaDd \"\\x00\\xff\" \"\"\r\n", .inr (.pfadd hll [[]]), .ok (.integer 1)⟩,
   ⟨⟨56, 10, 11⟩, ascii "*5\r\n$11\r\nBITFIELD_RO\r\n$2\r\n" ++ hll ++
       ascii "\r\n$3\r\nGET\r\n$2\r\nu8\r\n$1\r\n0\r\n",
     .inl (.inr (.bitfieldRo hll [.get (some ⟨false, 8⟩) (.bit 0)])), .ok (.array [.integer 72])⟩]

private def slots := operations.map Operation.slot
private def bytes := operations.flatMap Operation.bytes
private def calls := operations.map fun op => invoke 0 op.slot op.request
private def replies := operations.map Operation.reply
private def replyAt (id : Nat) : Response :=
  ((operations.find? fun op => op.slot.id == id).map Operation.reply).getD (.ok .null)
private def plain : WireHistory.ClientLog := ⟨0, bytes, slots⟩

private def multiSlot : Slot := ⟨6, 0, 1⟩
private def execSlot : Slot := ⟨8, 12, 13⟩
private def batch : Batch Request := ⟨multiSlot, calls, execSlot⟩
private def tx : ClientLog := ⟨0, ascii "MULTI\r\n" ++ bytes ++ ascii "*1\r\n$4\r\neXeC\r\n",
  .transaction [] multiSlot slots execSlot []⟩
private def txReply (id : Nat) : FrameReply :=
  if id = multiSlot.id then .multiOK else if id = execSlot.id then .exec replies else .queued
private def txHistory : Completed Action ActionReply :=
  ⟨[batch.call 0], FrameReply.actionReply ∘ txReply⟩

private abbrev handler := WireHistory.HyperLogLog.atomic Limits.default sparseMaxBytes

private theorem setArray : handler initial (.inl (.inl (.inr arraySet))) (.ok (.integer 1)) withArray :=
  ⟨.ok (.integer 1), ⟨.ok (.integer 1), rfl, rfl⟩, rfl⟩

private theorem wrongType : handler withArray (.inr (.pfadd arrayKey [[]]))
    (.error (pfaddError .wrongType)) withArray :=
  ⟨.error .wrongType, rfl, rfl⟩

private theorem invalidHeader : handler withArray (.inr (.pfadd badKey []))
    (.error (pfaddError .invalidHyperLogLogString)) withArray :=
  ⟨.error .invalidHyperLogLogString, rfl, rfl⟩

private theorem createHll : handler withArray (.inr (.pfadd hll [[]])) (.ok (.integer 1)) final :=
  ⟨.ok (.integer 1), rfl, rfl⟩

private theorem readMagic :
    handler final (.inl (.inr (.bitfieldRo hll [.get (some ⟨false, 8⟩) (.bit 0)])))
      (.ok (.array [.integer 72])) final :=
  ⟨.ok (.array [.integer 72]), rfl, rfl⟩

private theorem fifoLegal : State.Legal handler initial (Data.TypedExec.batchLog batch.fifo replies) final :=
  ⟨withArray, setArray, withArray, wrongType, withArray, invalidHeader, final, createHll, final, readMagic, rfl⟩

/-- The mixed inline/multibulk log runs from the specified initial store to
the exact ending store, with the original frame IDs and both PFADD errors. -/
theorem mixedUnbatchedReplay :
    WireHistory.HyperLogLog.wireReplay Limits.default sparseMaxBytes initial [plain] replyAt [0, 0, 0, 0, 0]
      (serialLog replyAt calls, final) := by
  have completed : WireHistory.HyperLogLog.complete [plain] replyAt = some ⟨calls, replyAt⟩ := by cbv
  apply (WireHistory.HyperLogLog.wireReplay_iff _ _ _ _ _ _ _ completed).mpr
  exact ⟨calls, rfl, rfl, .cons setArray (.cons wrongType (.cons invalidHeader
    (.cons createHll (.cons readMagic (.nil _)))))⟩

/-- The same mixed workload returns its entire typed reply list from clean EXEC. -/
theorem mixedExecReplay :
    wireReplay Limits.default sparseMaxBytes initial [tx] txReply [0]
      (serialLog txHistory.reply txHistory.calls, final) := by
  have completed : complete [tx] txReply = some txHistory := by cbv
  apply (wireReplay_iff _ _ _ _ _ _ _ completed).mpr
  exact ⟨txHistory.calls, rfl, rfl, .cons ⟨rfl, fifoLegal⟩ (.nil _)⟩

/-- Recover the nonconsecutive queued IDs and preserve the original reply list. -/
theorem mixedExecOccurrences :
    (batch.occurrences replies).map Prod.fst = slots.map Slot.id ∧
      ((batch.occurrences replies).map Prod.snd).map State.Op.resp = replies := by
  have source := (decodeClient_iff tx ⟨[], some batch, []⟩).mp (by cbv)
  obtain ⟨_, _, _, _, _, _, ids, _, observed, _, _⟩ :=
    replay_exec (log := tx) (batch := batch) (front := []) (back := []) (replies := replies)
      (List.mem_cons_self ..) rfl source mixedExecReplay
  exact ⟨ids, observed⟩

private def corrupt := Data.Store.empty.setString hll
  ([72, 89, 76, 76, 1] ++ List.replicate 11 0 ++ [127])

/-- Truncation leaves no legal EXEC slot for an admitted nonempty update. -/
theorem corruptExecHasNoStep (reply : Response) (next : Data.Store) :
    ¬ atomic Limits.default sparseMaxBytes corrupt (.exec [.inr (.pfadd hll [[]])]) (.exec [reply]) next := by
  rintro ⟨_, after, step, _⟩
  exact (WireHistory.HyperLogLog.pfadd_no_step
    (request := .pfadd hll [[]]) (store := corrupt) (next := after) (reply := reply) rfl)
    ((WireHistory.HyperLogLog.observedStep_eq ..).symm ▸ step)

example : WireHistory.HyperLogLog.pfaddStep Limits.default sparseMaxBytes corrupt (.pfadd hll []) =
    some (.ok (.integer 0), corrupt) := rfl

end Silmaril.Servers.Redis.WireExec.HyperLogLog
