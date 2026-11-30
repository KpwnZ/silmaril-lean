module

public import Silmaril.Servers.Redis.WireHistory.Strings.Defs
import all Silmaril.Servers.Redis.Data.Hash.Defs
import all Silmaril.Servers.Redis.Data.Lists.Defs
import all Silmaril.Servers.Redis.Data.Strings.Defs
import Silmaril.Servers.Redis.Data.AdmissibleHistory.Thms
import Silmaril.Servers.Redis.WireHistory.Strings.Thms

namespace Silmaril.Servers.Redis.WireHistory.Strings

open Data (Limits Response)
open Data.AdmissibleHistory (Completed serialLog)
open WireHistory (ClientLog)
open ListArgv (ascii)

private def key : Bytes := [0x6b, 0, 0xff]
private def value : Bytes := [0, 0xff, 0x0d, 0x0a]
private def a : Bytes := ascii "a"
private def b : Bytes := ascii "b"
private def x : Bytes := ascii "x"
private def y : Bytes := ascii "y"
private def hashKey : Bytes := ascii "h"
private def setKey : Bytes := ascii "s"
private def queue : Bytes := ascii "q"
private def fieldA : Data.Hash.Field := (a, x)
private def fieldB : Data.Hash.Field := (b, y)

private def keyArg : Bytes := ascii "$3\r\n" ++ key ++ ascii "\r\n"
private def valueArg : Bytes := ascii "$4\r\n" ++ value ++ ascii "\r\n"

private def clientA : ClientLog :=
  ⟨0, ascii "*3\r\n$5\r\nRPUSH\r\n" ++ keyArg ++ ascii "$1\r\nx\r\n" ++
    ascii "*2\r\n$6\r\ngEtDeL\r\n" ++ keyArg ++
    ascii "*4\r\n$3\r\nsEt\r\n" ++ keyArg ++ valueArg ++ ascii "$2\r\nxX\r\n" ++
    ascii "*2\r\n$4\r\nLLEN\r\n" ++ keyArg ++ ascii "*2\r\n$5\r\nGETEX\r\n" ++ keyArg ++
    ascii "HSET h a x b y\r\nHGETALL h\r\nRPUSH q x\r\n",
   [⟨10, 0, 10⟩, ⟨11, 1, 11⟩, ⟨12, 2, 12⟩, ⟨13, 3, 13⟩,
    ⟨14, 4, 14⟩, ⟨15, 5, 15⟩, ⟨16, 6, 16⟩, ⟨17, 7, 17⟩]⟩

private def clientB : ClientLog :=
  ⟨1, ascii "SADD s a b\r\nSPOP s 1\r\n", [⟨20, 8, 18⟩, ⟨21, 9, 19⟩]⟩

private def clients : List ClientLog := [clientA, clientB]

private def calls : History Request :=
  [⟨10, 0, .inl (WireHistory.ofList (.inr (.rpush key x []))), 0, 10⟩,
   ⟨11, 0, .inr (.getdel key), 1, 11⟩,
   ⟨12, 0, .inr (.set key value (.condition .xx)), 2, 12⟩,
   ⟨13, 0, .inl (WireHistory.ofList (.inr (.llen key))), 3, 13⟩,
   ⟨14, 0, .inr (.getex key), 4, 14⟩,
   ⟨15, 0, .inl (WireHistory.ofHash (.inl (.hset hashKey fieldA [fieldB]))), 5, 15⟩,
   ⟨16, 0, .inl (WireHistory.ofHash (.inl (.hgetall hashKey))), 6, 16⟩,
   ⟨17, 0, .inl (WireHistory.ofList (.inr (.rpush queue x []))), 7, 17⟩,
   ⟨20, 1, .inl (WireHistory.ofSet (.sadd setKey a [b])), 8, 18⟩,
   ⟨21, 1, .inl (WireHistory.ofSet (.spop setKey (some 1))), 9, 19⟩]

private def hashOrder (reverse : Bool) : List Data.Hash.Field :=
  if reverse then [fieldA, fieldB] else [fieldB, fieldA]

private def sample (chooseB : Bool) : Bytes := if chooseB then b else a

private def replies (reverseHash chooseB : Bool) (id : Nat) : Response :=
  match id with
  | 10 | 17 => .ok (.integer 1)
  | 11 | 13 => .error .wrongType
  | 12 => .ok .ok
  | 14 => .ok (.bulk value)
  | 15 | 20 => .ok (.integer 2)
  | 16 => .ok (Data.Hash.Projection.pairs.reply (hashOrder reverseHash))
  | 21 => .ok (.array [.bulk (sample chooseB)])
  | _ => .ok .null

private def afterPush : Data.Store := Data.Store.empty.write key (some (.list x []))
private def afterOverwrite : Data.Store := afterPush.setString key value
private def afterHash : Data.Store :=
  afterOverwrite.write hashKey (some (.hash ⟨[fieldB, fieldA], by decide, by decide⟩))
private def afterQueue : Data.Store := afterHash.write queue (some (.list x []))
private def afterAdd : Data.Store :=
  afterQueue.write setKey (some (.memberSet ⟨[a, b], by decide, by decide⟩))
private def final (chooseB : Bool) : Data.Store :=
  afterAdd.write setKey (some (.memberSet ⟨[sample (!chooseB)], by simp, by simp⟩))

private theorem dispatched (reply : Nat → Response) :
    complete clients reply = some (⟨calls, reply⟩ : Completed Request Response) := by cbv

private theorem mixed (reverseHash chooseB : Bool) :
    wireReplay Limits.default Data.Store.empty clients (replies reverseHash chooseB)
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      (serialLog (replies reverseHash chooseB) calls, final chooseB) := by
  refine ⟨⟨calls, _⟩, dispatched _, calls, rfl, rfl,
    .cons (q' := afterPush) ?_ <|
    .cons (q' := afterPush) ?_ <|
    .cons (q' := afterOverwrite) ?_ <|
    .cons (q' := afterOverwrite) ?_ <|
    .cons (q' := afterOverwrite) ?_ <|
    .cons (q' := afterHash) ?_ <|
    .cons (q' := afterHash) ?_ <|
    .cons (q' := afterQueue) ?_ <|
    .cons (q' := afterAdd) ?_ <|
    .cons ?_ (.nil _)⟩
  · exact ⟨[], .ok (.exact (.integer 1)), rfl, rfl⟩
  · rfl
  · rfl
  · exact ⟨[], .error .wrongType, rfl, rfl⟩
  · rfl
  · exact ⟨[], .ok (.exact (.integer 2)), by cbv, rfl⟩
  · refine ⟨[], .ok (.permutation [fieldB, fieldA] .pairs), by cbv, hashOrder reverseHash, ?_, rfl⟩
    cases reverseHash
    · exact .refl _
    · exact .swap _ _ []
  · exact ⟨[], .ok (.exact (.integer 1)), rfl, rfl⟩
  · exact ⟨[], .ok (.exact (.integer 2)), by cbv, rfl⟩
  · refine ⟨[sample chooseB], .ok (.exact (.array [.bulk (sample chooseB)])), ?_, rfl⟩
    cases chooseB <;> rfl

example (reverseHash chooseB : Bool) :
    Data.AdmissibleHistory.admissible (atomic Limits.default) Data.Store.empty
      ⟨calls, replies reverseHash chooseB⟩
      (serialLog (replies reverseHash chooseB) calls, final chooseB) :=
  Data.AdmissibleHistory.replay_sound
    ((wireReplay_iff _ _ _ _ _ _ (dispatched _)).mp (mixed reverseHash chooseB))

example : final false ≠ final true := by
  intro equal
  cases congrFun equal setKey

example : serialLog (replies false false) calls ≠ serialLog (replies true false) calls := by
  intro equal
  cases congrArg (fun log => log[6]?.map State.Op.resp) equal

example : (final false) key = some (.string value) := rfl

public def rejectedPipeline : Bytes := ascii "INCR\r\nLLEN q\r\n"

-- A rejected string argv cannot be represented by a clean slot, even with a valid suffix.
example : decodeLog 0 rejectedPipeline [⟨10, 0, 2⟩, ⟨11, 1, 3⟩] =
    none := by cbv

example : decode [ascii "SET", key, value] = .error (.string .plainSet) := by cbv

/-- The exact bytes and response IDs of the two pipelines in the checked history. -/
public def probePipelines : List (Bytes × List Nat) :=
  clients.map fun log => (log.bytes, log.slots.map WireHistory.Slot.id)

/-- The concrete observations witnessed by `mixed`, projected to the four fixture keys. -/
public def probeOutcomes : List (List Response × List (Bytes × Option Data.Value)) :=
  [false, true].flatMap fun reverseHash => [false, true].map fun chooseB =>
    (calls.map fun call => replies reverseHash chooseB call.id,
     [key, hashKey, setKey, queue].map fun key => (key, final chooseB key))

end Silmaril.Servers.Redis.WireHistory.Strings
