module

public import Silmaril.Servers.Redis.WireExec.Streams.Defs
import Silmaril.Servers.Redis.WireExec.Streams.Thms
import Silmaril.Servers.Redis.WireHistory.Streams.Thms
import Silmaril.Servers.Redis.Trace.Thms
import all Silmaril.Servers.Redis.Data.Stream.Defs
import all Silmaril.Servers.Redis.Data.Keyspace.Defs
import all Silmaril.Servers.Redis.Data.SortedSets.Defs
import all Silmaril.Servers.Redis.Data.Bitmaps.Defs
import all Silmaril.Servers.Redis.Data.Sets.Defs
import all Silmaril.Servers.Redis.Data.Strings.Defs
import all Silmaril.Servers.Redis.Data.Hash.Defs
import all Init.Data.Int.Repr
import all Init.Data.Repr
import all Init.Data.List.Sort.Basic
import all Init.Data.List.SplitOn.Basic

namespace Silmaril.Servers.Redis.WireExec.Streams

set_option maxRecDepth 4096

open Data (Limits Response)
open Data.Stream (ID Entry)
open Data.AdmissibleHistory (Completed serialLog)
open Data.TypedExec (ActionReply batchLog)
open WireHistory (Slot)
open ListArgv (ascii)

private def binary : Key := [0, 255]
private def wrong := ascii "wrong"
private def absent := ascii "absent"
private def stable := ascii "stable"
private def zkey := ascii "z"
private def pool := ascii "pool"
private def flipped := ascii "flipped"
private def a := ascii "a"
private def b := ascii "b"

private def first : Entry := ⟨⟨0, 1⟩, ([], [0]), [([], [255]), ([13, 10, 34, 92], [])]⟩
private def second : Entry := ⟨⟨0, ID.maxComponent⟩, (a, b), []⟩
private def third : Entry := ⟨⟨1, 0⟩, (b, a), []⟩
private def fourth : Entry := { third with id := ⟨1, 7⟩ }
private def largest : Entry := { third with id := .max }
private def seedEntry : Entry := { third with id := ⟨5, 0⟩ }
private def keep (store : Data.Store) (key : Key) (entries : List Entry) (lastGenerated : ID) : Data.Store :=
  store.write key (some (.stream ⟨entries, lastGenerated⟩))

private def smallScore : Data.SortedSets.Score := ⟨0, by decide, by decide⟩
private def bigScore : Data.SortedSets.Score := ⟨0x3ff0000000000000, by decide, by decide⟩
private def aRank : Data.SortedSets.Entry := ⟨a, smallScore⟩
private def bRank : Data.SortedSets.Entry := ⟨b, bigScore⟩
private def initial : Data.Store :=
  let seeded := keep (Data.Store.empty.setString wrong [128]) stable [seedEntry] seedEntry.id
  let sorted := seeded.write zkey (some (.sortedSet ⟨[aRank, bRank], by decide, by decide⟩))
  sorted.write pool (some (.memberSet ⟨[a, b], by decide, by decide⟩))
private def withFirst := keep initial binary [first] first.id
private def withSecond := keep withFirst binary [first, second] second.id
private def withThird := keep withSecond binary [first, second, third] third.id
private def emptied := keep withThird binary [] third.id
private def copied := keep emptied [] [] third.id
private def withLargest := keep copied binary [largest] largest.id
private def exhausted := keep withLargest binary [] largest.id
private def withFourth := keep exhausted [] [fourth] fourth.id
private def ranked := withFourth.write zkey (some (.sortedSet ⟨[bRank], by decide, by decide⟩))
private def beforePop := ranked.setString flipped [128]
private def sample (chooseB : Bool) : Bytes := if chooseB then b else a
private def ending (chooseB : Bool) : Data.Store :=
  beforePop.write pool (some (.memberSet ⟨[sample (!chooseB)], by simp, by simp⟩))

private def line (text : String) : Bytes := ascii (text ++ "\r\n")

private def escaped (byte : UInt8) : Bytes :=
  if 0x20 ≤ byte && byte < 0x7f && byte != 0x22 && byte != 0x5c then [byte]
  else
    let hex (n : UInt8) := if n < 10 then n + 0x30 else n + 0x57
    [0x5c, 0x78, hex (byte / 16), hex (byte % 16)]

private def frame (inline : Bool) (argv : List Bytes) : Bytes :=
  if inline then
    List.intercalate [0x20] (argv.map fun arg => [0x22] ++ arg.flatMap escaped ++ [0x22]) ++ line ""
  else
    line s!"*{argv.length}" ++ argv.flatMap (fun arg => line s!"${arg.length}" ++ arg ++ line "")

private abbrev stream (request : Data.Stream.Command) : Request := .inr request
private abbrev sorted (request : Data.SortedSets.Command) : Request := .inl (.inr request)
private abbrev bitmap (request : Data.Bitmaps.Command) : Request := .inl (.inl (.inr request))
private abbrev keyspace (request : Data.Keyspace.Command) : Request := .inl (.inl (.inl (.inr request)))
private abbrev string (request : Data.Strings.Command) : Request := .inl (.inl (.inl (.inl (.inr request))))
private abbrev legacy (request : WireHistory.Request) : Request := .inl (.inl (.inl (.inl (.inl request))))

private structure Call where
  argv : List Bytes
  request : Request
  reply : Response

private def call (name : String) (args : List Bytes) (request : Request) (reply : Response) : Call :=
  ⟨ascii name :: args, request, reply⟩

private def lens (key : Key) (reply : Response) : Call := call "xLeN" [key] (stream (.xlen key)) reply
private def add (key : Key) (entry : Entry) (reply : Response) : Call :=
  call "xAdD" (key :: ascii entry.id.token :: entry.fields.flatMap (fun (field, value) => [field, value]))
    (stream (.xadd key entry false)) reply
private def del (key : Key) (id : ID) (more : List ID) (reply : Response) : Call :=
  call "XdEl" (key :: (id :: more).map (ascii ∘ ID.token)) (stream (.xdel key id more)) reply
private def ranges (key : Key) (lo hi : Data.Stream.Bound) (count : Option Int) (rev : Bool)
    (reply : Response) : Call :=
  let token : Data.Stream.Bound → Bytes := fun bound => ascii <| match bound with
    | .minimum => "-"
    | .maximum => "+"
    | .id id _ => id.token
    | .milliseconds ms _ => toString ms
  let opts := count.elim [] (fun n => [ascii "cOuNt", ascii (toString n)])
  if rev then call "XrEvRaNgE" (key :: token hi :: token lo :: opts) (stream (.xrevrange key hi lo count)) reply
  else call "XrAnGe" (key :: token lo :: token hi :: opts) (stream (.xrange key lo hi count)) reply

private def allRange (key : Key) (count : Option Int) (rev : Bool) (reply : Response) : Call :=
  ranges key .minimum .maximum count rev reply
private def rows (entries : List Entry) : Response := .ok (.array (entries.map Entry.reply))
private def int (n : Int) : Response := .ok (.integer n)
private def wrongType : Response := .error .wrongType
private def deletionTail : List ID := [first.id, second.id, third.id, .min]
private def popReply (chooseB : Bool) : Response := .ok (.array [.bulk (sample chooseB)])

private def operations (chooseB : Bool) : List Call :=
  [lens binary (int 0),
   allRange absent (some 0) false (rows []),
   del absent first.id [] (int 0),
   add wrong { first with id := .min } (.error .streamZeroID),
   add binary first (.ok first.id.reply),
   call "LPUSH" [binary, a] (legacy (WireHistory.ofList (.inl (.lpush binary a [])))) wrongType,
   add binary second (.ok second.id.reply),
   add binary third (.ok third.id.reply),
   allRange binary none false (rows [first, second, third]),
   ranges binary (.id first.id) (.id third.id) (some 2) true (rows [third, second]),
   ranges binary (.id second.id) (.id second.id) none false (rows [second]),
   ranges binary (.id third.id) (.id first.id) none false (rows []),
   lens wrong wrongType,
   add wrong first wrongType,
   del wrong first.id [] wrongType,
   allRange wrong (some 0) true wrongType,
   allRange binary (some 0) false (.ok .nullArray),
   allRange binary (some (-9223372036854775808)) true (.ok .nullArray),
   del binary first.id deletionTail (int 3),
   del binary first.id deletionTail (int 0),
   lens binary (int 0),
   add binary third (.error .streamIDNotIncreasing),
   call "CoPy" [binary, []] (keyspace (.copy binary [] false)) (int 1),
   add binary largest (.ok largest.id.reply),
   ranges binary (.id .max) .maximum (some 9223372036854775807) false (rows [largest]),
   del binary largest.id [largest.id] (int 1),
   add binary third (.error .streamIDExhausted),
   call "GET" [binary] (legacy (WireHistory.ofList (.inl (.get binary)))) wrongType,
   add [] fourth (.ok fourth.id.reply),
   call "SETNX" [wrong, a] (string (.setnx wrong a)) (int 0),
   call "ZREM" [zkey, a] (sorted (.zrem zkey a [])) (int 1),
   call "ZCARD" [zkey] (sorted (.zcard zkey)) (int 1),
   call "BITPOS" [wrong, ascii "0"] (bitmap (.bitpos wrong 0 .whole)) (int 1),
   call "BITOP" [ascii "dIfF", flipped, wrong, absent] (bitmap (.bitop .diff flipped wrong [absent])) (int 1),
   call "HGET" [absent, a] (legacy (WireHistory.ofHash (.inl (.hget absent a)))) (.ok .null),
   call "SPOP" [pool, ascii "1"] (legacy (WireHistory.ofSet (.spop pool (some 1)))) (popReply chooseB),
   allRange [] none true (rows [fourth])]

private def limits : Limits := ⟨1048576⟩

/-- The counted pop's concrete reply fixes the remaining member in the shared store. -/
theorem sampleCorrelation (chooseB : Bool) {next : Data.Store}
    (h : WireHistory.Streams.atomic limits beforePop (legacy (WireHistory.ofSet (.spop pool (some 1))))
      (popReply chooseB) next) : next = ending chooseB := by
  obtain ⟨choice, step⟩ := h
  change (Data.Sets.Internal.sample beforePop pool [a, b] (some 1) true choice).map
    (fun (reply, store) => (Except.ok reply, store)) = some (popReply chooseB, next) at step
  unfold Data.Sets.Internal.sample at step
  split at step
  · simp only [Option.isSome_some, ite_true, Option.map_some, Option.some.injEq,
      Prod.mk.injEq, Except.ok.injEq, popReply, Data.Reply.array.injEq] at step
    obtain ⟨head, tail, rfl, same, empty⟩ := List.map_eq_cons_iff.mp step.1
    have headEq := Data.Reply.bulk.inj same
    have tailEq := List.map_eq_nil_iff.mp empty
    subst head tail
    cases chooseB <;> exact step.2.symm
  · cases step

private def queueSlots : List Slot :=
  (operations false).mapIdx fun i _ => ⟨101 + 3 * i, 2 + 2 * i, 3 + 2 * i⟩
private def queuedBytes (inline : Bool) : Bytes := (operations false).flatMap (frame inline ∘ Call.argv)
private def replies (chooseB : Bool) : List Response := (operations chooseB).map Call.reply
private def multiSlot : Slot := ⟨100, 0, 1⟩
private def execSlot : Slot := ⟨300, 2 + 2 * (operations false).length, 5 + 2 * (operations false).length⟩
private def readSlot : Slot := ⟨400, execSlot.invoked + 1, execSlot.invoked + 2⟩
private def readBytes (inline : Bool) := frame inline (lens [] (int 0)).argv
private def readRequest := stream (.xlen [])
private def multiBytes (inline : Bool) := frame inline [ascii "mUlTi"]
private def execBytes (inline : Bool) := frame inline [ascii "eXeC"]

private def calls : History Request :=
  (queueSlots.zip (operations false)).map fun (slot, command) => invoke 0 slot command.request
private def observer (inline : Bool) : ClientLog := ⟨1, readBytes inline, .commands [readSlot]⟩
private def readCall : Invocation Action := invoke 1 readSlot (.command readRequest)
private def batch : Batch Request := ⟨multiSlot, calls, execSlot⟩
private def transaction (inline : Bool) : ClientLog :=
  ⟨0, multiBytes inline ++ queuedBytes inline ++ execBytes inline,
    .transaction [] multiSlot queueSlots execSlot []⟩

private def responseAt (chooseB : Bool) (id : Nat) : Response :=
  ((queueSlots.zip (replies chooseB)).find? fun (slot, _) => slot.id == id).map Prod.snd |>.getD (.ok .null)

private def execReplyAt (chooseB : Bool) (observation : Response) (id : Nat) : FrameReply :=
  if id == multiSlot.id then .multiOK
  else if queueSlots.any (fun slot => slot.id == id) then .queued
  else if id == execSlot.id then .exec (replies chooseB)
  else .command observation

private def execHistory (chooseB : Bool) (observation : Response) : Completed Action ActionReply :=
  ⟨[batch.call 0, readCall], FrameReply.actionReply ∘ execReplyAt chooseB observation⟩

private def unbatched (inline : Bool) : WireHistory.ClientLog := ⟨0, queuedBytes inline, queueSlots⟩
private def unbatchedHistory (chooseB : Bool) : Completed Request Response := ⟨calls, responseAt chooseB⟩

private theorem fifoLegal (chooseB : Bool) :
    State.Legal (WireHistory.Streams.atomic limits) initial (batchLog batch.fifo (replies chooseB))
      (ending chooseB) := by
  refine ⟨initial, rfl, initial, rfl, initial, rfl, initial, rfl,
    withFirst, rfl, withFirst, rfl, withSecond, rfl, withThird, rfl,
    withThird, by cbv, withThird, by cbv, withThird, by cbv, withThird, by cbv,
    withThird, rfl, withThird, rfl, withThird, rfl, withThird, rfl,
    withThird, rfl, withThird, by cbv, emptied, rfl, emptied, rfl, emptied, rfl, emptied, rfl,
    copied, rfl, withLargest, rfl, withLargest, by cbv, exhausted, rfl, exhausted, rfl,
    exhausted, rfl, withFourth, rfl, withFourth, rfl, ranked, rfl, ranked, rfl,
    ranked, rfl, beforePop, rfl, beforePop, ⟨_, rfl, rfl, rfl⟩,
    ending chooseB, ⟨[sample chooseB], ?_⟩, ending chooseB, ?_, rfl⟩
  · cases chooseB <;> rfl
  · cases chooseB <;> rfl

set_option maxHeartbeats 8000000 in
theorem queuedSlots (inline : Bool) :
    decodeClient (transaction inline) = some ⟨[], some batch, []⟩ ∧
      batch.queued.map (fun call => (⟨call.id, call.invoked, call.returned⟩ : Slot)) = queueSlots ∧
      (batch.call 0).id = execSlot.id := by
  constructor
  · cases inline <;> cbv
  · cbv

set_option maxHeartbeats 8000000 in
set_option cbv.maxSteps 300000 in
private theorem completed (inline chooseB : Bool) (observation : Response) :
    complete [transaction inline, observer inline] (execReplyAt chooseB observation) =
      some (execHistory chooseB observation) := by
  have clean : Clean [transaction inline, observer inline] (execReplyAt chooseB observation) :=
    of_decide_eq_true (by cbv)
  have read : decodeClient (observer inline) = some ⟨[invoke 1 readSlot readRequest], none, []⟩ := by
    cases inline <;> cbv
  exact (complete_iff ..).mpr ⟨clean, _, .cons
    ⟨_, (decodeClient_iff ..).mp (queuedSlots inline).1, rfl⟩
    (.cons ⟨_, (decodeClient_iff ..).mp read, rfl⟩ .nil), rfl⟩

private def beforeReply := int 0
private def afterReply := int 1

/-- Each request encoding and sample admits both observer orders around the atomic EXEC. -/
theorem execBothOrders (inline chooseB : Bool) :
    wireReplay limits initial [transaction inline, observer inline] (execReplyAt chooseB beforeReply) [1, 0]
      (serialLog (execHistory chooseB beforeReply).reply [readCall, batch.call 0], ending chooseB) ∧
    wireReplay limits initial [transaction inline, observer inline] (execReplyAt chooseB afterReply) [0, 0]
      (serialLog (execHistory chooseB afterReply).reply [batch.call 0, readCall], ending chooseB) := by
  constructor
  · apply (wireReplay_iff _ _ _ _ _ _ (completed ..)).mpr
    exact ⟨_, rfl, rfl, .cons rfl (.cons ⟨rfl, fifoLegal chooseB⟩ (.nil _))⟩
  · apply (wireReplay_iff _ _ _ _ _ _ (completed ..)).mpr
    refine ⟨_, rfl, rfl, .cons ⟨rfl, fifoLegal chooseB⟩ (.cons ?_ (.nil _))⟩
    cases chooseB <;> rfl

set_option maxHeartbeats 8000000 in
theorem unbatchedReplay (inline chooseB : Bool) :
    ∃ choices, WireHistory.Streams.wireReplay limits initial [unbatched inline] (responseAt chooseB) choices
      (serialLog (responseAt chooseB) calls, ending chooseB) := by
  apply (WireHistory.Streams.wireOutcomes_iff ..).mpr
  refine ⟨unbatchedHistory chooseB, ?_, calls, ?_, rfl, ?_, fifoLegal chooseB⟩
  · cases inline <;> cbv
  · have scheduled : Trace.scSchedule? calls (List.replicate (operations false).length 0) = some calls := by cbv
    exact (Trace.scSchedule_sound scheduled).1
  · intro op member
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
    rfl

theorem repeatedOccurrences (chooseB : Bool) :
    (batch.occurrences (replies chooseB))[18]? =
      some (155, ⟨18, stream (.xdel binary first.id deletionTail), int 3⟩) ∧
    (batch.occurrences (replies chooseB))[19]? =
      some (158, ⟨19, stream (.xdel binary first.id deletionTail), int 0⟩) ∧
    (batch.occurrences (replies chooseB))[21]? =
      some (164, ⟨21, stream (.xadd binary third false), .error .streamIDNotIncreasing⟩) := by
  cases chooseB <;> cbv

theorem fifoOccurrences (inline chooseB : Bool) :
    execReplyAt chooseB afterReply multiSlot.id = .multiOK ∧
      (∀ slot ∈ queueSlots, execReplyAt chooseB afterReply slot.id = .queued) ∧
      execReplyAt chooseB afterReply execSlot.id = .exec (replies chooseB) ∧
      (batch.occurrences (replies chooseB)).map Prod.fst = queueSlots.map Slot.id ∧
      ((batch.occurrences (replies chooseB)).map Prod.snd).map State.Op.req = batch.fifo ∧
      ((batch.occurrences (replies chooseB)).map Prod.snd).map State.Op.resp = replies chooseB ∧
      ∃ after, State.Legal (WireHistory.Streams.atomic limits) initial
        ((batch.occurrences (replies chooseB)).map Prod.snd) after ∧
        State.Legal (atomic limits) after
          (serialLog (execHistory chooseB afterReply).reply [readCall]) (ending chooseB) := by
  have source := (decodeClient_iff (transaction inline) ⟨[], some batch, []⟩).mp (queuedSlots inline).1
  obtain ⟨multi, queued, exec, before, after, first, ids, requests, observed, fifo, tail⟩ :=
    replay_exec (log := transaction inline) (batch := batch) (front := [])
      (back := serialLog (execHistory chooseB afterReply).reply [readCall]) (replies := replies chooseB)
      (List.mem_cons_self ..) rfl source (execBothOrders inline chooseB).2
  change initial = before at first
  exact ⟨multi, queued, exec, ids, requests, observed, after, first.symm ▸ fifo, tail⟩

open StreamArgv (Error)

private abbrev Boundary := List Bytes × Error × Except String Data.Reply

private def boundary (argv : List String) (reason : Error) (reply : Except String Data.Reply) : Boundary :=
  (argv.map ascii, reason, reply)

private def wrongArity (name : String) : Except String Data.Reply :=
  .error s!"ERR wrong number of arguments for '{name}' command"
private def idError : Except String Data.Reply := .error "ERR Invalid stream ID specified as stream command argument"
private def typeError : Except String Data.Reply := .error "WRONGTYPE Operation against a key holding the wrong kind of value"
private def syntaxError : Except String Data.Reply := .error "ERR syntax error"
private def numberError : Except String Data.Reply := .error "ERR value is not an integer or out of range"
private def shortRange := [ascii "XRANGE", stable, ascii "5", ascii "5"]
private def seededRange : Data.Reply := .array [seedEntry.reply]

private def boundaries : List Boundary :=
  [boundary ["XLEN"] (.wrongArity .xlen) (wrongArity "xlen"),
   boundary ["XLEN", "stable", "extra"] (.wrongArity .xlen) (wrongArity "xlen"),
   boundary ["XDEL", "stable"] (.wrongArity .xdel) (wrongArity "xdel"),
   boundary ["XDEL", "stable", "5-0", "bad"] .invalidID idError,
   boundary ["XDEL", "stable", "-"] .invalidID idError,
   boundary ["XDEL", "stable", "4"] .invalidID (.ok (.integer 0)),
   boundary ["XDEL", "stable", "04-0"] .invalidID (.ok (.integer 0)),
   boundary ["XDEL", "stable", "18446744073709551616-0"] .invalidID idError,
   boundary ["XDEL", "absent", "bad"] .invalidID (.ok (.integer 0)),
   boundary ["XADD", "wrong", "1-0", "f"] (.wrongArity .xadd) (wrongArity "xadd"),
   boundary ["XADD", "wrong", "1-0", "f", "v", "f"] (.wrongArity .xadd) (wrongArity "xadd"),
   boundary ["XADD", "wrong", "1", "f", "v"] .invalidID typeError,
   boundary ["XADD", "wrong", "01-0", "f", "v"] .invalidID typeError,
   boundary ["XADD", "wrong", " 1-0", "f", "v"] .invalidID typeError,
   boundary ["XADD", "wrong", "1-+0", "f", "v"] .invalidID typeError,
   boundary ["XADD", "wrong", "1--0", "f", "v"] .invalidID typeError,
   boundary ["XADD", "wrong", "1-", "f", "v"] .invalidID idError,
   boundary ["XADD", "wrong", "", "f", "v"] .invalidID idError,
   boundary ["XADD", "wrong", "1-*", "f", "v"] .invalidID typeError,
   boundary ["XADD", "wrong", "*", "f", "v"] .invalidID typeError,
   boundary ["XADD", "wrong", "MAXLEN", "=", "1", "1-0", "f", "v"] .invalidID typeError,
   boundary ["XADD", "wrong", "ACKED", "1-0", "f", "v"] .invalidID typeError,
   boundary ["XADD", "wrong", "IDMP", "p", "i", "*", "f", "v"] .invalidID typeError,
   boundary ["XADD", "absent", "NOMKSTREAM", "1-0", "f", "v"] .invalidID (.ok .null),
   boundary ["XADD", "wrong", "+", "f", "v"] .invalidID idError,
   boundary ["XADD", "wrong", "18446744073709551616-0", "f", "v"] .invalidID idError,
   boundary ["XADD", "wrong", "1-18446744073709551616", "f", "v"] .invalidID idError,
   ([ascii "XADD", wrong, ascii "1-0" ++ [0, 255], a, b], .invalidID, typeError),
   boundary ["XRANGE", "stable", "-"] (.wrongArity .xrange) (wrongArity "xrange"),
   (shortRange, .invalidID, .ok seededRange),
   boundary ["XRANGE", "stable", "(5-0", "+"] .invalidID (.ok (.array [])),
   boundary ["XREVRANGE", "stable", "+", "(18446744073709551615-18446744073709551615"]
     .invalidID (.error "ERR invalid start ID for the interval"),
   boundary ["XRANGE", "stable", "-", "(0-0"] .invalidID (.error "ERR invalid end ID for the interval"),
   boundary ["XRANGE", "stable", "(", "-"] .invalidID idError,
   boundary ["XRANGE", "stable", "-", "(+"] .invalidID idError,
   boundary ["XRANGE", "stable", "-", "+", "COUNT", "0", "COUNT", "1"] .rangeOptions (.ok seededRange),
   boundary ["XRANGE", "stable", "-", "+", "COUNT", "+1"] .rangeInteger numberError,
   boundary ["XRANGE", "stable", "-", "+", "COUNT", "-0"] .rangeInteger numberError,
   boundary ["XRANGE", "stable", "-", "+", "COUNT", "01"] .rangeInteger numberError,
   boundary ["XRANGE", "wrong", "-", "+", "COUNT", "9223372036854775808"] .rangeInteger numberError,
   boundary ["XREVRANGE", "absent", "+", "-", "COUNT", "-9223372036854775809"] .rangeInteger numberError,
   boundary ["XREVRANGE", "stable", "+", "-", "COUNT"] .rangeOptions syntaxError,
   boundary ["XRANGE", "stable", "-", "+", "OTHER", "1"] .rangeOptions syntaxError,
   ([ascii "XRANGE", stable, ascii "-", ascii "+", ascii "COUNT" ++ [0, 255], ascii "1"],
     .rangeOptions, .ok seededRange)]

private def boundaryMatches (inline : Bool) (item : Boundary) : Bool :=
  match WireHistory.Streams.decodeFrame (frame inline item.1 ++ readBytes inline) with
  | .ok (.error (.inr reason), rest) => reason == item.2.1 && rest == readBytes inline
  | _ => false

private theorem boundaryMatches_sound {inline : Bool} {item : Boundary}
    (h : boundaryMatches inline item = true) :
    WireHistory.Streams.decodeFrame (frame inline item.1 ++ readBytes inline) =
      .ok (.error (.inr item.2.1), readBytes inline) := by
  unfold boundaryMatches at h
  split at h
  · rename_i reason rest decoded
    obtain ⟨reasonEq, restEq⟩ := Bool.and_eq_true_iff.mp h
    rw [decoded, beq_iff_eq.mp reasonEq, beq_iff_eq.mp restEq]
  · cases h

set_option maxHeartbeats 8000000 in
theorem rejectionBoundaries (inline : Bool) :
    ∀ item ∈ boundaries,
      WireHistory.Streams.decodeFrame (frame inline item.1 ++ readBytes inline) =
        .ok (.error (.inr item.2.1), readBytes inline) := by
  have checked : boundaries.all (boundaryMatches inline) = true := by cases inline <;> cbv
  intro item member
  exact boundaryMatches_sound (List.all_eq_true.mp checked item member)

private def rejectedQueue (inline : Bool) := multiBytes inline ++ frame inline shortRange ++ execBytes inline

theorem framingAndExecRejection (inline : Bool) :
    WireHistory.Streams.decodeFrame (ascii "*3\r\n$4\r\nXADD\r\n") = .error .incomplete ∧
    decodeClient ⟨0, rejectedQueue inline, .transaction [] multiSlot [⟨101, 2, 3⟩] ⟨300, 4, 5⟩ []⟩ =
      none := by cases inline <;> constructor <;> cbv

theorem excludedRoutes :
    let names := ["XINFO", "XSETID", "XTRIM", "XGROUP", "XREAD", "XREADGROUP", "XDELEX", "XACKDEL"]
    let argv := (names.map fun name => [ascii name, stable]) ++ [[ascii "XLEN" ++ [0], stable]]
    argv.all (fun args => (StreamArgv.decode args).isNone &&
      (WireHistory.Streams.decode args).toOption.isNone) = true := by cbv

public def probeOperations (inline chooseB : Bool) : List (Bytes × Response) :=
  (operations chooseB).map fun item => (frame inline item.argv, item.reply)

public def probeControls (inline : Bool) : Bytes × Bytes × Bytes :=
  (multiBytes inline, execBytes inline, readBytes inline)
public def probeObservers : Response × Response := (beforeReply, afterReply)

private def keys : List Key := [binary, [], stable, wrong, zkey, pool, flipped, absent]
public def probeInitial : List (Key × Option Data.Value) := keys.map fun key => (key, initial key)
public def probeStore (chooseB : Bool) : List (Key × Option Data.Value) := keys.map fun key => (key, ending chooseB key)

public def probeBoundaries (inline : Bool) : List (Bytes × Except String Data.Reply) :=
  boundaries.map fun (argv, _, reply) => (frame inline argv ++ readBytes inline, reply)

public def probeRejectedExec (inline : Bool) : Bytes × Data.Reply :=
  (rejectedQueue inline ++ readBytes inline, .array [seededRange])

end Silmaril.Servers.Redis.WireExec.Streams
