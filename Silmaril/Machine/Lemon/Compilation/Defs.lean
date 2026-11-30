module

public import Silmaril.Machine.Lemon.Grammar.Defs
public import Silmaril.Machine.Lemon.Native.Defs

/-! SysV compilation of a no-error-recovery Lemon machine and action handler. -/
@[expose] public section
namespace Silmaril.Machine.Lemon.Compilation

open Silmaril.X86 (Word)
open Silmaril.X86.Sse9 (XState)
open Silmaril.Formats.Lemon.Runtime
open Silmaril.Formats.Lemon.Runtime.Memory (Storage Layout Encoding)
open Native
open Silmaril.Machine.SystemV.Abi

namespace Bytes
/-- Physical bytes are distinct from logical ownership. Released blocks can still
have mapped, writable bytes in the allocator's arena. -/
def view (s : XState) : Memory.Memory Unit where
  bytes a := (s.m.memory.bytes.get? a).map (fun b => UInt8.ofNat b.toNat)
  owner := fun _ => none
  activeObject := fun _ => none
end Bytes

def Span.writable (r : Span) (s : XState) : Prop :=
  0 < r.base ∧ r.base + r.size ≤ userLimit ∧
  s.m.memory.Permitted .read r.base r.size ∧ s.m.memory.Permitted .write r.base r.size ∧
  (Bytes.view s).present r.base r.size

def Span.preserved (r : Span) (before after : XState) : Prop :=
  ∀ a, r.has a → after.m.memory.bytes.get? a = before.m.memory.bytes.get? a

/-- Optional exports are absent in configurations such as ENGINEALWAYSONSTACK. -/
structure Entries where
  init : Word
  heap : Option (Word × Word)
  push : Word
  finalize : Word
  fallback : Option Word

def Entries.address (e : Entries) : Method → Option Word
  | .init => some e.init
  | .alloc => e.heap.map Prod.fst
  | .push => some e.push
  | .finalize => some e.finalize
  | .free => e.heap.map Prod.snd
  | .fallback => e.fallback

structure StackEntries where
  limit : Word
  resize : Word
  free : Word

variable {C A K S R T V W O D : Type}

structure Growth (C D W : Type) where
  entries : StackEntries
  domain : C → D
  maxCapacity : Nat
  limit : C → W → BitVec 32
  resize : C → D → Option Span → Nat → W → Option Word → W → Prop
  release : C → D → Span → W → W → Prop

/-- The action world includes input/context lifetimes and semantic ownership. Its
write rights are given before the call. The parser storage and allocator arena
are accounted for separately. -/
structure Representation (C A K S T V D W : Type) where
  encoding : Encoding C A K S V W
  context : C → Word
  extra : A → Word
  major : Input S T → BitVec 32
  token : T → List Arg
  inputAt : Input S T → W → XState → Prop
  contextReady : C → W → Prop
  worldAt : State C A K S V D W → XState → Prop
  worldWrites : Request C A S T D → State C A K S V D W → Nat → Prop

structure Spec (C A K S R T V W O D : Type) where
  layout : Layout
  entries : Entries
  machine : Machine K S R T V
  handler : Handler C A K S R T V W O
  rep : Representation C A K S T V D W
  outer : Outer D W
  growth : Option (Growth C D W)
  fallback : BitVec 32 → Option (BitVec 32)
  effectsAt : Request C A S T D → XState → XState → List (Event S R O) → Prop

def Spec.WellFormed (spec : Spec C A K S R T V W O D) : Prop :=
  spec.layout.WellFormed ∧ spec.layout.pointerBits = 64 ∧ spec.layout.allocSizeBits = 64 ∧
  spec.layout.convention = "sysv64" ∧ spec.layout.heapAPI = spec.entries.heap.isSome ∧
  (∀ field ∈ spec.layout.context, field.width = 8) ∧
  (∀ field ∈ spec.layout.extra, field.width = 8) ∧
  (∀ g ∈ spec.growth, spec.layout.capacity ≤ g.maxCapacity ∧ 2 * g.maxCapacity + 100 < 2 ^ 31) ∧
  (∀ base, spec.rep.encoding.pointer base = Ffi.bytesOfNat base 0 8) ∧
  (∀ context, spec.rep.encoding.context context = (Arg.word (spec.rep.context context)).bytes) ∧
  (∀ extra, spec.rep.encoding.extra extra = (Arg.word (spec.rep.extra extra)).bytes)

def Spec.contextArgs (spec : Spec C A K S R T V W O D) (context : C) : List Arg :=
  spec.layout.context.toList.map fun _ => .word (spec.rep.context context)

def Spec.args (spec : Spec C A K S R T V W O D) : Request C A S T D → List Arg
  | .init base context => .word base :: spec.contextArgs context
  | .alloc callback _ context => .word callback :: spec.contextArgs context
  | .push base input extra =>
    let token := match input with | .eof t | .token _ t => t
    [.word base, .int (spec.rep.major input)] ++ spec.rep.token token ++
      spec.layout.extra.toList.map (fun _ => .word (spec.rep.extra extra))
  | .finalize base => [.word base]
  | .free callback base => [.word base, .word callback]
  | .fallback major => [.int major]

def Spec.watch (spec : Spec C A K S R T V W O D) (req : Request C A S T D) (pc : Word) :
    Option (Hook × Transfer) :=
  let outer := match req with
    | .alloc callback .. => if pc = callback then some (Hook.outerAlloc, Transfer.indirect) else none
    | .free callback base => if base ≠ 0 ∧ pc = callback then
        some (Hook.outerFree, Transfer.indirect) else none
    | _ => none
  outer.orElse fun _ => spec.growth.bind fun g =>
    if pc = g.entries.limit then some (.limit, .direct)
    else if pc = g.entries.resize then some (.resize, .direct)
    else if pc = g.entries.free then some (.stackFree, .direct)
    else none

def Spec.liveAt (spec : Spec C A K S R T V W O D) (base : Word)
    (live : Live C A K S V D) (world : W) (s : XState) : Prop :=
  let l := spec.layout
  let e := spec.rep.encoding
  let mem := Bytes.view s
  let p := live.parser
  let start := live.stackStorage.start l base
  let cap := live.stackStorage.capacity l
  let slot := fun i => start + i * l.entrySize
  p.stack.length < cap ∧ start % l.entryAlign = 0 ∧
  (match live.stackStorage with
  | .inline => True
  | .external _ _ domain => ∃ growth ∈ spec.growth,
    l.capacity < cap ∧ cap ≤ growth.maxCapacity ∧ domain = growth.domain p.context) ∧
  mem.reads base.toNat l.topPtr (e.pointer (slot p.stack.length)) ∧
  mem.reads base.toNat l.basePtr (e.pointer start) ∧
  mem.reads base.toNat l.endPtr (e.pointer (slot (cap - 1))) ∧
  mem.reads start l.control (e.control spec.machine.initial) ∧
  mem.reads start l.major e.sentinelMajor ∧
  mem.readsOptional base.toNat l.context (e.context p.context) ∧
  (∀ extra ∈ p.lastExtra, mem.readsOptional base.toNat l.extra (e.extra extra)) ∧
  (∀ i entry, p.stack[i]? = some entry → Memory.EntryAt l e mem (slot (p.stack.length - i)) entry) ∧
  e.ownsValues p.stack world

def Spec.represents (spec : Spec C A K S R T V W O D) (state : State C A K S V D W)
    (s : XState) : Prop :=
  spec.rep.worldAt state s ∧
  ∀ base object, state.objects base = some object →
    base.toNat % spec.layout.objectAlign = 0 ∧
    spec.layout.objectSize ≤ object.storage.size spec.layout ∧
    (object.spans spec.layout base).Pairwise Span.disjoint ∧
    (∀ r ∈ object.spans spec.layout base, r.writable s ∧
      ∀ other obj, other ≠ base → state.objects other = some obj →
        ∀ q ∈ obj.spans spec.layout other, r.disjoint q) ∧
    ∀ live ∈ object.live, spec.liveAt base live state.world s

/-- The arena is the free part of an allocator's mapped storage at entry.
The caller can also protect arbitrary bytes, including other borrowed resources. -/
structure Frame where
  image : Silmaril.Machine.Link.Contract.Image
  stackLow : Nat
  arena : Nat → Prop
  reserved : Nat → Prop

def Request.canAllocate {C A S T D : Type} : Request C A S T D → Prop
  | .alloc .. | .push .. => True
  | _ => False

def Request.canAffectWorld {C A S T D : Type} : Request C A S T D → Prop
  | .init .. | .fallback .. => False
  | _ => True

def Spec.bounds (spec : Spec C A K S R T V W O D) (req : Request C A S T D)
    (state : State C A K S V D W) (frame : Frame) (s : XState) : Bounds where
  code := frame.image
  stackLow := frame.stackLow
  stackHigh := sp s
  writes a := (req.canAllocate ∧ frame.arena a) ∨
    (req.canAffectWorld ∧ spec.rep.worldWrites req state a) ∨
    ∃ base object, req.object = some base ∧ state.objects base = some object ∧
      ((⟨base.toNat, spec.layout.objectSize⟩ : Span).has a ∨
        ∃ live ∈ object.live, ∃ r ∈ live.stackStorage.block spec.layout, r.has a)

def Spec.frameAt (spec : Spec C A K S R T V W O D) (req : Request C A S T D)
    (state : State C A K S V D W) (frame : Frame) (s : XState) : Prop :=
  let b := spec.bounds req state frame s
  UserMemory s.m.memory ∧ Loaded frame.image s.m.memory ∧
  (match req with
  | .alloc callback .. => executable frame.image callback.toNat
  | .free callback base => base ≠ 0 → executable frame.image callback.toNat
  | _ => True) ∧
  0 < b.stackLow ∧ b.stackLow + 128 ≤ sp s ∧
  s.m.memory.Permitted .write b.stackLow (sp s - b.stackLow) ∧
  (∀ a, b.scratch a → ¬ frame.arena a ∧ ¬ spec.rep.worldWrites req state a) ∧
  (∀ a, frame.reserved a → ¬ b.scratch a ∧ ¬ b.writes a) ∧
  (∀ a, sp s ≤ a → a < sp s + 8 → ¬ b.writes a) ∧
  ∀ base object, state.objects base = some object →
    ∀ r ∈ object.spans spec.layout base, ∀ a, r.has a →
      ¬ b.scratch a ∧ ¬ frame.arena a ∧ ¬ spec.rep.worldWrites req state a ∧
      (req.object ≠ some base → ¬ b.writes a)

def Spec.ready (spec : Spec C A K S R T V W O D) (req : Request C A S T D)
    (state : State C A K S V D W) (s : XState) : Prop :=
  match req with
  | .init base context => (∃ storage, state.objects base = some ⟨storage, none⟩) ∧
      spec.rep.contextReady context state.world
  | .alloc callback domain context =>
    0 < callback.toNat ∧ callback.toNat < userLimit ∧ spec.outer.allocates callback domain ∧
      spec.rep.contextReady context state.world
  | .push base input _ => ∃ storage live, state.objects base = some ⟨storage, some live⟩ ∧
      spec.rep.contextReady live.parser.context state.world ∧ spec.rep.inputAt input state.world s
  | .finalize base => ∃ storage live, state.objects base = some ⟨storage, some live⟩ ∧
      spec.rep.contextReady live.parser.context state.world
  | .free callback base =>
    if base = 0 then spec.layout.nullFree = true
    else ∃ domain live, state.objects base = some ⟨.heap domain, some live⟩ ∧
      0 < callback.toNat ∧ callback.toNat < userLimit ∧ spec.outer.releases callback domain ∧
      spec.rep.contextReady live.parser.context state.world
  | .fallback major => (spec.fallback major).isSome

abbrev Calls := List (Invocation Hook)

/-- The native ABI supplies the concrete call receipts used by the shared lifecycle. -/
def callModel : Grammar.CallModel (Invocation Hook) where
  hook := Invocation.hook
  agrees := Invocation.agrees
  writable call span := span.writable call.final
  preserved call span := span.preserved call.entry call.final
  copied call span base := ∀ i < span.size, call.final.m.memory.bytes.get? (base.toNat + i) =
    call.entry.m.memory.bytes.get? (span.base + i)
  queryWrites low query := query.entry.m.memory.WritesWithin query.final.m.memory
    (fun a => low ≤ a ∧ a < sp query.entry)

def Growth.grammar (g : Growth C D W) : Grammar.Growth C D W :=
  ⟨g.domain, g.maxCapacity, g.limit, g.resize, g.release⟩

def Spec.grammar (spec : Spec C A K S R T V W O D) : Grammar.Spec C A K S R T V W O D :=
  ⟨spec.layout, spec.machine, spec.handler, spec.rep.context, spec.rep.encoding.ownsValues,
    spec.outer, spec.growth.map Growth.grammar, spec.fallback⟩

def Frame.resources (frame : Frame) : Grammar.Resources := ⟨frame.stackLow, frame.arena⟩

abbrev resultWord := Grammar.resultWord

abbrev Growth.atLimit (growth : Growth C D W) := growth.grammar.atLimit

abbrev Growth.queried (growth : Growth C D W) (frame : Frame) :=
  growth.grammar.queried callModel frame.resources

abbrev Growth.newCapacity (growth : Growth C D W) := growth.grammar.newCapacity

abbrev Frame.resizeResult (frame : Frame) (layout : Layout) (old : Option Span) (newSize : Nat) :=
  frame.resources.resizeResult callModel old newSize layout.entryAlign

abbrev Growth.resized (growth : Growth C D W) (contextPtr : Word) (context : C) (old : Option Span)
    (size : Nat) (world : W) (address : Option Word) (world' : W) :=
  growth.grammar.resized contextPtr context old size world address world' callModel

abbrev Reserve (spec : Spec C A K S R T V W O D) (frame : Frame) :=
  Grammar.Reserve spec.grammar callModel frame.resources

abbrev Feed (spec : Spec C A K S R T V W O D) (frame : Frame) :=
  Grammar.Feed spec.grammar callModel frame.resources

abbrev Spec.releaseStack (spec : Spec C A K S R T V W O D) :=
  spec.grammar.releaseStack callModel

abbrev Spec.dispose (spec : Spec C A K S R T V W O D) :=
  spec.grammar.dispose callModel

abbrev Outcome (spec : Spec C A K S R T V W O D) (frame : Frame) :=
  Grammar.Outcome spec.grammar callModel frame.resources

namespace Reserve
export Grammar.Reserve (room fixedFull atLimit resize)
end Reserve

namespace Feed
export Grammar.Feed (shift reduce accept error overflow)
end Feed

namespace Outcome
export Grammar.Outcome (init allocNull alloc push finalize free freeNull fallback)
end Outcome

/-- Full first-return correctness for each admitted invocation. The caller
supplies a related initial world and the actual linked callback providers.
An abstract derivation alone cannot witness this proposition. -/
def ValidCompilation (spec : Spec C A K S R T V W O D)
    (image : Silmaril.Machine.Link.Contract.Image) : Prop :=
  spec.WellFormed ∧ ImageWellFormed image ∧
  (∀ method address, spec.entries.address method = some address → executable image address.toNat) ∧
  (∀ growth ∈ spec.growth,
    let hooks := [growth.entries.limit, growth.entries.resize, growth.entries.free]
    hooks.Nodup ∧ ∀ address ∈ hooks, executable image address.toNat) ∧
  ∀ req state frame s exit address,
    frame.image = image → spec.entries.address req.method = some address → pc s = address →
    spec.watch req address = none → spec.watch req exit = none →
    callAt s exit (spec.args req) → spec.frameAt req state frame s →
    spec.represents state s → spec.ready req state s →
    Total (spec.bounds req state frame s) (spec.watch req) exit s fun calls final =>
      ∃ result events after, Outcome spec frame state req result calls events after ∧
        resultAt final result ∧ spec.represents after final ∧ spec.effectsAt req s final events

end Silmaril.Machine.Lemon.Compilation
