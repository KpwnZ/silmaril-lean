module

public import Silmaril.Machine.Lemon.Abi.Defs
public import Silmaril.Formats.Lemon.Runtime.Memory.Defs

/-! The Lemon lifecycle and its allocation and action semantics. Call receipts
and parser representations are supplied by each execution model. -/
@[expose] public section
namespace Silmaril.Machine.Lemon.Compilation

open Silmaril.X86 (Word)
open Silmaril.Formats.Lemon.Runtime
open Silmaril.Formats.Lemon.Runtime.Memory (Storage Layout)
open Native (Arg userLimit)

structure Span where
  base : Nat
  size : Nat

def Span.has (r : Span) (a : Nat) : Prop := r.base ≤ a ∧ a < r.base + r.size

def Span.disjoint (r q : Span) : Prop := r.base + r.size ≤ q.base ∨ q.base + q.size ≤ r.base

inductive StackStorage (Domain : Type) where
  | inline
  | external (base : Word) (capacity : Nat) (domain : Domain)

def StackStorage.capacity {D : Type} (layout : Layout) : StackStorage D → Nat
  | .inline => layout.capacity
  | .external _ cap _ => cap

def StackStorage.block {D : Type} (layout : Layout) : StackStorage D → Option Span
  | .inline => none
  | .external address cap _ => some ⟨address.toNat, cap * layout.entrySize⟩

def StackStorage.start {D : Type} (layout : Layout) (base : Word) : StackStorage D → Nat
  | .inline => base.toNat + layout.inlineOffset
  | .external address _ _ => address.toNat

structure Live (C A K S V D : Type) where
  parser : Parser C A K S V
  stackStorage : StackStorage D

structure Object (C A K S V D : Type) where
  storage : Storage D
  live : Option (Live C A K S V D)

def Object.spans {C A K S V D : Type} (layout : Layout) (base : Word)
    (object : Object C A K S V D) : List Span :=
  ⟨base.toNat, object.storage.size layout⟩ ::
    (object.live.bind (·.stackStorage.block layout)).toList

structure State (C A K S V D W : Type) where
  objects : Word → Option (Object C A K S V D)
  world : W

def State.set {C A K S V D W : Type} (state : State C A K S V D W)
    (base : Word) (object : Option (Object C A K S V D)) (world : W) : State C A K S V D W :=
  ⟨fun a => if a = base then object else state.objects a, world⟩

inductive Method where
  | init | alloc | push | finalize | free | fallback
  deriving DecidableEq

inductive Request (C A S T D : Type) where
  | init (base : Word) (context : C)
  | alloc (callback : Word) (domain : D) (context : C)
  | push (base : Word) (input : Input S T) (extra : A)
  | finalize (base : Word)
  | free (callback base : Word)
  | fallback (major : BitVec 32)

def Request.method {C A S T D : Type} : Request C A S T D → Method
  | .init .. => .init
  | .alloc .. => .alloc
  | .push .. => .push
  | .finalize .. => .finalize
  | .free .. => .free
  | .fallback .. => .fallback

def Request.object {C A S T D : Type} : Request C A S T D → Option Word
  | .init base _ | .push base .. | .finalize base | .free _ base => some base
  | .alloc .. | .fallback .. => none

inductive Hook where
  | outerAlloc | outerFree | limit | resize | stackFree
  deriving DecidableEq

/-- Domain membership for the caller's indirect pointers is distinct from the
context-dependent allocator used for the generated stack hooks. Allocator
relations describe semantic state such as OOM flags and bookkeeping. -/
structure Outer (D W : Type) where
  allocates : Word → D → Prop
  releases : Word → D → Prop
  allocate : D → Nat → W → Option Word → W → Prop
  release : D → Word → W → W → Prop

namespace Grammar

variable {C A K S R T V W O D Call : Type}

structure Growth (C D W : Type) where
  domain : C → D
  maxCapacity : Nat
  limit : C → W → BitVec 32
  resize : C → D → Option Span → Nat → W → Option Word → W → Prop
  release : C → D → Span → W → W → Prop

/-- Logical dependencies of the lifecycle, shared by the IR and native API. -/
structure Spec (C A K S R T V W O D : Type) where
  layout : Layout
  machine : Machine K S R T V
  handler : Handler C A K S R T V W O
  context : C → Word
  ownsValues : List (Entry K S V) → W → Prop
  outer : Outer D W
  growth : Option (Growth C D W)
  fallback : BitVec 32 → Option (BitVec 32)

/-- What the lifecycle reads from a provider's actual call and return. -/
structure CallModel (Call : Type) where
  hook : Call → Hook
  agrees : Call → List Arg → Option Arg → Prop
  writable : Call → Span → Prop
  preserved : Call → Span → Prop
  copied : Call → Span → Word → Prop
  queryWrites : Nat → Call → Prop

/-- The observations used by the lifecycle are preserved from the first model
to the second. Unobserved bytes and registers can differ. -/
structure CallModel.Refines {Other : Type} (src : CallModel Call) (dst : CallModel Other)
    (a : Call) (b : Other) : Prop where
  hook : dst.hook b = src.hook a
  agrees : ∀ args result, src.agrees a args result → dst.agrees b args result
  writable : ∀ span, src.writable a span → dst.writable b span
  preserved : ∀ span, src.preserved a span → dst.preserved b span
  copied : ∀ span base, src.copied a span base → dst.copied b span base
  queryWrites : ∀ low, src.queryWrites low a → dst.queryWrites low b

structure Resources where
  stackLow : Nat
  arena : Nat → Prop

def resultWord (p : Option Word) : Arg := .word (p.getD 0)

def Growth.atLimit (growth : Growth C D W) (context : C) (used : Nat) (world : W) : Prop :=
  (growth.limit context world).toInt ≤ (used : Int)

def Growth.queried (growth : Growth C D W) (model : CallModel Call) (resources : Resources)
    (contextPtr : Word) (context : C) (world : W) (query : Call) : Prop :=
  model.hook query = .limit ∧
  model.agrees query [.word contextPtr] (some (.int (growth.limit context world))) ∧
  model.queryWrites resources.stackLow query

def Growth.newCapacity (growth : Growth C D W) (context : C) (used : Nat) (world : W) : Nat :=
  min (2 * used + 100) (growth.limit context world).toInt.toNat

def Resources.resizeResult (resources : Resources) (model : CallModel Call)
    (old : Option Span) (newSize entryAlign : Nat) (resize : Call) (address : Option Word) : Prop :=
  match address with
  | none => ∀ r ∈ old, model.preserved resize r
  | some base =>
    let fresh : Span := ⟨base.toNat, newSize⟩
    base.toNat % entryAlign = 0 ∧ model.writable resize fresh ∧
    (∀ a, fresh.has a → resources.arena a ∨ ∃ r ∈ old, base.toNat = r.base ∧ r.has a) ∧
    ∀ r ∈ old, model.copied resize r base

def Growth.resized (growth : Growth C D W) (contextPtr : Word) (context : C) (old : Option Span)
    (size : Nat) (world : W) (address : Option Word) (world' : W) (model : CallModel Call) (call : Call) : Prop :=
  growth.resize context (growth.domain context) old size world address world' ∧
  model.hook call = .resize ∧ model.agrees call
    [.word (BitVec.ofNat 64 ((old.map Span.base).getD 0)), .word (BitVec.ofNat 64 size),
      .word contextPtr] (some (resultWord address))

/-- Actual stack allocator calls carry the parser's bound context. On a resize
failure, the old allocation remains owned. Successful realloc preserves the
old bytes in the replacement span and consumes the old allocation. -/
inductive Reserve (spec : Spec C A K S R T V W O D) (model : CallModel Call) (resources : Resources) (context : C)
    (used : Nat) : StackStorage D → W → Bool → StackStorage D → W → List Call → Prop where
  | room {stack world}
      (fits : used < stack.capacity spec.layout) :
      Reserve spec model resources context used stack world true stack world []
  | fixedFull {stack world}
      (full : used = stack.capacity spec.layout) (fixed : spec.growth = none) :
      Reserve spec model resources context used stack world false stack world []
  | atLimit {stack world query growth}
      (configured : spec.growth = some growth) (full : used = stack.capacity spec.layout)
      (defined : 2 * used + 100 < 2 ^ 31)
      (limit : growth.atLimit context used world)
      (observed : growth.queried model resources (spec.context context) context world query) :
      Reserve spec model resources context used stack world false stack world [query]
  | resize {stack world query growth resize address world' capacity}
      (configured : spec.growth = some growth) (full : used = stack.capacity spec.layout)
      (defined : 2 * used + 100 < 2 ^ 31)
      (size : capacity = growth.newCapacity context used world)
      (larger : used < capacity) (bounded : capacity ≤ growth.maxCapacity)
      (noWrap : capacity * spec.layout.entrySize < userLimit)
      (observed : growth.queried model resources (spec.context context) context world query)
      (resized : growth.resized (spec.context context) context (stack.block spec.layout)
        (capacity * spec.layout.entrySize) world address world' model resize)
      (memory : resources.resizeResult model (stack.block spec.layout)
        (capacity * spec.layout.entrySize) spec.layout.entryAlign resize address) :
      Reserve spec model resources context used stack world address.isSome
        ((address.map fun base => .external base capacity (growth.domain context)).getD stack)
        world' [query, resize]

/-- Only a shift or an empty reduction can ask for more stack. Failure runs
the existing Lemon cleanup and overflow handler on the old live entries. -/
inductive Feed (spec : Spec C A K S R T V W O D) (model : CallModel Call) (resources : Resources) (context : C) (extra : A)
    (input : Input S T) : List (Entry K S V) → StackStorage D → W →
      List (Entry K S V) → StackStorage D → W → List (Event S R O) → List Call → Prop where
  | shift {stack block block' world world' major minor target calls}
      (token : input = .token major minor)
      (action : spec.machine.decide (spec.machine.top stack) input = .shift target)
      (room : Reserve spec model resources context (stack.length + 1) block world true block' world' calls) :
      Feed spec model resources context extra input stack block world
        (⟨target, major, spec.machine.shiftValue minor⟩ :: stack) block' world' [.shift major] calls
  | reduce {stack block checked final world reserved middle after rule arity value out effects
      events growthCalls remaining}
      (action : spec.machine.decide (spec.machine.top stack) input = .reduce rule arity)
      (enough : arity ≤ stack.length)
      (room : Reserve spec model resources context ((stack.drop arity).length + 1) block world
        true checked reserved growthCalls)
      (apply : spec.handler.reduce context extra rule (stack.take arity) input reserved value middle effects)
      (rest : Feed spec model resources context extra input
        (⟨spec.machine.goto rule (spec.machine.top (stack.drop arity)), spec.machine.lhs rule, value⟩ ::
          stack.drop arity) checked middle out final after events remaining) :
      Feed spec model resources context extra input stack block world out final after
        (.reduce rule :: effects.map Event.effect ++ events) (growthCalls ++ remaining)
  | accept {root block before after effects}
      (action : spec.machine.decide root.control input = .accept)
      (apply : spec.handler.accept context extra before after effects) :
      Feed spec model resources context extra input [root] block before [] block after
        (.accept :: effects.map Event.effect) []
  | error {stack block before middle after report discard}
      (action : spec.machine.decide (spec.machine.top stack) input = .error)
      (onError : spec.handler.syntaxError context extra input before middle report)
      (onDiscard : spec.handler.discardInput context extra input middle after discard) :
      Feed spec model resources context extra input stack block before stack block after
        ([.syntaxError] ++ report.map Event.effect ++ [.discardInput] ++ discard.map Event.effect) []
  | overflow {stack block before failed middle after events effects calls}
      (action : (∃ major minor target, input = .token major minor ∧
          spec.machine.decide (spec.machine.top stack) input = .shift target) ∨
        (∃ rule, spec.machine.decide (spec.machine.top stack) input = .reduce rule 0))
      (full : Reserve spec model resources context (stack.length + 1) block before false block failed calls)
      (cleanup : Cleanup spec.handler context (some extra) stack failed middle events)
      (onOverflow : spec.handler.overflow context extra middle after effects) :
      Feed spec model resources context extra input stack block before [] block after
        (events ++ [.overflow] ++ effects.map Event.effect) calls

def Spec.releaseStack (spec : Spec C A K S R T V W O D) (model : CallModel Call) (context : C)
    (stack : StackStorage D) (before after : W) (calls : List Call) : Prop :=
  match stack with
  | .inline => after = before ∧ calls = []
  | .external base capacity domain => ∃ growth release,
    spec.growth = some growth ∧ domain = growth.domain context ∧
    growth.release context domain ⟨base.toNat, capacity * spec.layout.entrySize⟩ before after ∧
    calls = [release] ∧ model.hook release = .stackFree ∧
    model.agrees release [.word base, .word (spec.context context)] none

def Spec.dispose (spec : Spec C A K S R T V W O D) (model : CallModel Call) (live : Live C A K S V D)
    (before after : W) (events : List (Event S R O)) (calls : List Call) : Prop :=
  ∃ cleaned, Cleanup spec.handler live.parser.context live.parser.lastExtra live.parser.stack
    before cleaned events ∧ spec.ownsValues [] cleaned ∧
    spec.releaseStack model live.parser.context live.stackStorage cleaned after calls

/-- The abstract lifecycle selects the allowed register result, callback trace,
event trace and post-state. Action events are semantic events interpreted by the
supplied handler. Provider observations are taken at call and return. -/
inductive Outcome (spec : Spec C A K S R T V W O D) (model : CallModel Call) (resources : Resources)
    (before : State C A K S V D W) :
    Request C A S T D → Option Arg → List Call → List (Event S R O) → State C A K S V D W → Prop where
  | init {base storage context}
      (raw : before.objects base = some ⟨storage, none⟩) :
      Outcome spec model resources before (.init base context) none [] []
        (before.set base (some ⟨storage, some ⟨.init context, .inline⟩⟩) before.world)
  | allocNull {callback domain context call world}
      (alloc : spec.outer.allocate domain spec.layout.objectSize before.world none world)
      (observed : model.hook call = .outerAlloc ∧
        model.agrees call [.word (BitVec.ofNat 64 spec.layout.objectSize)] (some (.word 0))) :
      Outcome spec model resources before (.alloc callback domain context) (some (.word 0)) [call] []
        { before with world }
  | alloc {callback domain context call base world}
      (fresh : before.objects base = none)
      (owned : ∀ a, (⟨base.toNat, spec.layout.objectSize⟩ : Span).has a → resources.arena a)
      (memory : model.writable call ⟨base.toNat, spec.layout.objectSize⟩)
      (aligned : base.toNat % spec.layout.objectAlign = 0)
      (alloc : spec.outer.allocate domain spec.layout.objectSize before.world (some base) world)
      (observed : model.hook call = .outerAlloc ∧
        model.agrees call [.word (BitVec.ofNat 64 spec.layout.objectSize)] (some (.word base))) :
      Outcome spec model resources before (.alloc callback domain context) (some (.word base)) [call] []
        (before.set base (some ⟨.heap domain, some ⟨.init context, .inline⟩⟩) world)
  | push {base storage live input extra stack block world events calls}
      (active : before.objects base = some ⟨storage, some live⟩)
      (feed : Feed spec model resources live.parser.context extra input live.parser.stack live.stackStorage
        before.world stack block world events calls) :
      Outcome spec model resources before (.push base input extra) none calls events
        (before.set base (some ⟨storage, some ⟨⟨live.parser.context, some extra, stack⟩, block⟩⟩) world)
  | finalize {base storage live world events calls}
      (active : before.objects base = some ⟨storage, some live⟩)
      (dispose : spec.dispose model live before.world world events calls) :
      Outcome spec model resources before (.finalize base) none calls events
        (before.set base (some ⟨storage, none⟩) world)
  | free {callback base domain live cleaned world events calls call}
      (active : before.objects base = some ⟨.heap domain, some live⟩)
      (dispose : spec.dispose model live before.world cleaned events calls)
      (free : spec.outer.release domain base cleaned world)
      (observed : model.hook call = .outerFree ∧ model.agrees call [.word base] none) :
      Outcome spec model resources before (.free callback base) none (calls ++ [call]) events
        (before.set base none world)
  | freeNull {callback}
      (enabled : spec.layout.nullFree = true) :
      Outcome spec model resources before (.free callback 0) none [] [] before
  | fallback {major result}
      (query : spec.fallback major = some result) :
      Outcome spec model resources before (.fallback major) (some (.int result)) [] [] before

end Grammar
end Silmaril.Machine.Lemon.Compilation
