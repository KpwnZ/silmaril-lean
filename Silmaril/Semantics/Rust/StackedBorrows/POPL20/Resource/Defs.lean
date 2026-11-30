module

public import Iris.Algebra.Agree
public import Iris.Algebra.Csum
public import Iris.Algebra.Excl
public import Iris.Algebra.Heap
public import Iris.Std.HeapInstances
public import Std.Data.ExtTreeSet
public import Batteries.Data.List.Basic
public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.ExpressionHead.Defs

/-!
# POPL 2020 simulation resources and world satisfaction

The finite maps and resource operations follow the frozen
[`sim/cmra.v`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/cmra.v#L8-42).
Lean Iris uses equality for OFE equivalence. Agreement heaplets still carry
both scalars, and a valid call-map entry has one exclusive owner.
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

open Iris Iris.Algebra Iris.Std.PartialMap

namespace Res

/-- Lexicographic order on the fields of the paper's locations. -/
scoped instance : Ord Location :=
  (lexOrd : Ord (Nat × Int)).on fun loc => (loc.block.predecessor, loc.offset)

scoped instance : Std.TransOrd Location :=
  inferInstanceAs (Std.TransCmp
    (compareOn (fun (loc : Location) => (loc.block.predecessor, loc.offset)) (ord := lexOrd)))

scoped instance : Std.LawfulEqOrd Location where
  eq_of_compare {a b} h := by
    have key := @Std.LawfulEqOrd.eq_of_compare (Nat × Int) lexOrd inferInstance _ _ h
    rcases a with ⟨⟨a⟩, x⟩
    rcases b with ⟨⟨b⟩, y⟩
    simpa using key
  compare_self {a} :=
    @Std.ReflOrd.compare_self (Nat × Int) lexOrd inferInstance (a.block.predecessor, a.offset)

inductive TagKind where
  | local
  | unique
  | publicTag

abbrev TagKindR := Csum (Excl Unit) (Csum (Excl Unit) Unit)

def TagKind.encode : TagKind → TagKindR
  | .local => .inl (.excl ())
  | .unique => .inr (.inl (.excl ()))
  | .publicTag => .inr (.inr ())

abbrev LocationMap (α : Type) := Std.ExtTreeMap Location α compare
abbrev IdMap (α : Type) := Std.ExtTreeMap Nat α compare
abbrev Heaplet := LocationMap (Scalar × Scalar)
abbrev HeapletR := LocationMap (Agree (DiscreteO (Scalar × Scalar)))
abbrev TagMap := IdMap (TagKind × Heaplet)
abbrev TagMapR := IdMap (TagKindR × HeapletR)
abbrev Locations := Std.ExtTreeSet Location compare
abbrev TagLocations := IdMap Locations
abbrev CallMap := IdMap TagLocations
abbrev CallMapR := IdMap (Excl (DiscreteO TagLocations))

def Heaplet.encode (heaplet : Heaplet) : HeapletR :=
  Iris.Std.PartialMap.map (fun pair => toAgree (DiscreteO.mk pair)) heaplet

def TagMap.encode (tags : TagMap) : TagMapR :=
  Iris.Std.PartialMap.map (fun (kind, heaplet) => (kind.encode, heaplet.encode)) tags

def CallMap.encode (calls : CallMap) : CallMapR :=
  Iris.Std.PartialMap.map (fun locations => .excl (DiscreteO.mk locations)) calls

end Res

/-- Frozen `resUR`, the product of the tag and call map algebras. -/
abbrev Res := Res.TagMapR × Res.CallMapR

namespace Res

/-- Frozen `res_tag`. -/
def tagToken (tag : Nat) (kind : TagKind) (heaplet : Heaplet) : Res :=
  (singleton tag (kind.encode, heaplet.encode), ∅)

/-- Frozen `res_cs`. -/
def callToken (call : CallId) (protection : TagLocations) : Res :=
  (∅, singleton call (.excl (DiscreteO.mk protection)))

/-- Frozen `init_res`. The initial active call owns an empty protection map. -/
def initial : Res := callToken 0 ∅

/-- Frozen `arel`. A tagged pointer must have a public tag in the resource. -/
def ScalarRel (r : Res) : Scalar → Scalar → Prop
  | .poison, .poison => True
  | .int x, .int y => x = y
  | .fnPtr f, .fnPtr g => f = g
  | .ptr l t, .ptr l' t' =>
    l = l' ∧ t = t' ∧
      match t with
      | .untagged => True
      | .tagged id => ∃ h, get? r.1 id = some (TagKind.publicTag.encode, h)
  | _, _ => False

def ValueRel (r : Res) : Value → Value → Prop := List.Forall₂ (ScalarRel r)

/-- Places relate as singleton pointer values with equal pointee types. -/
def ResultRel (r : Res) : Result → Result → Prop
  | .value vs, .value vt => ValueRel r vs vt
  | .place ls ts tys, .place lt tt tyt =>
    ValueRel r [.ptr ls ts] [.ptr lt tt] ∧ tys = tyt
  | _, _ => False

/-- The public tags in the maximal shared-read-only prefix, ignoring untagged entries. -/
def activeSRO (stack : Stack) : List Nat :=
  taggedIds (stack.takeWhile fun item => item.permission == .sharedRO)

def TagInvPre (kind : TagKind) (tag : Nat) (loc : Location) (tgt : State) : Prop :=
  match kind with
  | .local => True
  | _ => ∃ stack perm protector, tgt.memory.stacks[loc]? = some stack ∧
      ⟨perm, .tagged tag, protector⟩ ∈ stack ∧ perm ≠ .disabled

def TagInvPost (kind : TagKind) (tag : Nat) (loc : Location) (tgt : State) : Prop :=
  match kind with
  | .local => tgt.memory.stacks[loc]? = some [⟨.unique, .tagged tag, none⟩]
  | .unique => ∃ protector rest,
      tgt.memory.stacks[loc]? = some (⟨.unique, .tagged tag, protector⟩ :: rest)
  | .publicTag => ∃ stack, tgt.memory.stacks[loc]? = some stack ∧ tag ∈ activeSRO stack

def TagInv (r : Res) (src tgt : State) : Prop :=
  ∀ tag kind heaplet, get? r.1 tag = some (kind.encode, heaplet) →
    tag < tgt.nextTag ∧ ∀ loc ss st,
      get? heaplet loc = some (toAgree (DiscreteO.mk (ss, st))) →
      TagInvPre kind tag loc tgt →
      tgt.memory.heap[loc]? = some st ∧ src.memory.heap[loc]? = some ss ∧
        TagInvPost kind tag loc tgt

def CallInv (r : Res) (tgt : State) : Prop :=
  ∀ call (protection : TagLocations), get? r.2 call = some (.excl (DiscreteO.mk protection)) →
    call ∈ tgt.calls ∧ ∀ tag (locations : Locations), get? protection tag = some locations →
      tag < tgt.nextTag ∧ ∀ loc ∈ locations,
        ∃ stack perm, tgt.memory.stacks[loc]? = some stack ∧
          ⟨perm, .tagged tag, some call⟩ ∈ stack ∧ perm ≠ .disabled

def PrivateLoc (r : Res) (loc : Location) (tag : Nat) : Prop :=
  ∃ (kind : TagKind) (heaplet : HeapletR), get? r.1 tag = some (kind.encode, heaplet) ∧
    (get? heaplet loc).isSome ∧
    (kind = .local ∨ (kind = .unique ∧
      ∃ (call : CallId) (protection : TagLocations) (locations : Locations),
        get? r.2 call = some (.excl (DiscreteO.mk protection)) ∧
        get? protection tag = some locations ∧ loc ∈ locations))

def PublicLoc (r : Res) (loc : Location) (src tgt : State) : Prop :=
  ∀ st, tgt.memory.heap[loc]? = some st →
    ∃ ss, src.memory.heap[loc]? = some ss ∧ ScalarRel r ss st

def StateRel (r : Res) (src tgt : State) : Prop :=
  src.memory.stacks = tgt.memory.stacks ∧ src.nextTag = tgt.nextTag ∧
    src.calls = tgt.calls ∧ src.nextCall = tgt.nextCall ∧
    ∀ (loc : Location), (tgt.memory.heap[loc]?).isSome →
      PublicLoc r loc src tgt ∨ ∃ tag, PrivateLoc r loc tag

/-- Frozen [`wsat`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/invariant.v#L13-107). -/
structure Wsat (r : Res) (src tgt : State) : Prop where
  sourceWf : src.Wf
  targetWf : tgt.Wf
  valid : ✓ r
  tagInv : TagInv r src tgt
  callInv : CallInv r tgt
  stateRel : StateRel r src tgt

/-- Frozen [`end_call_sat`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/invariant.v#L104-107).
Call exit requires ownership of the call with an empty protection map. -/
def EndCallSat (r : Res) (call : CallId) : Prop :=
  get? r.2 call = some (.excl (DiscreteO.mk (∅ : TagLocations)))

/-- The resource returned by the frozen `EndCall` case, with the call entry removed. -/
def eraseCall (r : Res) (call : CallId) : Res :=
  (r.1, delete r.2 call)

end Res
end Silmaril.Semantics.Rust.StackedBorrows.POPL20
