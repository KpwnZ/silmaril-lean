module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Resource.Defs
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Resource.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Lifecycle.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Iris Iris.Algebra Iris.ORA Iris.Std.PartialMap Iris.Std.LawfulPartialMap
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

/-- A marker for a public tag carries no heap assertions. -/
abbrev PublicTag (r : Res) (tag : Nat) : Prop :=
  ∃ h, get? r.1 tag = some (Res.TagKind.publicTag.encode, h)

theorem public_op_left {r frame : Res} {tag : Nat}
    (valid : ✓ (r • frame)) (pub : PublicTag r tag) : PublicTag (r • frame) tag := by
  obtain ⟨h, own⟩ := pub
  have cell := Heap.valid_get? (i := tag) valid.1
  change ✓ get? (r.1 • frame.1) tag at cell
  change ∃ h, get? (r.1 • frame.1) tag = some (Res.TagKind.publicTag.encode, h)
  rw [Heap.get?_op, own] at cell
  rw [Heap.get?_op, own]
  cases other : get? frame.1 tag with
  | none => exact ⟨h, rfl⟩
  | some entry =>
    rcases entry with ⟨kind, h'⟩
    rw [other] at cell
    cases kind with
    | invalid => exact False.elim (show False from cell.1)
    | inl k => exact False.elim (show False from cell.1)
    | inr k =>
      cases k with
      | invalid => exact False.elim (show False from cell.1)
      | inl k => exact False.elim (show False from cell.1)
      | inr k => exact ⟨h • h', rfl⟩

theorem public_core {r : Res} {tag : Nat} (pub : PublicTag r tag) : PublicTag (core r) tag := by
  obtain ⟨h, own⟩ := pub
  refine ⟨core h, ?_⟩
  change get? (core r.1) tag = _
  rw [Heap.get?_core, own]
  rfl

theorem public_op_right {r frame : Res} {tag : Nat}
    (valid : ✓ (frame • r)) (pub : PublicTag r tag) : PublicTag (frame • r) tag := by
  rw [comm'] at valid ⊢
  exact public_op_left valid pub

theorem public_not_private {r : Res} {tag : Nat} {k : Res.TagKind} {h : Res.HeapletR}
    (pub : PublicTag r tag) (privateTag : k ≠ .publicTag)
    (lookup : get? r.1 tag = some (k.encode, h)) : False := by
  obtain ⟨_, own⟩ := pub
  rw [lookup] at own
  have eq := congrArg Prod.fst (Option.some.inj own)
  cases k
  · cases eq
  · cases eq
  · exact privateTag rfl

theorem scalar_mono {r frame : Res} {s : Scalar}
    (valid : ✓ (r • frame)) (rel : Res.ScalarRel r s s) : Res.ScalarRel (r • frame) s s := by
  cases s with
  | ptr l t =>
    refine ⟨rfl, rfl, ?_⟩
    cases t with
    | untagged => trivial
    | tagged id => exact public_op_left valid rel.2.2
  | _ => trivial

theorem scalar_core {r : Res} {s : Scalar}
    (rel : Res.ScalarRel r s s) : Res.ScalarRel (core r) s s := by
  cases s with
  | ptr l t =>
    refine ⟨rfl, rfl, ?_⟩
    cases t with
    | untagged => trivial
    | tagged id => exact public_core rel.2.2
  | _ => trivial

theorem value_eq {r : Res} {vs vt : Value} (rel : Res.ValueRel r vs vt) : vs = vt := by
  induction rel with
  | nil => rfl
  | cons head _ ih => rw [Res.scalarRel_eq head, ih]

theorem value_refl_iff {r : Res} {v : Value} :
    Res.ValueRel r v v ↔ ∀ s ∈ v, Res.ScalarRel r s s := by
  induction v with
  | nil => simp [Res.ValueRel]
  | cons s v ih =>
    simp only [Res.ValueRel, List.forall₂_cons, List.mem_cons, forall_eq_or_imp] at ih ⊢
    rw [ih]

theorem value_mono {r frame : Res} {v : Value}
    (valid : ✓ (r • frame)) (rel : Res.ValueRel r v v) : Res.ValueRel (r • frame) v v :=
  value_refl_iff.mpr fun s mem => scalar_mono valid (value_refl_iff.mp rel s mem)

theorem value_core {r : Res} {v : Value} (rel : Res.ValueRel r v v) :
    Res.ValueRel (core r) v v :=
  value_refl_iff.mpr fun s mem => scalar_core (value_refl_iff.mp rel s mem)

theorem heap_domain {r : Res} {s t : State} (w : Res.Wsat r s t) (loc : Location) :
    (s.memory.heap[loc]?).isSome ↔ (t.memory.heap[loc]?).isSome := by
  rw [w.sourceWf.domains, w.targetWf.domains, w.stateRel.1]

theorem fresh_block {r : Res} {s t : State} (w : Res.Wsat r s t) :
    s.memory.heap.freshBlock = t.memory.heap.freshBlock := by
  have le (a b : Heap) (dom : ∀ loc : Location, (a[loc]?).isSome ↔ (b[loc]?).isSome) :
      a.freshBlock.predecessor ≤ b.freshBlock.predecessor := by
    apply (freshBlock_le_iff _ _).2
    intro loc live
    exact (freshBlock_le_iff _ _).1 (Nat.le_refl _) loc ((dom loc).1 live)
  exact Block.mk.injEq .. |>.mpr (Nat.le_antisymm (le _ _ (heap_domain w))
    (le _ _ fun loc => (heap_domain w loc).symm))

theorem tag_kind_valid {k : Res.TagKindR} (valid : ✓ k) : ∃ kind : Res.TagKind, k = kind.encode := by
  cases k with
  | invalid => contradiction
  | inl a =>
    cases a with
    | invalid => contradiction
    | excl a => cases a; exact ⟨.local, rfl⟩
  | inr b =>
    cases b with
    | invalid => contradiction
    | inl a =>
      cases a with
      | invalid => contradiction
      | excl a => cases a; exact ⟨.unique, rfl⟩
    | inr a => cases a; exact ⟨.publicTag, rfl⟩

theorem nextTag_absent {r : Res} {s t : State} (w : Res.Wsat r s t) :
    get? r.1 t.nextTag = none := by
  cases lookup : get? r.1 t.nextTag with
  | none => rfl
  | some entry =>
    obtain ⟨kind, heaplet⟩ := entry
    obtain ⟨decoded, rfl⟩ := tag_kind_valid (Heap.valid_get?_valid w.valid.1 lookup).1
    exact (Nat.lt_irrefl _ (w.tagInv _ _ _ lookup).1).elim

abbrev publicToken (tag : Nat) : Res := Res.tagToken tag .publicTag ∅

theorem public_token_lookup (tag : Nat) :
    get? (publicToken tag).1 tag = some (Res.TagKind.publicTag.encode, ∅) := by
  change get? (singleton tag (Res.TagKind.publicTag.encode, Res.Heaplet.encode ∅) : Res.TagMapR)
    tag = _
  rw [get?_singleton_eq rfl, Res.Heaplet.encode, map_empty]

theorem public_token_op {r : Res} {tag : Nat} (absent : get? r.1 tag = none) :
    r • publicToken tag = (insert r.1 tag (Res.TagKind.publicTag.encode, ∅), r.2) := by
  apply Prod.ext
  · have eq := Heap.insert_eq_singleton_op_singleton (x := (Res.TagKind.publicTag.encode, ∅)) absent
    change r.1 • singleton tag (Res.TagKind.publicTag.encode, Res.Heaplet.encode ∅) = _
    rw [Res.Heaplet.encode, map_empty]
    exact comm'.trans eq.symm
  · exact Heap.op_empty_right

theorem public_token_valid {r : Res} {tag : Nat} (absent : get? r.1 tag = none)
    (valid : ✓ r) : ✓ (r • publicToken tag) := by
  rw [public_token_op absent]
  exact ⟨Heap.insert_valid ⟨trivial, Heap.valid_empty⟩ valid.1, valid.2⟩

theorem public_token_new {r : Res} {tag : Nat} (valid : ✓ (r • publicToken tag)) :
    PublicTag (r • publicToken tag) tag := public_op_right valid ⟨_, public_token_lookup tag⟩

theorem scalar_frame {r frame : Res} {s : Scalar}
    (valid : ✓ (frame • r)) (rel : Res.ScalarRel r s s) : Res.ScalarRel (frame • r) s s := by
  rw [comm'] at valid ⊢
  exact scalar_mono valid rel

theorem valid_local {r frame : Res} (valid : ✓ (frame • r)) : ✓ r :=
  valid_op_right frame r valid

theorem combine_frame_core (frame r : Res) : frame • (r • core (frame • r)) = frame • r := by
  rw [assoc', op_core]

theorem public_untag {r : Res} {loc : Location} {tag : Tag}
    (rel : Res.ScalarRel r (.ptr loc tag) (.ptr loc tag)) (id : Nat)
    {k : Res.TagKind} {h : Res.HeapletR} (privateTag : k ≠ .publicTag)
    (lookup : get? r.1 id = some (k.encode, h)) : tag ≠ .tagged id := by
  rintro rfl
  exact public_not_private rel.2.2 privateTag lookup

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity
