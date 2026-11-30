module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Examples.Example1.Defs
public import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.MemoryWorld
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.World
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Resource.Thms

/-!
World satisfaction for exclusive singleton heaplets. The stack slot always
owns its cell, while the mutable reborrow recovers its cell only when an
enabled item survives.
-/


public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example1

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity
open Iris Iris.Algebra Iris.ORA Iris.Std.PartialMap Iris.Std.LawfulPartialMap
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

abbrev cell (loc : Location) (ss st : Scalar) : Res.HeapletR :=
  singleton loc (toAgree (DiscreteO.mk (ss, st)))

def owns (id : Nat) (kind : Res.TagKind) (h : Res.HeapletR) : Res :=
  (singleton id (kind.encode, h), ∅)

abbrev OwnsCell (r : Res) (id : Nat) (kind : Res.TagKind) (loc : Location) (ss st : Scalar) : Prop :=
  get? r.1 id = some (kind.encode, cell loc ss st)

theorem own_lookup (id : Nat) (kind : Res.TagKind) (h : Res.HeapletR) :
    get? (owns id kind h).1 id = some (kind.encode, h) :=
  get?_singleton_eq rfl

theorem own_op {r : Res} {id : Nat} {kind : Res.TagKind} {h : Res.HeapletR}
    (absent : get? r.1 id = none) :
    r • owns id kind h = (insert r.1 id (kind.encode, h), r.2) := by
  apply Prod.ext
  · exact comm'.trans (Heap.insert_eq_singleton_op_singleton absent).symm
  · exact Heap.op_empty_right

theorem own_valid {r : Res} {id : Nat} {kind : Res.TagKind} {h : Res.HeapletR}
    (valid : ✓ r) (hv : ✓ h) (absent : get? r.1 id = none) :
    ✓ (r • owns id kind h) := by
  rw [own_op absent]
  exact ⟨Heap.insert_valid ⟨by cases kind <;> trivial, hv⟩ valid.1, valid.2⟩

theorem valid_cell (loc : Location) (ss st : Scalar) : ✓ cell loc ss st :=
  Heap.singleton_valid_iff.mpr Agree.toAgree_valid

theorem own_absent {r : Res} {id : Nat} {kind : Res.TagKind} {h : Res.HeapletR}
    (privateKind : kind ≠ .publicTag) (valid : ✓ (r • owns id kind h)) : get? r.1 id = none := by
  have ok := Heap.valid_get? (i := id) valid.1
  change ✓ get? (r.1 • (owns id kind h).1) id at ok
  rw [Heap.get?_op, own_lookup] at ok
  cases got : get? r.1 id with
  | none => rfl
  | some entry =>
    rw [got] at ok
    obtain ⟨k, h'⟩ := entry
    have bad : ✓ (k • kind.encode) := ok.1
    cases kind with
    | «local» => cases k <;> contradiction
    | unique =>
      cases k with
      | inr k => cases k <;> contradiction
      | _ => contradiction
    | publicTag => exact (privateKind rfl).elim

theorem own_at {r : Res} {id : Nat} {kind : Res.TagKind} {h : Res.HeapletR}
    (absent : get? r.1 id = none) :
    get? (r • owns id kind h).1 id = some (kind.encode, h) := by
  rw [own_op absent]
  exact get?_insert_eq rfl

theorem own_off {r : Res} {id other : Nat} {kind : Res.TagKind} {h : Res.HeapletR}
    (absent : get? r.1 id = none) (ne : id ≠ other) :
    get? (r • owns id kind h).1 other = get? r.1 other := by
  rw [own_op absent]
  exact get?_insert_ne ne

theorem own_calls (r : Res) (id : Nat) (kind : Res.TagKind) (h : Res.HeapletR) :
    (r • owns id kind h).2 = r.2 :=
  Heap.op_empty_right

private theorem kind_inj {kind kind' : Res.TagKind} (h : kind.encode = kind'.encode) :
    kind = kind' := by
  cases kind <;> cases kind' <;> first | rfl | cases h

theorem cell_at {loc loc' : Location} {ss st ss' st' : Scalar}
    (h : get? (cell loc ss st) loc' = some (toAgree (DiscreteO.mk (ss', st')))) :
    loc = loc' ∧ ss = ss' ∧ st = st' := by
  by_cases eq : loc = loc'
  · subst loc'
    rw [get?_singleton_eq rfl] at h
    have eq : DiscreteO.mk (ss, st) = DiscreteO.mk (ss', st') :=
      Agree.toAgree_inj (Option.some.inj h)
    exact ⟨rfl, Prod.mk.inj (DiscreteO.mk.inj eq)⟩
  · rw [get?_singleton_ne eq] at h
    contradiction

theorem own_cell {r : Res} {s t : State} {id : Nat} {kind : Res.TagKind}
    {loc : Location} {ss st : Scalar} (w : Res.Wsat r s t) (lookup : OwnsCell r id kind loc ss st)
    (pre : Res.TagInvPre kind id loc t) :
    t.memory.heap[loc]? = some st ∧ s.memory.heap[loc]? = some ss ∧ Res.TagInvPost kind id loc t :=
  (w.tagInv id kind _ lookup).2 loc ss st (get?_singleton_eq rfl) pre

theorem own_cell_bound {r : Res} {s t : State} {id : Nat} {kind : Res.TagKind}
    {loc : Location} {ss st : Scalar} (w : Res.Wsat r s t)
    (lookup : OwnsCell r id kind loc ss st) : id < t.nextTag :=
  (w.tagInv id kind _ lookup).1

/-- Add a fresh owned cell to a world whose physical state already satisfies its invariant. -/
theorem add_cell {r : Res} {s t : State} {id : Nat} {kind : Res.TagKind}
    {loc : Location} {ss st : Scalar} (w : Res.Wsat r s t)
    (fresh : get? r.1 id = none) (bound : id < t.nextTag)
    (src : s.memory.heap[loc]? = some ss) (tgt : t.memory.heap[loc]? = some st)
    (post : Res.TagInvPost kind id loc t) :
    Res.Wsat (r • owns id kind (cell loc ss st)) s t := by
  have valid := own_valid (kind := kind) w.valid (valid_cell loc ss st) fresh
  refine ⟨w.sourceWf, w.targetWf, valid, ?_, ?_, w.stateRel.1, w.stateRel.2.1,
    w.stateRel.2.2.1, w.stateRel.2.2.2.1, ?_⟩
  · intro i k h found
    by_cases eq : id = i
    · subst i
      rw [own_at fresh] at found
      obtain ⟨same, rfl⟩ := Prod.mk.inj (Option.some.inj found)
      have eq := kind_inj same
      subst k
      refine ⟨bound, ?_⟩
      intro l a b got _
      obtain ⟨rfl, rfl, rfl⟩ := cell_at got
      exact ⟨tgt, src, post⟩
    · rw [own_off fresh eq] at found
      exact w.tagInv i k h found
  · exact fun c p found => w.callInv c p (by simpa only [own_calls] using found)
  · intro l live
    rcases w.stateRel.2.2.2.2 l live with pub | ⟨tag, k, h, found, hh, priv⟩
    · left
      intro b got
      obtain ⟨a, ha, rel⟩ := pub b got
      cases Res.scalarRel_eq rel
      exact ⟨b, ha, scalar_mono valid rel⟩
    · have ne : id ≠ tag := by
        rintro rfl
        rw [fresh] at found
        contradiction
      exact .inr ⟨tag, k, h, (own_off fresh ne).trans found, hh, by simpa only [own_calls]⟩

/-- Replacing an exclusive cell does not change the public-tag relation. -/
theorem scalar_replace {r : Res} {id : Nat} {kind : Res.TagKind} {old new : Res.HeapletR}
    {a : Scalar} (priv : kind ≠ .publicTag) (absent : get? r.1 id = none)
    (rel : Res.ScalarRel (r • owns id kind old) a a) :
    Res.ScalarRel (r • owns id kind new) a a := by
  cases a with
  | ptr loc tag =>
    cases tag with
    | untagged => exact rel
    | tagged tag =>
      obtain ⟨h, found⟩ := rel.2.2
      have ne : id ≠ tag := by
        rintro rfl
        rw [own_at absent] at found
        exact priv (kind_inj (Prod.mk.inj (Option.some.inj found)).1)
      exact ⟨rfl, rfl, h, (own_off absent ne).trans ((own_off absent ne).symm.trans found)⟩
  | _ => exact rel

/-- The other logical cells and calls survive a one-location edit with the
same exclusive tag. The caller supplies the edited cell's new interpretation. -/
theorem replace_cell {r : Res} {s t s' t' : State} {id : Nat} {kind : Res.TagKind}
    {loc : Location} {ss st : Scalar} {new : Res.HeapletR}
    (priv : kind ≠ .publicTag)
    (w : Res.Wsat (r • owns id kind (cell loc ss st)) s t)
    (sw : s'.Wf) (tw : t'.Wf) (stateEq : s'.memory.stacks = t'.memory.stacks ∧
      s'.nextTag = t'.nextTag ∧ s'.calls = t'.calls ∧ s'.nextCall = t'.nextCall)
    (tags : t'.nextTag = t.nextTag) (calls : t'.calls = t.calls)
    (hv : ✓ new)
    (outside : ∀ l : Location, l ≠ loc →
      s'.memory.heap[l]? = s.memory.heap[l]? ∧ t'.memory.heap[l]? = t.memory.heap[l]? ∧
      t'.memory.stacks[l]? = t.memory.stacks[l]?)
    (other : ∀ i, i ≠ id → ∀ k h, get? r.1 i = some (k.encode, h) → ∀ a b,
      get? h loc = some (toAgree (DiscreteO.mk (a, b))) → Res.TagInvPre k i loc t' →
      t'.memory.heap[loc]? = some b ∧ s'.memory.heap[loc]? = some a ∧ Res.TagInvPost k i loc t')
    (owned : ∀ l a b, get? new l = some (toAgree (DiscreteO.mk (a, b))) →
      Res.TagInvPre kind id l t' →
      t'.memory.heap[l]? = some b ∧ s'.memory.heap[l]? = some a ∧ Res.TagInvPost kind id l t')
    (keepCall : ∀ item stack, item.isProtected t.calls = true →
      t.memory.stacks[loc]? = some stack → item ∈ stack →
      ∃ next, t'.memory.stacks[loc]? = some next ∧ item ∈ next)
    (liveAt : (t'.memory.heap[loc]?).isSome →
      Res.PublicLoc (r • owns id kind new) loc s' t' ∨
        ∃ tag, Res.PrivateLoc (r • owns id kind new) loc tag) :
    Res.Wsat (r • owns id kind new) s' t' := by
  let old := cell loc ss st
  have absent := own_absent priv w.valid
  have valid := own_valid (kind := kind) (valid_op_left w.valid) hv absent
  refine ⟨sw, tw, valid, ?_, ?_, stateEq.1, stateEq.2.1, stateEq.2.2.1, stateEq.2.2.2, ?_⟩
  · intro i k h found
    by_cases eq : id = i
    · subst i
      rw [own_at absent] at found
      obtain ⟨same, rfl⟩ := Prod.mk.inj (Option.some.inj found)
      have eq := kind_inj same
      subst k
      exact ⟨tags ▸ (w.tagInv id kind old (own_at absent)).1, owned⟩
    · rw [own_off absent eq] at found
      obtain ⟨bounded, inv⟩ := w.tagInv i k h ((own_off absent eq).trans found)
      refine ⟨tags ▸ bounded, ?_⟩
      intro l a b got pre
      by_cases atCell : l = loc
      · subst l
        exact other i (Ne.symm eq) k h found a b got pre
      · obtain ⟨hs, ht, stacks⟩ := outside l atCell
        have before : Res.TagInvPre k i l t := by
          cases k
          · trivial
          · simpa only [Res.TagInvPre, stacks] using pre
          · simpa only [Res.TagInvPre, stacks] using pre
        obtain ⟨beforeT, beforeS, post⟩ := inv l a b got before
        exact ⟨ht.trans beforeT, hs.trans beforeS, by
          cases k <;> simpa only [Res.TagInvPost, stacks] using post⟩
  · intro c p found
    obtain ⟨active, inv⟩ := w.callInv c p (by simpa only [own_calls] using found)
    refine ⟨calls ▸ active, ?_⟩
    intro i ls lookup
    obtain ⟨bounded, cells⟩ := inv i ls lookup
    refine ⟨tags ▸ bounded, ?_⟩
    intro l mem
    obtain ⟨stack, pm, got, item, enabled⟩ := cells l mem
    by_cases atCell : l = loc
    · subst l
      have isProtected : (Item.mk pm (.tagged i) (some c)).isProtected t.calls = true :=
        decide_eq_true active
      obtain ⟨next, h, it⟩ := keepCall _ _ isProtected got item
      exact ⟨next, pm, h, it, enabled⟩
    · exact ⟨stack, pm, (outside l atCell).2.2.trans got, item, enabled⟩
  · intro l live
    by_cases atCell : l = loc
    · subst l
      exact liveAt live
    · obtain ⟨hs, ht, _⟩ := outside l atCell
      rw [ht] at live
      rcases w.stateRel.2.2.2.2 l live with pub | ⟨i, k, h, found, hh, privacy⟩
      · left
        intro b got
        obtain ⟨a, ha, rel⟩ := pub b (ht.symm.trans got)
        cases Res.scalarRel_eq rel
        exact ⟨b, hs.trans ha, scalar_replace priv absent rel⟩
      · have ne : id ≠ i := by
          rintro rfl
          rw [own_at absent] at found
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj found)
          rw [get?_singleton_ne (Ne.symm atCell)] at hh
          contradiction
        exact .inr ⟨i, k, h, (own_off absent ne).trans ((own_off absent ne).symm.trans found),
          hh, by simpa only [own_calls] using privacy⟩

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example1
