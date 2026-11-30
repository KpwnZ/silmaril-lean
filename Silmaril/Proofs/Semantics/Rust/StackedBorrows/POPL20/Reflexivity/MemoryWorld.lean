module

public import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Syntax
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Memory.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Thms
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Stack
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Resources

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Iris Iris.Algebra Iris.ORA Iris.Std.PartialMap
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

/-- A live borrow item and the stack containing it. -/
def LiveItem (stack : Option Stack) (item : Item) : Prop :=
  ∃ stk, stack = some stk ∧ item ∈ stk ∧ item.permission ≠ .disabled

/-- The stack facts needed to retain the old logical heaplets and protectors.
`heapKept` is the equality of both scalar lookups at the cell. -/
structure CellFrame (r : Res) (calls : ActiveCalls) (bound : Nat) (heapKept : Prop)
    (before after : Option Stack) : Prop where
  localTag : ∀ {id h}, get? r.1 id = some (Res.TagKind.local.encode, h) →
    before = some [⟨.unique, .tagged id, none⟩] →
    heapKept ∧ after = some [⟨.unique, .tagged id, none⟩]
  oldItem : ∀ {item id}, item.tag = .tagged id → id < bound →
    LiveItem after item → LiveItem before item
  uniqueHead : ∀ {id h item tail}, get? r.1 id = some (Res.TagKind.unique.encode, h) →
    item.tag = .tagged id → item.permission = .unique → id < bound →
    before = some (item :: tail) → LiveItem after item →
    heapKept ∧ ∃ rest, after = some (item :: rest)
  sharedHead : ∀ {item id stk}, item.tag = .tagged id → id < bound →
    before = some stk → id ∈ Res.activeSRO stk → LiveItem after item →
    heapKept ∧ ∃ next, after = some next ∧ id ∈ Res.activeSRO next
  keepsProtected : ∀ {item}, item.isProtected calls = true → LiveItem before item →
    LiveItem after item

theorem cell_unchanged {r : Res} {calls : ActiveCalls} {bound : Nat} {heapKept : Prop}
    {before after : Option Stack} (same : after = before) (heaps : heapKept) :
    CellFrame r calls bound heapKept before after := by
  subst after
  exact ⟨fun _ h => ⟨heaps, h⟩, fun _ _ h => h, fun _ _ _ _ h _ => ⟨heaps, _, h⟩,
    fun _ _ h m _ => ⟨heaps, _, h, m⟩, fun _ h => h⟩

private theorem item_protected {c : CallId} {calls : ActiveCalls} (inCall : c ∈ calls)
    (perm : Permission) (id : Nat) : (Item.mk perm (.tagged id) (some c)).isProtected calls = true :=
  decide_eq_true inCall

theorem wsat_edit {r : Res} {s t s' t' : State} (world : Res.Wsat r s t)
    (swf : s'.Wf) (twf : t'.Wf) (stacks : s'.memory.stacks = t'.memory.stacks)
    (tags : s'.nextTag = t'.nextTag) (callEq : s'.calls = t'.calls)
    (nextCall : s'.nextCall = t'.nextCall)
    (calls : t'.calls = t.calls) (counter : t.nextTag ≤ t'.nextTag)
    (cells : ∀ loc : Location, CellFrame r t.calls t.nextTag
      (s'.memory.heap[loc]? = s.memory.heap[loc]? ∧ t'.memory.heap[loc]? = t.memory.heap[loc]?)
      t.memory.stacks[loc]? t'.memory.stacks[loc]?)
    (heap : ∀ loc : Location, (t'.memory.heap[loc]?).isSome →
      (s'.memory.heap[loc]? = s.memory.heap[loc]? ∧ t'.memory.heap[loc]? = t.memory.heap[loc]?) ∨
      Res.PublicLoc r loc s' t') :
    Res.Wsat r s' t' := by
  refine ⟨swf, twf, world.valid, ?_, ?_, stacks, tags, callEq, nextCall, ?_⟩
  · intro id kind h lookup
    obtain ⟨bound, inv⟩ := world.tagInv id kind h lookup
    refine ⟨Nat.lt_of_lt_of_le bound counter, ?_⟩
    intro loc ss st agree pre
    specialize inv loc ss st agree
    have edit := cells loc
    cases kind with
    | «local» =>
      obtain ⟨target, source, post⟩ := inv trivial
      obtain ⟨⟨hs, ht⟩, kept⟩ := edit.localTag lookup post
      exact ⟨ht.trans target, hs.trans source, kept⟩
    | unique =>
      obtain ⟨stk, pm, pro, got, mem, enabled⟩ := pre
      have newer : LiveItem (t'.memory.stacks[loc]?) ⟨pm, .tagged id, pro⟩ :=
        ⟨stk, got, mem, enabled⟩
      obtain ⟨old, found, belongs, live⟩ := edit.oldItem rfl bound newer
      obtain ⟨target, source, pro', rest, head⟩ := inv ⟨old, pm, pro, found, belongs, live⟩
      rw [head] at found
      cases found
      have eq : Item.mk pm (.tagged id) pro = ⟨.unique, .tagged id, pro'⟩ :=
        tagged_item_eq (world.targetWf.stackItems loc _ head).2 belongs (by simp) rfl rfl
      rw [eq] at newer
      obtain ⟨⟨hs, ht⟩, tail, htail⟩ := edit.uniqueHead lookup rfl rfl bound head newer
      exact ⟨ht.trans target, hs.trans source, pro', tail, htail⟩
    | publicTag =>
      obtain ⟨stk, pm, pro, got, mem, enabled⟩ := pre
      have newer : LiveItem (t'.memory.stacks[loc]?) ⟨pm, .tagged id, pro⟩ :=
        ⟨stk, got, mem, enabled⟩
      obtain ⟨old, found, belongs, live⟩ := edit.oldItem rfl bound newer
      obtain ⟨target, source, stk', hs, ids⟩ := inv ⟨old, pm, pro, found, belongs, live⟩
      obtain ⟨⟨sh, th⟩, next, lookupNext, shared⟩ := edit.sharedHead rfl bound hs ids newer
      exact ⟨th.trans target, sh.trans source, next, lookupNext, shared⟩
  · intro c p lookup
    obtain ⟨inCall, inv⟩ := world.callInv c p lookup
    refine ⟨calls ▸ inCall, ?_⟩
    intro id ls got
    obtain ⟨bound, known⟩ := inv id ls got
    refine ⟨Nat.lt_of_lt_of_le bound counter, ?_⟩
    intro loc ml
    obtain ⟨old, pm, found, belongs, enabled⟩ := known loc ml
    have kept := (cells loc).keepsProtected (item_protected inCall pm id)
      ⟨old, found, belongs, enabled⟩
    obtain ⟨next, gotNext, mem, live⟩ := kept
    exact ⟨next, pm, gotNext, mem, live⟩
  · intro loc live
    rcases heap loc live with ⟨hs, ht⟩ | publicNew
    · rw [ht] at live
      rcases world.stateRel.2.2.2.2 loc live with old | privateLoc
      · left
        intro value lookup
        obtain ⟨ss, got, rel⟩ := old value (ht.symm.trans lookup)
        exact ⟨ss, hs.trans got, rel⟩
      · exact .inr privateLoc
    · exact .inl publicNew

theorem cell_access {r : Res} {loc : Location} {tag : Tag} {t : State} {old new : Stack}
    {kind : AccessKind} {idx : Nat} {heapKept : Prop}
    (related : Res.ScalarRel r (.ptr loc tag) (.ptr loc tag))
    (nd : (taggedIds old).Nodup) (rel : AccessRel old kind tag t.calls idx new)
    (readKeepsHeap : kind = .read → heapKept) :
    CellFrame r t.calls t.nextTag heapKept (some old) (some new) := by
  constructor
  · intro id h own eq
    cases eq
    have ne := public_untag related id (by intro h; cases h) own
    exact (access_singleton_impossible ne rel).elim
  · rintro item _ _ _ ⟨stk, eq, mem, live⟩
    cases eq
    exact ⟨old, rfl, access_old_item rel mem live, live⟩
  · rintro id h item tail own tagEq unique _ eq ⟨stk, eq', mem, _⟩
    cases eq'
    cases eq
    have ne : item.tag ≠ tag := tagEq ▸ (Ne.symm (public_untag related id (by intro h; cases h) own))
    exact (access_unique_removed rel nd unique tagEq ne mem).elim
  · rintro item id stk tagEq _ eq inPrefix ⟨next, eq', mem, _⟩
    cases eq'
    cases eq
    cases kind with
    | read => exact ⟨readKeepsHeap rfl, new, rfl, access_shared rel nd inPrefix tagEq mem⟩
    | write => exact (access_no_shared rel nd inPrefix tagEq mem).elim
  · rintro item active ⟨stk, eq, mem, live⟩
    cases eq
    have kept := access1_preserves_protected (access1_eq_some_iff.mpr rel)
    have itemKept := List.mem_filter.mpr ⟨mem, active⟩
    rw [← kept] at itemKept
    exact ⟨new, rfl, (List.mem_filter.mp itemKept).1, live⟩

theorem cell_free {r : Res} {loc : Location} {tag : Tag} {t : State} {stack : Stack}
    {heapKept : Prop} (related : Res.ScalarRel r (.ptr loc tag) (.ptr loc tag))
    (grant : ∃ item ∈ stack, item.matches .write tag = true)
    (unprotected : stack.filter (Item.isProtected t.calls) = []) :
    CellFrame r t.calls t.nextTag heapKept (some stack) none := by
  constructor
  · intro id h own eq
    cases eq
    obtain ⟨item, mem, granted⟩ := grant
    have shape := List.mem_singleton.mp mem
    have tags := of_decide_eq_true (Bool.and_eq_true_iff.mp granted).1
    exact (public_untag related id (by intro h; cases h) own (tags.symm.trans (congrArg Item.tag shape))).elim
  · rintro _ _ _ _ ⟨_, h, _, _⟩
    contradiction
  · rintro _ _ _ _ _ _ _ _ _ ⟨_, h, _, _⟩
    contradiction
  · rintro _ _ _ _ _ _ _ ⟨_, h, _, _⟩
    contradiction
  · rintro item active ⟨stk, eq, mem, _⟩
    cases eq
    have filtered := List.mem_filter.mpr ⟨mem, active⟩
    rw [unprotected] at filtered
    contradiction

theorem cell_grant {r : Res} {loc : Location} {parent : Tag} {t : State} {old new : Stack}
    {item : Item} {heapKept : Prop} (related : Res.ScalarRel r (.ptr loc parent) (.ptr loc parent))
    (nd : (taggedIds old).Nodup) (rel : GrantRel old parent item t.calls new)
    (fresh : ∀ id < t.nextTag, Tag.tagged id ≠ item.tag)
    (newLive : item.permission ≠ .disabled) (heap : heapKept) :
    CellFrame r t.calls t.nextTag heapKept (some old) (some new) := by
  constructor
  · intro id h own eq
    cases eq
    exact (grant_singleton_impossible (public_untag related id (by intro h; cases h) own) rel).elim
  · rintro it id tagEq bound ⟨stk, eq, mem, live⟩
    cases eq
    exact ⟨old, rfl, grant_old_item rel mem live (tagEq ▸ fresh id bound), live⟩
  · rintro id h it tail own tagEq unique bound eq ⟨stk, eq', mem, _⟩
    cases eq'
    cases eq
    have ne : it.tag ≠ parent := tagEq ▸ (Ne.symm (public_untag related id (by intro h; cases h) own))
    obtain ⟨tail, eq⟩ := grant_unique rel nd unique tagEq ne (tagEq ▸ fresh id bound) mem
    exact ⟨heap, tail, congrArg some eq⟩
  · rintro it id stk tagEq bound eq inPrefix ⟨next, eq', mem, _⟩
    cases eq'
    cases eq
    exact ⟨heap, new, rfl, grant_shared rel nd inPrefix newLive tagEq (tagEq ▸ fresh id bound) mem⟩
  · rintro it active ⟨stk, eq, mem, live⟩
    cases eq
    exact ⟨new, rfl, grant_protected rel mem active, live⟩

private theorem private_value {r : Res} {id : Nat} {k : Res.TagKind} {h : Res.HeapletR}
    {loc : Location} (valid : ✓ r) (own : get? r.1 id = some (k.encode, h))
    (cell : (get? h loc).isSome) :
    ∃ ss st, get? h loc = some (toAgree (DiscreteO.mk (ss, st))) := by
  obtain ⟨agree, found⟩ := Option.isSome_iff_exists.mp cell
  have validHeaplet := (Heap.valid_get?_valid valid.1 own).2
  obtain ⟨⟨ss, st⟩, h⟩ := Agree.toAgree_uninj (Heap.valid_get?_valid validHeaplet found)
  exact ⟨ss, st, h.symm ▸ found⟩

theorem read_is_public {r : Res} {s t : State} {loc : Location} {old new : Stack} {idx : Nat}
    {tag : Tag} (world : Res.Wsat r s t) (related : Res.ScalarRel r (.ptr loc tag) (.ptr loc tag))
    (lookup : t.memory.stacks[loc]? = some old) (access : AccessRel old .read tag t.calls idx new)
    (live : (t.memory.heap[loc]?).isSome) : Res.PublicLoc r loc s t := by
  rcases world.stateRel.2.2.2.2 loc live with publicLoc | ⟨id, kind, h, own, cell, priv⟩
  · exact publicLoc
  obtain ⟨ss, st, agrees⟩ := private_value world.valid own cell
  have inv := (world.tagInv id kind h own).2 loc ss st agrees
  rcases priv with rfl | ⟨rfl, c, p, ls, ownCall, tags, inLoc⟩
  · have localPost := (inv trivial).2.2
    change t.memory.stacks[loc]? = some [⟨.unique, .tagged id, none⟩] at localPost
    rw [lookup] at localPost
    cases localPost
    exact (access_singleton_impossible (public_untag related id (by intro h; cases h) own) access).elim
  · obtain ⟨active, owned⟩ := world.callInv c p ownCall
    obtain ⟨stk, pm, found, mem, enabled⟩ := (owned id ls tags).2 loc inLoc
    obtain ⟨_, _, pro, rest, head⟩ := inv ⟨stk, pm, some c, found, mem, enabled⟩
    rw [lookup] at found head
    cases found
    cases head
    let item : Item := ⟨.unique, .tagged id, pro⟩
    have nd := (world.targetWf.stackItems loc _ lookup).2
    have eq : Item.mk pm (.tagged id) (some c) = item :=
      tagged_item_eq nd mem (by simp [item]) rfl rfl
    have isActive : item.isProtected t.calls = true := eq ▸ item_protected active pm id
    have filterEq := access1_preserves_protected (access1_eq_some_iff.mpr access)
    have kept := List.mem_filter.mpr ⟨show item ∈ item :: rest from by simp, isActive⟩
    rw [← filterEq] at kept
    have cannot := access_unique_removed access nd (head := item) rfl rfl
      (Ne.symm (public_untag related id (by intro h; cases h) own))
    exact (cannot (List.mem_filter.mp kept).1).elim

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity
