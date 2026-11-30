module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Resource.Defs
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity

open Silmaril.Semantics.Rust.StackedBorrows.POPL20

theorem tag_mem {stk : Stack} {tag : Nat} :
    tag ∈ taggedIds stk ↔ ∃ item ∈ stk, item.tag = .tagged tag := by
  simp only [taggedIds, List.mem_filterMap, List.mem_map]
  constructor
  · rintro ⟨t, ⟨item, mem, rfl⟩, eq⟩
    refine ⟨item, mem, ?_⟩
    cases ht : item.tag <;> simp_all
  · rintro ⟨item, mem, eq⟩
    exact ⟨item.tag, ⟨item, mem, rfl⟩, by rw [eq]⟩

private theorem tags_append (a b : Stack) : taggedIds (a ++ b) = taggedIds a ++ taggedIds b := by
  simp [taggedIds]

theorem tagged_item_eq {stk : Stack} {a b : Item} {id : Nat}
    (nd : (taggedIds stk).Nodup) (ma : a ∈ stk) (mb : b ∈ stk)
    (ta : a.tag = .tagged id) (tb : b.tag = .tagged id) : a = b := by
  induction stk with
  | nil => contradiction
  | cons head tail ih =>
    rw [show head :: tail = [head] ++ tail from rfl, tags_append, List.nodup_append] at nd
    simp only [List.mem_cons] at ma mb
    rcases ma with rfl | ma <;> rcases mb with rfl | mb
    · rfl
    · exact False.elim (nd.2.2 id (tag_mem.mpr ⟨_, by simp, ta⟩)
        id (tag_mem.mpr ⟨_, mb, tb⟩) rfl)
    · exact False.elim (nd.2.2 id (tag_mem.mpr ⟨_, by simp, tb⟩)
        id (tag_mem.mpr ⟨_, ma, ta⟩) rfl)
    · exact ih nd.2.1 ma mb

theorem first_grant_tag {stk : Stack} {kind : AccessKind} {tag : Tag} {above below : Stack}
    {item : Item} (grant : FirstGrant stk kind tag above item below) : item.tag = tag := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp grant.2.1).1

private theorem grants_write {stk : Stack} {tag : Tag} {above below : Stack} {item : Item}
    (grant : FirstGrant stk .write tag above item below) :
    item.permission = .unique ∨ item.permission = .sharedRW := by
  have h := (Bool.and_eq_true_iff.mp grant.2.1).2
  cases he : item.permission <;> simp_all [Permission.grants]

private theorem kept_write {perm : Permission} {above removed kept : Stack}
    (split : WriteSplit perm above removed kept) :
    above = removed ++ kept ∧ ∀ item ∈ kept, item.permission = .sharedRW := by
  cases perm with
  | unique =>
    obtain ⟨rfl, rfl⟩ := split
    exact ⟨by simp, by simp⟩
  | sharedRW => exact ⟨split.1, split.2.1⟩
  | _ => contradiction

private def shared (item : Item) : Bool := item.permission == .sharedRO

private theorem shared_iff {item : Item} : shared item = true ↔ item.permission = .sharedRO := by
  simp [shared]

private theorem take_shared_cons {item : Item} {rest : Stack} :
    (item :: rest).takeWhile shared =
      if shared item then item :: rest.takeWhile shared else [] := by
  rw [List.takeWhile_cons]

private theorem shared_prefix_frame {front tail : Stack} {head : Item}
    (no : shared head = false) :
    (front ++ head :: tail).takeWhile shared = front.takeWhile shared := by
  induction front with
  | nil => simp [no]
  | cons item front ih => simp [take_shared_cons, ih]

private theorem read_preserves_shared (above rest : Stack) :
    (above.map Item.afterRead ++ rest).takeWhile shared = (above ++ rest).takeWhile shared := by
  induction above with
  | nil => rfl
  | cons item above ih =>
    cases item with
    | mk p tag protector =>
      cases p <;> simp [shared, Item.afterRead, ih]

private theorem read_member {above rest : Stack} {item : Item}
    (mem : item ∈ above.map Item.afterRead ++ rest) (live : item.permission ≠ .disabled) :
    item ∈ above ++ rest := by
  rcases List.mem_append.mp mem with left | right
  · obtain ⟨old, belongs, rfl⟩ := List.mem_map.mp left
    by_cases h : old.permission = .unique
    · exact False.elim (live (by simp [Item.afterRead, h]))
    · simpa [Item.afterRead, h] using List.mem_append_left rest belongs
  · exact List.mem_append_right above right

theorem access_old_item {before after : Stack} {tag : Tag} {calls : ActiveCalls}
    {kind : AccessKind} {idx : Nat} (rel : AccessRel before kind tag calls idx after)
    {item : Item} (mem : item ∈ after) (live : item.permission ≠ .disabled) : item ∈ before := by
  obtain ⟨above, grantor, below, first, _, h⟩ := rel
  rw [first.1]
  cases kind with
  | read => exact read_member (h.2 ▸ mem) live
  | write =>
    obtain ⟨removed, kept, split, _, rfl⟩ := h
    rw [(kept_write split).1, List.append_assoc]
    exact List.mem_append_right removed mem

private theorem unique_cut {head grantor : Item} {tail above below removed kept : Stack}
    {tag : Tag} (unique : head.permission = .unique) (ne : head.tag ≠ tag)
    (first : FirstGrant (head :: tail) .write tag above grantor below)
    (split : WriteSplit grantor.permission above removed kept) :
    ∃ rest, removed = head :: rest := by
  obtain ⟨splitEq, allKept⟩ := kept_write split
  cases removed with
  | nil =>
    simp only [List.nil_append] at splitEq
    have shape : head :: tail = kept ++ grantor :: below := first.1.trans (by rw [splitEq])
    cases kept with
    | nil =>
      have eq := (List.cons.inj shape).1
      exact (ne (eq ▸ first_grant_tag first)).elim
    | cons k ks =>
      have eq := (List.cons.inj shape).1
      have h := allKept k (by simp)
      rw [← eq, unique] at h
      contradiction
  | cons hd rest =>
    have shape : head :: tail = hd :: (rest ++ kept) ++ grantor :: below :=
      first.1.trans (by rw [splitEq]; rfl)
    cases (List.cons.inj shape).1
    exact ⟨rest, rfl⟩

private theorem tagged_disjoint {front tail : Stack} {item : Item} {id : Nat}
    (nd : (taggedIds (front ++ tail)).Nodup) (tag : item.tag = .tagged id)
    (mem : item ∈ front) (other : item ∈ tail) : False := by
  rw [tags_append, List.nodup_append] at nd
  exact nd.2.2 id (tag_mem.mpr ⟨_, mem, tag⟩) id (tag_mem.mpr ⟨_, other, tag⟩) rfl

theorem access_unique_removed {head : Item} {rest after : Stack} {tag : Tag} {id : Nat}
    {calls : ActiveCalls} {kind : AccessKind} {idx : Nat}
    (rel : AccessRel (head :: rest) kind tag calls idx after)
    (nd : (taggedIds (head :: rest)).Nodup) (unique : head.permission = .unique)
    (idEq : head.tag = .tagged id) (ne : head.tag ≠ tag) : head ∉ after := by
  obtain ⟨above, grantor, below, first, _, outcome⟩ := rel
  cases kind with
  | read =>
    obtain ⟨_, rfl⟩ := outcome
    cases above with
    | nil =>
      have eq := (List.cons.inj first.1).1
      exact (ne (eq ▸ first_grant_tag first)).elim
    | cons x xs =>
      have eq := (List.cons.inj first.1).1
      subst x
      have shape : head :: rest = [head] ++ (xs ++ grantor :: below) := first.1
      rw [shape] at nd
      intro mem
      simp only [List.map_cons, List.cons_append, List.mem_cons] at mem
      rcases mem with changed | remaining
      · have same := congrArg Item.permission changed
        simp [Item.afterRead, unique] at same
      · exact tagged_disjoint nd idEq (by simp) (read_member remaining (by simp [unique]))
  | write =>
    obtain ⟨removed, kept, split, _, rfl⟩ := outcome
    obtain ⟨tail, removedEq⟩ := unique_cut unique ne first split
    have shape : head :: rest = removed ++ (kept ++ grantor :: below) := by
      rw [first.1, (kept_write split).1, List.append_assoc]
    rw [shape] at nd
    exact fun mem => tagged_disjoint nd idEq (by simp [removedEq]) mem

private theorem prefix_before_write {stack above removed kept below : Stack} {grantor : Item}
    {tag : Tag} (first : FirstGrant stack .write tag above grantor below)
    (split : WriteSplit grantor.permission above removed kept) :
    stack.takeWhile shared = removed.takeWhile shared := by
  obtain ⟨eq, allKept⟩ := kept_write split
  rw [first.1, eq, List.append_assoc]
  cases kept with
  | nil =>
    apply shared_prefix_frame
    rcases grants_write first with h | h <;> simp [shared, h]
  | cons k ks =>
    apply shared_prefix_frame
    simp [shared, allKept k (by simp)]

private theorem write_no_shared {before after : Stack} {tag : Tag} {calls : ActiveCalls} {idx id}
    (access : AccessRel before .write tag calls idx after)
    (nd : (taggedIds before).Nodup) (inPrefix : id ∈ Res.activeSRO before)
    {item : Item} (idEq : item.tag = .tagged id) (remaining : item ∈ after) : False := by
  obtain ⟨above, grantor, below, first, _, removed, kept, split, _, rfl⟩ := access
  change id ∈ taggedIds (before.takeWhile shared) at inPrefix
  rw [prefix_before_write first split, tag_mem] at inPrefix
  obtain ⟨old, mem, tagEq⟩ := inPrefix
  have oldIn := (List.takeWhile_prefix shared).mem mem
  have shape : before = removed ++ (kept ++ grantor :: below) := by
    rw [first.1, (kept_write split).1, List.append_assoc]
  rw [shape, tags_append, List.nodup_append] at nd
  exact nd.2.2 id (tag_mem.mpr ⟨_, oldIn, tagEq⟩)
    id (tag_mem.mpr ⟨_, remaining, idEq⟩) rfl

theorem access_shared {before after : Stack} {tag : Tag} {calls : ActiveCalls} {kind : AccessKind}
    {idx id : Nat} (access : AccessRel before kind tag calls idx after)
    (nd : (taggedIds before).Nodup) (inPrefix : id ∈ Res.activeSRO before)
    {item : Item} (idEq : item.tag = .tagged id) (remaining : item ∈ after) :
    id ∈ Res.activeSRO after := by
  cases kind with
  | write => exact (write_no_shared access nd inPrefix idEq remaining).elim
  | read =>
    obtain ⟨above, grantor, below, first, _, _, rfl⟩ := access
    change id ∈ taggedIds ((above.map Item.afterRead ++ grantor :: below).takeWhile shared)
    rwa [read_preserves_shared, ← first.1]

theorem access_no_shared {before after : Stack} {tag : Tag} {calls : ActiveCalls} {idx id : Nat}
    (rel : AccessRel before .write tag calls idx after) (nd : (taggedIds before).Nodup)
    (inPrefix : id ∈ Res.activeSRO before) {item : Item} (idEq : item.tag = .tagged id)
    (remaining : item ∈ after) : False :=
  write_no_shared rel nd inPrefix idEq remaining

theorem singleton_grant {tag parent : Tag} {access : AccessKind} {above below : Stack} {grantor : Item}
    (rel : FirstGrant [⟨.unique, tag, none⟩] access parent above grantor below) : parent = tag := by
  have mem : grantor ∈ ([⟨.unique, tag, none⟩] : Stack) := by rw [rel.1]; simp
  have eq := List.mem_singleton.mp mem
  exact (first_grant_tag rel).symm.trans (congrArg Item.tag eq)

theorem access_singleton_impossible {tag parent : Tag} {access : AccessKind}
    {calls : ActiveCalls} {idx : Nat} {result : Stack}
    (ne : parent ≠ tag) (rel : AccessRel [⟨.unique, tag, none⟩] access parent calls idx result) :
    False := by
  obtain ⟨_, _, _, first, _, _⟩ := rel
  exact ne (singleton_grant first)

private theorem insert_outcome (stack : Stack) (item : Item) (cut : Nat) :
    insertDedup stack item cut = stack ∨
      insertDedup stack item cut = stack.take cut ++ item :: stack.drop cut := by
  by_cases h : (match cut with | 0 => none | Nat.succ i => stack[i]?) = some item ∨
      stack[cut]? = some item
  · exact .inl (ite_eq_left h)
  · exact .inr (ite_eq_right h)

private theorem insert_cases (front tail : Stack) (item : Item) :
    insertDedup (front ++ tail) item front.length = front ++ tail ∨
      insertDedup (front ++ tail) item front.length = front ++ item :: tail := by
  rcases insert_outcome (front ++ tail) item front.length with h | h
  · exact .inl h
  · exact .inr (by simpa [List.take_append, List.drop_append] using h)

private theorem insert_has_old {stack : Stack} {item old : Item} {cut : Nat}
    (mem : old ∈ stack) : old ∈ insertDedup stack item cut := by
  rcases insert_outcome stack item cut with h | h
  · rwa [h]
  · rw [h]
    have same : old ∈ stack.take cut ++ stack.drop cut := by simpa using mem
    rcases List.mem_append.mp same with left | right
    · exact List.mem_append_left _ left
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ right)

private theorem insert_members {stack : Stack} {item old : Item} {cut : Nat}
    (mem : old ∈ insertDedup stack item cut) : old = item ∨ old ∈ stack := by
  rcases insert_outcome stack item cut with h | h
  · exact .inr (h ▸ mem)
  · rw [h] at mem
    rcases List.mem_append.mp mem with left | right
    · exact .inr ((List.take_prefix cut stack).mem left)
    · exact (List.mem_cons.mp right).imp id (fun h => (List.drop_sublist cut stack).subset h)

theorem grant_singleton_impossible {tag parent : Tag} {new : Item} {calls : ActiveCalls} {out : Stack}
    (ne : parent ≠ tag) (rel : GrantRel [⟨.unique, tag, none⟩] parent new calls out) : False := by
  unfold GrantRel at rel
  split at rel
  · obtain ⟨_, _, _, _, _, first, _, _⟩ := rel
    exact ne (singleton_grant first)
  · obtain ⟨_, _, access, _⟩ := rel
    exact access_singleton_impossible ne access

theorem grant_old_item {before after : Stack} {parent : Tag} {new old : Item} {calls : ActiveCalls}
    (rel : GrantRel before parent new calls after) (mem : old ∈ after)
    (live : old.permission ≠ .disabled) (ne : old.tag ≠ new.tag) : old ∈ before := by
  unfold GrantRel at rel
  split at rel
  · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := rel
    exact (insert_members mem).resolve_left (fun h => ne (congrArg Item.tag h))
  · obtain ⟨_, _, access, rfl⟩ := rel
    exact access_old_item access ((insert_members mem).resolve_left (fun h => ne (congrArg Item.tag h))) live

theorem grant_protected {before after : Stack} {parent : Tag} {new old : Item} {calls : ActiveCalls}
    (rel : GrantRel before parent new calls after) (mem : old ∈ before)
    (active : old.isProtected calls = true) : old ∈ after := by
  unfold GrantRel at rel
  split at rel
  · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := rel
    exact insert_has_old mem
  · obtain ⟨_, _, access, rfl⟩ := rel
    have preserve := access1_preserves_protected (access1_eq_some_iff.mpr access)
    have found := List.mem_filter.mpr ⟨mem, active⟩
    rw [← preserve] at found
    exact insert_has_old (List.mem_filter.mp found).1

theorem grant_unique {head new : Item} {rest after : Stack} {parent : Tag} {id : Nat}
    {calls : ActiveCalls} (rel : GrantRel (head :: rest) parent new calls after)
    (nd : (taggedIds (head :: rest)).Nodup) (unique : head.permission = .unique)
    (idEq : head.tag = .tagged id) (different : head.tag ≠ parent)
    (notNew : head.tag ≠ new.tag) (mem : head ∈ after) :
    ∃ tail, after = head :: tail := by
  unfold GrantRel at rel
  split at rel
  · obtain ⟨above, grantor, below, removed, kept, first, split, rfl⟩ := rel
    obtain ⟨tail, eq⟩ := unique_cut unique different first split
    have shape : head :: rest = removed ++ (kept ++ grantor :: below) := by
      rw [first.1, (kept_write split).1, List.append_assoc]
    have h := insert_cases removed (kept ++ grantor :: below) new
    rw [← shape] at h
    rcases h with noop | inserted
    · exact ⟨rest, noop⟩
    · rw [eq] at inserted ⊢
      exact ⟨_, inserted⟩
  · obtain ⟨_, _, access, rfl⟩ := rel
    exact (access_unique_removed access nd unique idEq different
      ((insert_members mem).resolve_left (fun h => notNew (congrArg Item.tag h)))).elim

theorem grant_shared {before after : Stack} {parent : Tag} {new old : Item} {calls : ActiveCalls}
    {id : Nat} (rel : GrantRel before parent new calls after)
    (nd : (taggedIds before).Nodup) (inPrefix : id ∈ Res.activeSRO before)
    (enabledNew : new.permission ≠ .disabled) (idEq : old.tag = .tagged id)
    (notNew : old.tag ≠ new.tag) (mem : old ∈ after) : id ∈ Res.activeSRO after := by
  unfold GrantRel at rel
  split at rel
  · obtain ⟨above, grantor, below, removed, kept, first, split, rfl⟩ := rel
    rename_i permission
    have shape : before = removed ++ (kept ++ grantor :: below) := by
      rw [first.1, (kept_write split).1, List.append_assoc]
    have h := insert_cases removed (kept ++ grantor :: below) new
    rw [← shape] at h
    rcases h with noop | inserted
    · rwa [noop]
    · change id ∈ taggedIds (before.takeWhile shared) at inPrefix
      change id ∈ taggedIds ((insertDedup before new removed.length).takeWhile shared)
      rw [inserted, shared_prefix_frame (by simp [shared, permission])]
      rwa [prefix_before_write first split] at inPrefix
  · rename_i permission
    obtain ⟨_, accessed, access, rfl⟩ := rel
    have oldMem := (insert_members mem).resolve_left (fun h => notNew (congrArg Item.tag h))
    cases hp : new.permission with
    | unique =>
      exact (write_no_shared (by simpa [hp, Permission.grants] using access)
        nd inPrefix idEq oldMem).elim
    | sharedRW => exact (permission hp).elim
    | disabled => exact (enabledNew hp).elim
    | sharedRO =>
      have inAccess := access_shared (kind := .read) (by simpa [hp, Permission.grants] using access)
        nd inPrefix idEq oldMem
      have split : insertDedup accessed new 0 = accessed ∨
          insertDedup accessed new 0 = new :: accessed := insert_cases [] accessed new
      rcases split with eq | eq
      · rwa [eq]
      · rw [eq]
        change id ∈ taggedIds ((new :: accessed).takeWhile shared)
        rw [take_shared_cons, ite_eq_left (shared_iff.mpr hp)]
        exact tag_mem.mpr (by
          obtain ⟨x, m, t⟩ := tag_mem.mp inAccess
          exact ⟨x, List.mem_cons_of_mem new m, t⟩)

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity
