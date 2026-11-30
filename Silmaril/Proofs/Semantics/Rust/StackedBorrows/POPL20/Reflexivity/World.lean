module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Resource.Defs
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Lifecycle.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Resource.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Memory.Thms
public import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Resources

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Iris Iris.Algebra Iris.ORA Iris.Std.PartialMap Iris.Std.LawfulPartialMap
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

theorem post_stack {kind : Res.TagKind} {tag : Nat} {loc : Location} {t : State}
    (post : Res.TagInvPost kind tag loc t) : (t.memory.stacks[loc]?).isSome := by
  cases kind with
  | «local» => simp [Res.TagInvPost] at post; simp [post]
  | unique => obtain ⟨_, _, h⟩ := post; simp [h]
  | publicTag => obtain ⟨_, h, _⟩ := post; simp [h]

private theorem insert_public_lookup {r : Res} {tag id : Nat} {k : Res.TagKind} {h : Res.HeapletR}
    (fresh : get? r.1 tag = none)
    (lookup : get? (r • publicToken tag).1 id = some (k.encode, h)) :
    (id = tag ∧ h = ∅) ∨ get? r.1 id = some (k.encode, h) := by
  rw [public_token_op fresh] at lookup
  change get? (insert r.1 tag _) id = _ at lookup
  by_cases eq : tag = id
  · subst id
    rw [get?_insert_eq rfl] at lookup
    exact .inl ⟨rfl, (Prod.mk.inj (Option.some.inj lookup)).2.symm⟩
  · rw [get?_insert_ne eq] at lookup
    exact .inr lookup

theorem private_extend_tag {r : Res} {tag id : Nat} {loc : Location}
    (fresh : get? r.1 tag = none) (priv : Res.PrivateLoc r loc id) :
    Res.PrivateLoc (r • publicToken tag) loc id := by
  obtain ⟨kind, h, lookup, cell, protection⟩ := priv
  rw [public_token_op fresh]
  refine ⟨kind, h, ?_, cell, protection⟩
  have ne : tag ≠ id := fun he => by subst id; rw [fresh] at lookup; contradiction
  rwa [get?_insert_ne ne]

theorem wsat_public_token {r : Res} {s t : State} {tag : Nat} (world : Res.Wsat r s t)
    (fresh : get? r.1 tag = none) (bound : tag < t.nextTag) :
    Res.Wsat (r • publicToken tag) s t := by
  have valid := public_token_valid fresh world.valid
  refine ⟨world.sourceWf, world.targetWf, valid, ?_, ?_, world.stateRel.1,
    world.stateRel.2.1, world.stateRel.2.2.1, world.stateRel.2.2.2.1, ?_⟩
  · intro id kind h lookup
    rcases insert_public_lookup (k := kind) fresh lookup with ⟨rfl, rfl⟩ | old
    · refine ⟨bound, ?_⟩
      intro loc ss st cell
      rw [get?_empty] at cell
      contradiction
    · exact world.tagInv _ _ _ old
  · intro c protection lookup
    change get? (r.2 • (∅ : Res.CallMapR)) c = _ at lookup
    rw [Heap.op_empty_right] at lookup
    exact world.callInv c protection lookup
  · intro loc live
    rcases world.stateRel.2.2.2.2 loc live with pub | ⟨id, priv⟩
    · left
      intro st target
      obtain ⟨ss, source, rel⟩ := pub st target
      have eq := Res.scalarRel_eq rel
      subst ss
      exact ⟨st, source, scalar_mono valid rel⟩
    · exact .inr ⟨id, private_extend_tag fresh priv⟩

theorem wsat_alloc {r : Res} {s t : State} {sm tm : Memory} {ty : PointeeType}
    (world : Res.Wsat r s t)
    (scells : AllocationCells s.memory sm ⟨s.memory.heap.freshBlock, 0⟩ ty.size s.nextTag)
    (tcells : AllocationCells t.memory tm ⟨t.memory.heap.freshBlock, 0⟩ ty.size t.nextTag) :
    Res.Wsat r ⟨sm, s.calls, s.nextTag + 1, s.nextCall⟩
      ⟨tm, t.calls, t.nextTag + 1, t.nextCall⟩ := by
  have swf := (LifecycleStep.alloc ty sm scells).preserves_wf world.sourceWf
  have twf := (LifecycleStep.alloc ty tm tcells).preserves_wf world.targetWf
  obtain ⟨stack, tag, calls, next, locs⟩ := world.stateRel
  have fresh (loc : Location) (inside : loc ∈ (Location.mk t.memory.heap.freshBlock 0).range ty.size) :
      t.memory.stacks[loc]? = none := by
    obtain ⟨i, bound, eq⟩ := mem_range.mp inside
    rw [eq]
    exact freshBlock_stack_lookup world.targetWf _
  have sameStacks : sm.stacks = tm.stacks := by
    apply Std.ExtHashMap.ext_getElem?
    intro loc
    rw [(scells loc).2, (tcells loc).2, stack, tag, fresh_block world]
  refine ⟨swf, twf, world.valid, ?_, ?_, sameStacks, congrArg Nat.succ tag, calls, next, ?_⟩
  · intro i kind h lookup
    obtain ⟨bounded, inv⟩ := world.tagInv i kind h lookup
    refine ⟨by simp; omega, ?_⟩
    intro loc ss st cell pre
    specialize inv loc ss st cell
    have ts := (tcells loc).2
    have th := (tcells loc).1
    have sh := (scells loc).1
    rw [fresh_block world] at sh
    by_cases covered : loc ∈ (Location.mk t.memory.heap.freshBlock 0).range ty.size
    · have oldAbsent := fresh loc covered
      cases kind with
      | «local» =>
        exact False.elim (by
          have live := post_stack (inv trivial).2.2
          simp [oldAbsent] at live)
      | unique | publicTag =>
        obtain ⟨stk, perm, protector, found, mem, _⟩ := pre
        change tm.stacks[loc]? = some stk at found
        simp only [covered, ite_true] at ts
        rw [ts] at found
        cases found
        simp only [List.mem_singleton] at mem
        have tags := congrArg Item.tag mem
        cases tags
        exact (Nat.lt_irrefl _ bounded).elim
    · simp only [covered, ite_false] at ts th sh
      have preOld : Res.TagInvPre kind i loc t := by
        cases kind
        · trivial
        · simpa [Res.TagInvPre, ts] using pre
        · simpa [Res.TagInvPre, ts] using pre
      obtain ⟨oldT, oldS, post⟩ := inv preOld
      exact ⟨th.trans oldT, sh.trans oldS, by
        cases kind <;> simpa [Res.TagInvPost, ts] using post⟩
  · intro c protection lookup
    obtain ⟨mem, inv⟩ := world.callInv c protection lookup
    refine ⟨mem, ?_⟩
    intro i ls found
    obtain ⟨bound, places⟩ := inv i ls found
    refine ⟨by simp; omega, ?_⟩
    intro loc mem
    obtain ⟨stk, perm, old, item, enabled⟩ := places loc mem
    have outside : loc ∉ (Location.mk t.memory.heap.freshBlock 0).range ty.size :=
      fun inside => by rw [fresh loc inside] at old; contradiction
    exact ⟨stk, perm, by simp [(tcells loc).2, outside, old], item, enabled⟩
  · intro loc live
    have th := (tcells loc).1
    have sh := (scells loc).1
    rw [fresh_block world] at sh
    by_cases covered : loc ∈ (Location.mk t.memory.heap.freshBlock 0).range ty.size
    · left
      intro v found
      change tm.heap[loc]? = some v at found
      simp only [covered, ite_true] at th sh
      rw [th] at found
      cases found
      exact ⟨.poison, sh, trivial⟩
    · simp only [covered, ite_false] at th sh
      change (tm.heap[loc]?).isSome at live
      rw [th] at live
      rcases locs loc live with pub | priv
      · left
        intro v found
        obtain ⟨ss, got, rel⟩ := pub v (th.symm.trans found)
        exact ⟨ss, sh.trans got, rel⟩
      · exact .inr priv

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity
