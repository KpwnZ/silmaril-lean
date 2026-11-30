module

public import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example2.Slot
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Memory.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.HeadStep.Thms
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Stack
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Steps

/-!
A public shared heaplet can be duplicated for a callee. Agreement keeps its
scalar fixed when the callee returns a compatible heaplet at the same tag.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example2

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example1 hiding slotPlace
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity
open Iris Iris.Algebra Iris.ORA Iris.Std.PartialMap Iris.Std.LawfulPartialMap
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

abbrev shared (id : Nat) (loc : Location) (v : Scalar) : Res :=
  owns id .publicTag (cell loc v v)

theorem shared_pointer (id : Nat) (loc : Location) (v : Scalar) :
    Res.ScalarRel (shared id loc v) (.ptr loc (.tagged id)) (.ptr loc (.tagged id)) :=
  ⟨rfl, rfl, _, own_lookup ..⟩

private theorem cell_agrees {h : Res.HeapletR} {loc : Location} {v : Scalar}
    (ok : ✓ (h • cell loc v v)) :
    get? (h • cell loc v v) loc = some (toAgree (DiscreteO.mk (v, v))) := by
  have valid := Heap.valid_get? (i := loc) ok
  rw [Heap.get?_op, get?_singleton_eq rfl] at valid ⊢
  cases old : get? h loc with
  | none => rfl
  | some a =>
    rw [old] at valid
    have eq : a = toAgree (DiscreteO.mk (v, v)) := Agree.op_inv valid
    subst a
    change some (toAgree (DiscreteO.mk (v, v)) • toAgree (DiscreteO.mk (v, v))) = _
    exact congrArg some (pcore_op_left rfl)

private theorem shared_lookup {r : Res} {id : Nat} {loc : Location} {v : Scalar}
    (ok : ✓ (r • shared id loc v)) :
    ∃ h, get? (r • shared id loc v).1 id = some (Res.TagKind.publicTag.encode, h) ∧
      get? h loc = some (toAgree (DiscreteO.mk (v, v))) := by
  have valid := Heap.valid_get? (i := id) ok.1
  change ✓ get? (r.1 • (shared id loc v).1) id at valid
  change ∃ h, get? (r.1 • (shared id loc v).1) id = _ ∧ _
  rw [Heap.get?_op, own_lookup] at valid ⊢
  cases old : get? r.1 id with
  | none => exact ⟨_, rfl, get?_singleton_eq rfl⟩
  | some entry =>
    rw [old] at valid
    obtain ⟨kind, h⟩ := entry
    cases kind with
    | invalid => exact False.elim (show False from valid.1)
    | inl _ => exact False.elim (show False from valid.1)
    | inr kind =>
      cases kind with
      | invalid => exact False.elim (show False from valid.1)
      | inl _ => exact False.elim (show False from valid.1)
      | inr x => cases x; exact ⟨_, rfl, cell_agrees valid.2⟩

/-- An enabled item of this tag witnesses the heaplet's invariant, even
when some other compatible resource also owns a part of the public heaplet. -/
theorem shared_live {r : Res} {s t : State} {loc : Location} {id : Nat} {v : Scalar}
    (w : Res.Wsat (r • shared id loc v) s t)
    (live : Res.TagInvPre .publicTag id loc t) :
    t.memory.heap[loc]? = some v ∧ s.memory.heap[loc]? = some v ∧
      ∃ stack, t.memory.stacks[loc]? = some stack ∧ id ∈ Res.activeSRO stack := by
  obtain ⟨h, tag, lookup⟩ := shared_lookup w.valid
  exact (w.tagInv id .publicTag h tag).2 loc v v lookup live

theorem shared_live_of_read {r : Res} {s t : State} {loc : Location} {id : Nat} {v : Scalar}
    {stacks : Stacks} (w : Res.Wsat (r • shared id loc v) s t)
    (access : memoryAccess s.memory.stacks loc 1 .read (.tagged id) s.calls = some stacks) :
    t.memory.heap[loc]? = some v ∧ s.memory.heap[loc]? = some v ∧
      ∃ stack, t.memory.stacks[loc]? = some stack ∧ id ∈ Res.activeSRO stack := by
  rw [w.stateRel.1, w.stateRel.2.2.1] at access
  obtain ⟨stack, _, _, found, _, above, item, below, first, _, _⟩ :=
    (memoryAccess_eq_some_iff.mp access).1 0 (by decide)
  simp only [Int.natCast_zero, shift_zero] at found
  have tag := first_grant_tag first
  have live : item.permission ≠ .disabled := by
    intro eq
    have grants := first.2.1
    simp [Item.matches, eq, Permission.grants] at grants
  have mem : item ∈ stack := by rw [first.1]; simp
  cases item with
  | mk pm old pro =>
    change old = .tagged id at tag
    subst old
    exact shared_live w ⟨stack, pm, pro, found, mem, live⟩

theorem shared_head (id : Nat) (pro : Option CallId) (tail : Stack) :
    id ∈ Res.activeSRO (⟨.sharedRO, .tagged id, pro⟩ :: tail) := by
  simp [Res.activeSRO, taggedIds]

private theorem prefix_grant {stack : Stack} {id : Nat} (active : id ∈ Res.activeSRO stack) :
    ∃ above item tail,
      findGranting .read (.tagged id) stack = some (above, item, tail) ∧
      stack = above ++ item :: tail ∧ ∀ a ∈ above, a.permission = .sharedRO := by
  induction stack with
  | nil => simp [Res.activeSRO, taggedIds] at active
  | cons a rest ih =>
    have pm : a.permission = .sharedRO := by
      cases h : a.permission
      all_goals first | rfl | simp [Res.activeSRO, h, taggedIds] at active
    by_cases tag : a.tag = .tagged id
    · exact ⟨[], a, rest, by simp [findGranting, Item.matches, tag, pm, Permission.grants],
        rfl, by simp⟩
    · have active' : id ∈ Res.activeSRO rest := by
        change id ∈ taggedIds ((a :: rest).takeWhile _) at active
        rw [List.takeWhile_cons] at active
        simp only [pm, beq_self_eq_true, ↓reduceIte] at active
        change id ∈ taggedIds (rest.takeWhile _)
        rw [tag_mem] at active ⊢
        obtain ⟨item, mem, eq⟩ := active
        rcases List.mem_cons.mp mem with rfl | mem
        · exact (tag eq).elim
        · exact ⟨item, mem, eq⟩
      obtain ⟨above, item, tail, found, shape, perms⟩ := ih active'
      refine ⟨a :: above, item, tail, by simp [findGranting, Item.matches, tag, found],
        congrArg (List.cons a) shape, ?_⟩
      intro x mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact pm
      · exact perms x mem

theorem shared_access {s : State} {loc : Location} {id : Nat} {stack : Stack}
    (atLoc : s.memory.stacks[loc]? = some stack) (active : id ∈ Res.activeSRO stack) :
    memoryAccess s.memory.stacks loc 1 .read (.tagged id) s.calls = some s.memory.stacks := by
  obtain ⟨above, item, tail, found, shape, perms⟩ := prefix_grant active
  have noUnique : above.any (fun a => decide (a.permission = .unique) && a.isProtected s.calls) = false := by
    apply List.any_eq_false.mpr
    intro a mem
    simp [perms a mem]
  have identity : above.map Item.afterRead = above := by
    calc
      above.map Item.afterRead = above.map _root_.id := by
        apply List.map_congr_left
        intro a mem
        simp [Item.afterRead, perms a mem]
      _ = above := List.map_id _
  have access : access1 stack .read (.tagged id) s.calls = some (above.length, stack) := by
    unfold access1
    rw [found]
    change (if above.any (fun a => decide (a.permission = .unique) && a.isProtected s.calls)
      then none else some (above.length, above.map Item.afterRead ++ item :: tail)) = _
    simp only [noUnique, Bool.false_eq_true, ↓reduceIte, identity, ← shape]
  have alter : s.memory.stacks.alter loc (fun _ => some stack) = s.memory.stacks := by
    apply Std.ExtHashMap.ext_getElem?
    intro l
    by_cases eq : l = loc
    · subst l
      simp [atLoc]
    · rw [Std.ExtHashMap.getElem?_alter]
      simp [Ne.symm eq]
  simp [memoryAccess, forEach, atLoc, access, alter]

theorem shared_read {fs : FunctionEnv} {s : State} {loc : Location} {id : Nat} {v : Scalar}
    {stack : Stack} (heap : s.memory.heap[loc]? = some v) (atLoc : s.memory.stacks[loc]? = some stack)
    (active : id ∈ Res.activeSRO stack) (wf : s.Wf) :
    ThreadStep fs (.copy (.place loc (.tagged id) (.fixedSize 1)), s) (.value [v], s) := by
  have read : readMem s.memory.heap loc 1 = some [v] := by simp [readMem, heap]
  have h : MemoryHeadStep (Body := Expr) s (.copy loc (.tagged id) (.fixedSize 1))
      (.copy loc (.tagged id) (.fixedSize 1) [v])
      {s with memory := {s.memory with stacks := s.memory.stacks}} (.value [v]) :=
    .copy read (shared_access atLoc active) (readMem_tagsIncluded wf read)
  cases s
  cases ‹Memory›
  exact head_thread (.memory h)

theorem shared_read_exact {fs : FunctionEnv} {s s' : State} {loc : Location} {id : Nat}
    {out : Expr} {v : Scalar} {stack : Stack}
    (heap : s.memory.heap[loc]? = some v) (atLoc : s.memory.stacks[loc]? = some stack)
    (active : id ∈ Res.activeSRO stack)
    (step : ThreadStep fs (.copy (.place loc (.tagged id) (.fixedSize 1)), s) (out, s')) :
    out = .value [v] ∧ s' = s := by
  obtain ⟨vs, stacks, rfl, rfl, read, access⟩ := copy_inv step
  have known := shared_access atLoc active
  change memoryAccess s.memory.stacks loc 1 .read (.tagged id) s.calls = some stacks at access
  rw [known] at access
  cases access
  have eq : vs = [v] := by simpa [PointeeType.size, readMem, heap] using read.symm
  subst vs
  cases s
  cases ‹Memory›
  exact ⟨rfl, rfl⟩

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example2
