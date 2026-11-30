module

public import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example2Down.Protector
import all Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example2Down.Protector
import all Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example1.CellSteps
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.HeadStep.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Resource.Thms
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Stack
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Steps

/-!
A unique heaplet and a call protector jointly permit the two physical heaps to
disagree at the protected location. A unilateral write changes only the moving
side's scalar and the corresponding half of the agreement pair.

See frozen
[`sim_body_write_non_ptr_protected_l`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/left_step.v#L257)
and
[`sim_body_write_non_ptr_protected_r`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/right_step.v#L307).
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example3

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example1
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example2Down
  (protectedCell protectorToken call_at call_absent call_off exchange_call)
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity
open Iris Iris.Algebra Iris.ORA Iris.Std.PartialMap Iris.Std.LawfulPartialMap
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

def NonPointer : Scalar → Prop
  | .ptr _ _ => False
  | _ => True

theorem install_unique_protector {r : Res} {s t : State} {c id : Nat} {loc : Location} {tail : Stack}
    (w : Res.Wsat (r • Res.callToken c ∅) s t) (bound : id < t.nextTag)
    (head : t.memory.stacks[loc]? = some (uniqueItem id (some c) :: tail)) :
    Res.Wsat (r • protectorToken c id loc) s t := by
  apply exchange_call w
  · intro tag locations found
    by_cases same : id = tag
    · subst tag
      rw [protectedCell, get?_singleton_eq rfl] at found
      cases found
      refine ⟨bound, ?_⟩
      intro l mem
      have eq : loc = l := by simpa using mem
      subst l
      exact ⟨_, .unique, head, by simp [uniqueItem], by decide⟩
    · rw [protectedCell, get?_singleton_ne same] at found
      contradiction
  · intro _ _ _ _ found
    rw [get?_empty] at found
    contradiction

/-- A live call protector supplies the enabled stack item. The unique heaplet
then identifies the exact source and target scalars and the stack head. -/
theorem protected_unique_live {r : Res} {s t : State} {c id : Nat} {loc : Location} {ss st : Scalar}
    (w : Res.Wsat ((r • protectorToken c id loc) • unique id loc ss st) s t) :
    t.memory.heap[loc]? = some st ∧ s.memory.heap[loc]? = some ss ∧
      ∃ tail, t.memory.stacks[loc]? = some (uniqueItem id (some c) :: tail) := by
  have ownCall := Res.call_lookup_op_left w.valid (call_at (valid_op_left w.valid))
  have inv := (w.callInv c (protectedCell id loc) ownCall).2
  have tag : get? (protectedCell id loc) id = some ((∅ : Res.Locations).insert loc) :=
    get?_singleton_eq rfl
  obtain ⟨stack, perm, found, mem, enabled⟩ := (inv _ _ tag).2 loc (by simp)
  have absent := own_absent (by intro h; cases h) w.valid
  obtain ⟨ht, hs, pro, tail, head⟩ := own_cell w (own_at absent)
    ⟨stack, perm, some c, found, mem, enabled⟩
  change t.memory.stacks[loc]? = some (uniqueItem id pro :: tail) at head
  rw [head] at found
  cases found
  have nd := (w.targetWf.stackItems loc _ head).2
  have eq : Item.mk perm (.tagged id) (some c) = uniqueItem id pro :=
    tagged_item_eq nd mem List.mem_cons_self rfl rfl
  have protector := congrArg Item.protector eq
  change some c = pro at protector
  subst pro
  exact ⟨ht, hs, tail, head⟩

private theorem protected_private {r : Res} {c id : Nat} {loc : Location} {ss st : Scalar}
    (valid : ✓ ((r • protectorToken c id loc) • unique id loc ss st)) :
    Res.PrivateLoc ((r • protectorToken c id loc) • unique id loc ss st) loc id := by
  have tag := own_at (kind := .unique) (h := cell loc ss st)
    (own_absent (by intro h; cases h) valid)
  have call := Res.call_lookup_op_left valid (call_at (valid_op_left valid))
  exact ⟨.unique, _, tag, by rw [get?_singleton_eq rfl]; rfl, .inr
    ⟨rfl, c, protectedCell id loc, (∅ : Res.Locations).insert loc, call, get?_singleton_eq rfl, by simp⟩⟩

private def withHeap (s : State) (h : Heap) : State :=
  {s with memory := {s.memory with heap := h}}

private theorem replace_protected_values {r : Res} {s t : State} {c id : Nat}
    {loc : Location} {ss st ss' st' : Scalar} {sh th : Heap} {tail : Stack}
    (w : Res.Wsat ((r • protectorToken c id loc) • unique id loc ss st) s t)
    (head : t.memory.stacks[loc]? = some (uniqueItem id (some c) :: tail))
    (sw : (withHeap s sh).Wf) (tw : (withHeap t th).Wf)
    (hs : sh[loc]? = some ss') (ht : th[loc]? = some st')
    (offS : ∀ l : Location, l ≠ loc → sh[l]? = s.memory.heap[l]?)
    (offT : ∀ l : Location, l ≠ loc → th[l]? = t.memory.heap[l]?) :
    Res.Wsat ((r • protectorToken c id loc) • unique id loc ss' st') (withHeap s sh) (withHeap t th) := by
  have priv : Res.TagKind.unique ≠ .publicTag := by intro h; cases h
  have absent := own_absent priv w.valid
  refine replace_cell priv w sw tw
    ⟨w.stateRel.1, w.stateRel.2.1, w.stateRel.2.2.1, w.stateRel.2.2.2.1⟩
    rfl rfl (valid_cell loc ss' st') (fun l ne => ⟨offS l ne, offT l ne, rfl⟩)
    ?_ ?_ (fun item stk _ got mem => ⟨stk, got, mem⟩) ?_
  · intro i ne k h lookup a b agrees pre
    exact (other_cell_impossible w head ne ((own_off absent ne.symm).trans lookup) agrees pre).elim
  · intro l a b lookup _
    obtain ⟨rfl, rfl, rfl⟩ := cell_at lookup
    exact ⟨ht, hs, some c, tail, head⟩
  · intro _
    exact .inr ⟨id, protected_private (own_valid (valid_op_left w.valid) (valid_cell loc ss' st') absent)⟩

private theorem nonPointer_bounded {v : Scalar} {counter : Nat} (h : NonPointer v) :
    ValueTagsIncluded [v] counter := by
  intro loc tag mem
  have eq := List.mem_singleton.mp mem
  cases eq
  contradiction

/-- The source-side instance of the frozen non-pointer protected write. -/
theorem protected_write_left {fs : FunctionEnv} {r : Res} {s t : State} {c id : Nat}
    {loc : Location} {ss st v : Scalar} (value : NonPointer v)
    (w : Res.Wsat ((r • protectorToken c id loc) • unique id loc ss st) s t) :
    ThreadStep fs (.write (.place loc (.tagged id) (.fixedSize 1)) (.value [v]), s)
      (.value [.poison], written s loc v) ∧
    Res.Wsat ((r • protectorToken c id loc) • unique id loc v st) (written s loc v) t := by
  obtain ⟨ht, hs, tail, head⟩ := protected_unique_live w
  have step := write_head (ty := .fixedSize 1) rfl hs (w.stateRel.1.symm ▸ head)
    (nonPointer_bounded value)
  refine ⟨head_thread (.memory step), ?_⟩
  have next := replace_protected_values w head (step.preserves_wf w.sourceWf) w.targetWf
    (write_at _ _ _) ht (fun _ ne => write_off _ ne) (fun _ _ => rfl)
  cases t
  cases ‹Memory›
  exact next

/-- The target-side instance, with inversion for every actual target successor. -/
theorem protected_write_right {ft : FunctionEnv} {r : Res} {s t : State} {c id : Nat}
    {loc : Location} {ss st v : Scalar} (value : NonPointer v)
    (w : Res.Wsat ((r • protectorToken c id loc) • unique id loc ss st) s t) :
    ThreadStep ft (.write (.place loc (.tagged id) (.fixedSize 1)) (.value [v]), t)
      (.value [.poison], written t loc v) ∧
    Res.Wsat ((r • protectorToken c id loc) • unique id loc ss v) s (written t loc v) ∧
    (∀ out after, ThreadStep ft (.write (.place loc (.tagged id) (.fixedSize 1)) (.value [v]), t) (out, after) →
      out = .value [.poison] ∧ after = written t loc v) := by
  obtain ⟨ht, hs, tail, head⟩ := protected_unique_live w
  have step := write_head (ty := .fixedSize 1) rfl ht head (nonPointer_bounded value)
  refine ⟨head_thread (.memory step), ?_, fun _ _ taken => write_exact rfl head taken⟩
  have next := replace_protected_values w head w.sourceWf (step.preserves_wf w.targetWf)
    hs (write_at _ _ _) (fun _ _ => rfl) (fun _ ne => write_off _ ne)
  cases s
  cases ‹Memory›
  exact next

/-- Clear the singleton logical protector once its cell satisfies the public
location relation. The physical stack is kept until call exit. -/
theorem clear_unique_protector {r : Res} {s t : State} {c id : Nat} {loc : Location}
    (w : Res.Wsat (r • protectorToken c id loc) s t)
    (publicLoc : Res.PublicLoc (r • Res.callToken c ∅) loc s t) :
    Res.Wsat (r • Res.callToken c ∅) s t := by
  have valid : ✓ (r • Res.callToken c ∅) := by
    refine ⟨w.valid.1, ?_⟩
    change ✓ (r.2 • (singleton c (.excl (DiscreteO.mk (∅ : Res.TagLocations))) : Res.CallMapR))
    rw [comm', ← Heap.insert_eq_singleton_op_singleton (call_absent w.valid)]
    exact Heap.insert_valid (by trivial) (valid_op_left w.valid).2
  refine ⟨w.sourceWf, w.targetWf, valid, w.tagInv, ?_, w.stateRel.1,
    w.stateRel.2.1, w.stateRel.2.2.1, w.stateRel.2.2.2.1, ?_⟩
  · intro call prot found
    by_cases eq : c = call
    · subst call
      rw [call_at valid] at found
      cases found
      refine ⟨(w.callInv _ _ (call_at w.valid)).1, ?_⟩
      intro i locations lookup
      rw [get?_empty] at lookup
      contradiction
    · rw [call_off r ∅ eq] at found
      exact w.callInv _ _ ((call_off r (protectedCell id loc) eq).trans found)
  · intro l live
    rcases w.stateRel.2.2.2.2 l live with pub | ⟨i, kind, h, tag, agree, priv⟩
    · exact .inl pub
    · rcases priv with localKind | ⟨uniqueKind, call, protection, locations, old, lookup, mem⟩
      · exact .inr ⟨i, kind, h, tag, agree, .inl localKind⟩
      · by_cases callEq : c = call
        · subst call
          rw [call_at w.valid] at old
          cases old
          by_cases tagEq : id = i
          · subst i
            rw [protectedCell, get?_singleton_eq rfl] at lookup
            cases lookup
            have eq : loc = l := by simpa using mem
            subst l
            exact .inl publicLoc
          · rw [protectedCell, get?_singleton_ne tagEq] at lookup
            contradiction
        · exact .inr ⟨i, kind, h, tag, agree, .inr ⟨uniqueKind, call, protection, locations,
            (call_off r ∅ callEq).trans ((call_off r (protectedCell id loc) callEq).symm.trans old),
            lookup, mem⟩⟩

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example3
