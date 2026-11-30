module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Resource.Defs
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Lifecycle.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Res

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res
open Iris Iris.Algebra Iris.ORA Iris.Std.PartialMap
open Iris.Std.LawfulPartialMap
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

theorem scalarRel_eq {r : Res} {ss st : Scalar} (rel : ScalarRel r ss st) : ss = st := by
  cases ss <;> cases st <;> simp [ScalarRel] at rel ⊢
  all_goals first | exact rel | exact ⟨rel.1, rel.2.1⟩

private theorem valueRel_eq {r : Res} {vs vt : Value} (rel : ValueRel r vs vt) : vs = vt := by
  induction rel with
  | nil => rfl
  | cons head _ ih => rw [scalarRel_eq head, ih]

theorem resultRel_eq {r : Res} {rs rt : Result} (rel : ResultRel r rs rt) : rs = rt := by
  cases rs <;> cases rt <;> simp only [ResultRel] at rel <;> try contradiction
  · exact congrArg Result.value (valueRel_eq rel)
  · have pointers := List.cons.inj (valueRel_eq rel.1)
    cases pointers.1
    rw [rel.2]

private theorem callToken_lookup (call : CallId) (protection : TagLocations) :
    get? (callToken call protection).2 call = some (.excl (DiscreteO.mk protection)) :=
  get?_singleton_eq rfl

theorem wsat_initial : Wsat initial State.initial State.initial := by
  refine ⟨State.initial_wf, State.initial_wf, ⟨unit_valid, ?_⟩, ?_, ?_, ?_⟩
  · exact Heap.singleton_valid_iff.mpr trivial
  · intro tag kind heaplet h
    change get? (∅ : TagMapR) tag = _ at h
    simp only [get?_empty, reduceCtorEq] at h
  · intro call protection h
    by_cases heq : 0 = call
    · subst call
      rw [show initial = callToken 0 ∅ from rfl, callToken_lookup] at h
      injection h with h
      cases h
      refine ⟨by simp [State.initial], ?_⟩
      intro tag locations lookup
      simp only [get?_empty, reduceCtorEq] at lookup
    · change get? (singleton 0 (.excl (DiscreteO.mk (∅ : TagLocations))) : CallMapR) call = _ at h
      rw [get?_singleton_ne heq] at h
      contradiction
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    intro loc h
    simp [State.initial] at h

/-- Compatibility forbids a second entry for an exclusive call and preserves its payload. -/
theorem call_lookup_op_left {r frame : Res} {call : CallId} {protection : TagLocations}
    (valid : ✓ (r • frame)) (lookup : get? r.2 call = some (.excl (DiscreteO.mk protection))) :
    get? (r • frame).2 call = some (.excl (DiscreteO.mk protection)) := by
  have cell := Heap.valid_get? (i := call) valid.2
  change ✓ (get? (r.2 • frame.2) call) at cell
  change get? (r.2 • frame.2) call = _
  rw [Heap.get?_op, lookup] at cell ⊢
  cases hf : get? frame.2 call with
  | none => rfl
  | some x =>
    rw [hf] at cell
    exact (Option.not_valid_some_exclN_op_left (n := 0) cell.validN).elim

theorem initial_return {r : Res} {vs vt : Value} {tgt : State}
    (valid : ✓ (initial • r)) (ret : ValueRel r vs vt) (calls : tgt.calls = [0]) :
    (∃ call, tgt.calls = call :: [] ∧ EndCallSat (initial • r) call) ∧
      ResultRel (initial • r) (.value vs) (.value vt) := by
  refine ⟨⟨0, calls, call_lookup_op_left valid (callToken_lookup 0 ∅)⟩, ?_⟩
  change ValueRel ((∅ : TagMapR) • r.1, initial.2 • r.2) vs vt
  rw [Heap.op_empty_left]
  exact ret

private theorem nextCall_lookup_none {r : Res} {src tgt : State} (world : Wsat r src tgt) :
    get? r.2 tgt.nextCall = none := by
  cases lookup : get? r.2 tgt.nextCall with
  | none => rfl
  | some entry =>
    have valid := Heap.valid_get?_valid world.valid.2 lookup
    cases entry with
    | invalid => contradiction
    | excl data =>
      cases data with
      | mk protection =>
        exact (Nat.lt_irrefl _ (world.targetWf.callsBounded _
          (world.callInv _ protection lookup).1)).elim

private theorem callToken_op_eq_insert {r : Res} {call : CallId}
    (fresh : get? r.2 call = none) :
    r • callToken call ∅ = (r.1, insert r.2 call (.excl (DiscreteO.mk (∅ : TagLocations)))) := by
  apply Prod.ext
  · exact Heap.op_empty_right
  · exact comm'.trans (Heap.insert_eq_singleton_op_singleton fresh).symm

theorem initCall_localUpdate {r : Res} {src tgt : State} (world : Wsat r src tgt) :
    (r, (unit : Res)) ~l~> (r • callToken tgt.nextCall ∅, callToken tgt.nextCall ∅) := by
  have fresh := nextCall_lookup_none world
  rw [callToken_op_eq_insert fresh]
  exact LocalUpdate.prod (.id (r.1, unit))
    (Heap.alloc_singleton_local_update fresh trivial)

theorem wsat_initCall {r : Res} {src tgt : State} (world : Wsat r src tgt) :
    Wsat (r • callToken tgt.nextCall ∅) src.initCall.2 tgt.initCall.2 := by
  have update := initCall_localUpdate world
  have fresh := nextCall_lookup_none world
  have token : ✓ (r • callToken tgt.nextCall ∅) := valid_iff_validN.mpr fun n =>
    (local_update_unital.mp update n r world.valid.validN (unit_left_id_dist r).symm).1
  rw [callToken_op_eq_insert fresh] at token ⊢
  obtain ⟨stacks, tags, calls, next, cells⟩ := world.stateRel
  refine ⟨LifecycleStep.initCall.preserves_wf world.sourceWf,
    LifecycleStep.initCall.preserves_wf world.targetWf, token, world.tagInv, ?_, ?_⟩
  · intro call protection lookup
    change get? (insert r.2 tgt.nextCall (.excl (DiscreteO.mk (∅ : TagLocations)))) call = _ at lookup
    by_cases h : tgt.nextCall = call
    · subst call
      rw [get?_insert_eq rfl] at lookup
      injection lookup with lookup
      cases lookup
      refine ⟨by simp [State.initCall], ?_⟩
      intro tag locations atTag
      simp only [get?_empty, reduceCtorEq] at atTag
    · rw [get?_insert_ne h] at lookup
      exact ⟨List.mem_cons_of_mem _ (world.callInv _ _ lookup).1, (world.callInv _ _ lookup).2⟩
  · refine ⟨stacks, tags, ?_, ?_, ?_⟩
    · simp only [State.initCall, calls, next]
    · simp only [State.initCall, next]
    · intro loc live
      obtain publicLoc | ⟨tag, kind, heaplet, tagLookup, heapLookup, owner⟩ := cells loc live
      · exact Or.inl publicLoc
      · refine Or.inr ⟨tag, kind, heaplet, tagLookup, heapLookup, ?_⟩
        obtain localOwner | ⟨unique, call, protection, locations, callLookup, tagMem, locMem⟩ := owner
        · exact Or.inl localOwner
        · refine Or.inr ⟨unique, call, protection, locations, ?_, tagMem, locMem⟩
          have different : tgt.nextCall ≠ call := by
            intro eq
            rw [← eq, fresh] at callLookup
            contradiction
          exact (get?_insert_ne different).trans callLookup

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Res
