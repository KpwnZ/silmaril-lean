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

theorem endCall_frame_lookup {frame r : Res} {call : CallId}
    (valid : ✓ (frame • r)) (token : EndCallSat r call) : get? frame.2 call = none := by
  have cell := Heap.valid_get? (i := call) valid.2
  change ✓ (get? (frame.2 • r.2) call) at cell
  rw [Heap.get?_op, token, comm'] at cell
  cases hf : get? frame.2 call with
  | none => rfl
  | some x =>
    rw [hf] at cell
    exact (Option.not_valid_some_exclN_op_left (n := 0) cell.validN).elim

theorem eraseCall_op {frame r : Res} {call : CallId} (absent : get? frame.2 call = none) :
    eraseCall (frame • r) call = frame • eraseCall r call := by
  apply Prod.ext
  · rfl
  change delete (frame.2 • r.2) call = frame.2 • delete r.2 call
  apply equiv_iff_eq.mp
  intro id
  rw [Heap.get?_op frame.2 (delete r.2 call)]
  by_cases same : call = id
  · subst id
    rw [get?_delete_eq rfl, get?_delete_eq rfl, absent]
    rfl
  · rw [get?_delete_ne same, get?_delete_ne same, Heap.get?_op]

theorem endCall_localUpdate {frame r : Res} {call : CallId}
    (valid : ✓ (frame • r)) (token : EndCallSat r call) :
    (frame • r, r) ~l~> (frame • eraseCall r call, eraseCall r call) := by
  rw [← eraseCall_op (endCall_frame_lookup valid token)]
  exact LocalUpdate.prod (.id ((frame • r).1, r.1))
    (Heap.delete_local_update _ token)

private theorem scalarRel_tagMap_eq {r r' : Res} (same : r.1 = r'.1) {ss st : Scalar} :
    ScalarRel r ss st ↔ ScalarRel r' ss st := by
  cases ss <;> cases st <;> simp only [ScalarRel, same]

theorem valueRel_eraseCall {r : Res} {call : CallId} {vs vt : Value} (rel : ValueRel r vs vt) :
    ValueRel (eraseCall r call) vs vt := by
  induction rel with
  | nil => exact .nil
  | cons head _ ih => exact .cons ((scalarRel_tagMap_eq rfl).mp head) ih

theorem wsat_endCall {frame r : Res} {src tgt src' tgt' : State} {call : CallId} {vs vt : Value}
    (world : Wsat (frame • r) src tgt) (token : EndCallSat r call)
    (source : LifecycleStep src (.endCall call vs) src')
    (target : LifecycleStep tgt (.endCall call vt) tgt') :
    Wsat (frame • eraseCall r call) src' tgt' := by
  have sourceWf := source.preserves_wf world.sourceWf
  have targetWf := target.preserves_wf world.targetWf
  have update := endCall_localUpdate world.valid token
  have swap : frame • r = r • frame := comm'
  have valid : ✓ (frame • eraseCall r call) := valid_iff_validN.mpr fun n =>
    (local_update_unital.mp update n frame world.valid.validN swap.dist).1
  have wholeToken : EndCallSat (frame • r) call := by
    rw [swap]
    exact call_lookup_op_left (swap ▸ world.valid) token
  have eraseFrame := eraseCall_op (r := r) (endCall_frame_lookup world.valid token)
  rw [← eraseFrame] at valid ⊢
  obtain ⟨stacks, tags, calls, next, cells⟩ := world.stateRel
  cases source with
  | endCall _ _ srcRest srcTop =>
    cases target with
    | endCall _ _ tgtRest tgtTop =>
      have rests : srcRest = tgtRest := List.cons.inj (srcTop.symm.trans (calls.trans tgtTop)) |>.2
      refine ⟨sourceWf, targetWf, valid, world.tagInv, ?_, stacks, tags, rests, next, ?_⟩
      · intro id protection lookup
        change get? (delete (frame • r).2 call) id = _ at lookup
        obtain ⟨distinct, retainedLookup⟩ := get?_delete_some_iff.mp lookup
        have retained := world.callInv _ _ retainedLookup
        refine ⟨?_, retained.2⟩
        rcases List.mem_cons.mp (tgtTop ▸ retained.1) with same | mem
        · exact (distinct same.symm).elim
        · exact mem
      · intro loc live
        obtain publicLoc | ⟨tag, kind, heaplet, tagLookup, heapLookup, owner⟩ := cells loc live
        · refine Or.inl fun st atTarget => ?_
          obtain ⟨ss, atSource, rel⟩ := publicLoc st atTarget
          exact ⟨ss, atSource, (scalarRel_tagMap_eq rfl).mp rel⟩
        · refine Or.inr ⟨tag, kind, heaplet, tagLookup, heapLookup, ?_⟩
          obtain localOwner | ⟨unique, id, protection, locations, callLookup, tagMem, locMem⟩ := owner
          · exact Or.inl localOwner
          · refine Or.inr ⟨unique, id, protection, locations, ?_, tagMem, locMem⟩
            have distinct : call ≠ id := by
              intro same
              subst id
              have sameProtection : (∅ : TagLocations) = protection := by
                injection wholeToken.symm.trans callLookup with entry
                injection entry with data
                injection data
              rw [← sameProtection, get?_empty] at tagMem
              contradiction
            exact get?_delete_some_iff.mpr ⟨distinct, callLookup⟩

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Res
