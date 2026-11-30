module

public import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Syntax
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.HeadStep.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Lifecycle.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Memory.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Retag.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Resource.Thms
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.MemoryWorld
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.World

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Iris Iris.ORA Iris.Algebra
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

private theorem paired_read {r : Res} {s t : State} {base : Location} {tag : Tag} {size : Nat}
    {v : Value} {stacks : Stacks} (world : Res.Wsat r s t)
    (pointer : Res.ScalarRel r (.ptr base tag) (.ptr base tag))
    (read : readMem t.memory.heap base size = some v)
    (access : memoryAccess t.memory.stacks base size .read tag t.calls = some stacks) :
    readMem s.memory.heap base size = some v ∧ Res.ValueRel r v v := by
  obtain ⟨len, readCell⟩ := readMem_eq_some_iff.mp read
  have each (i : Nat) (hi : i < size) :
      ∃ x, s.memory.heap[base.shift i]? = some x ∧ v[i]? = some x ∧ Res.ScalarRel r x x := by
    have inside : i < v.length := len ▸ hi
    have found : v[i]? = some v[i] := List.getElem?_eq_getElem inside
    have loc := (readCell i hi).trans found
    obtain ⟨old, _, new, stack, _, rel⟩ := (memoryAccess_eq_some_iff.mp access).1 i hi
    have pub := read_is_public world (loc := base.shift i)
      ⟨rfl, rfl, pointer.2.2⟩ stack rel (by simp [loc])
    obtain ⟨ss, got, related⟩ := pub _ loc
    have eq := Res.scalarRel_eq related
    subst ss
    exact ⟨_, got, found, related⟩
  refine ⟨readMem_eq_some_iff.mpr ⟨len, ?_⟩, value_refl_iff.mpr ?_⟩
  · intro i hi
    obtain ⟨_, got, found, _⟩ := each i hi
    exact got.trans found.symm
  · intro x mem
    obtain ⟨i, bound, found⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨ss, _, eq, rel⟩ := each i (len ▸ bound)
    rw [List.getElem?_eq_getElem bound, found] at eq
    cases eq
    exact rel

private theorem access_cells {r : Res} {t : State} {base : Location} {tag : Tag}
    {kind : AccessKind} {n : Nat} {stacks : Stacks} {kept : Location → Prop}
    (wf : t.Wf) (pointer : Res.ScalarRel r (.ptr base tag) (.ptr base tag))
    (access : memoryAccess t.memory.stacks base n kind tag t.calls = some stacks)
    (outside : ∀ loc, loc ∉ base.range n → kept loc)
    (readKeeps : kind = .read → ∀ loc, kept loc) :
    ∀ loc, CellFrame r t.calls t.nextTag (kept loc) t.memory.stacks[loc]? stacks[loc]? := by
  intro loc
  obtain ⟨inside, frame⟩ := memoryAccess_eq_some_iff.mp access
  by_cases h : loc ∈ base.range n
  · obtain ⟨i, bound, rfl⟩ := mem_range.mp h
    obtain ⟨old, idx, new, found, wrote, rel⟩ := inside i bound
    rw [wrote, found]
    exact cell_access (loc := base) pointer (wf.stackItems _ _ found).2 rel (fun h => readKeeps h _)
  · exact cell_unchanged (frame loc h) (outside loc h)

private theorem free_cells {r : Res} {t : State} {base : Location} {tag : Tag}
    {n : Nat} {stacks : Stacks} {kept : Location → Prop}
    (pointer : Res.ScalarRel r (.ptr base tag) (.ptr base tag))
    (free : memoryDeallocated t.memory.stacks base n tag t.calls = some stacks)
    (outside : ∀ loc, loc ∉ base.range n → kept loc) :
    ∀ loc, CellFrame r t.calls t.nextTag (kept loc) t.memory.stacks[loc]? stacks[loc]? := by
  intro loc
  obtain ⟨inside, frame⟩ := memoryDeallocated_eq_some_iff.mp free
  by_cases h : loc ∈ base.range n
  · obtain ⟨i, bound, rfl⟩ := mem_range.mp h
    obtain ⟨old, found, deleted, grant, unprotected⟩ := inside i bound
    rw [deleted, found]
    exact cell_free (loc := base) pointer grant unprotected
  · exact cell_unchanged (frame loc h) (outside loc h)

private theorem plan_tag {nextTag call : Nat} {kind : RetagKind} {ptr : PointerKind}
    {tag : Tag} {reborrow : ReborrowKind} {protector : Option CallId}
    (plan : retagPlan nextTag call kind ptr = some (tag, reborrow, protector)) :
    tag = .tagged nextTag ∨ tag = .untagged := by
  cases ptr with
  | ref mutable => cases mutable <;> simp [retagPlan] at plan <;> exact .inl plan.1.symm
  | box => simp [retagPlan] at plan; exact .inl plan.1.symm
  | raw mutable =>
    by_cases h : kind = .raw
    · simp [retagPlan, h] at plan
      exact .inr plan.1.symm
    · simp [retagPlan, h] at plan

private theorem grant_enabled (kind : ReborrowKind) (frozen : Bool) :
    kind.permission frozen ≠ .disabled := by
  cases kind with
  | uniqueRef phased => cases phased <;> simp [ReborrowKind.permission]
  | sharedRef => cases frozen <;> decide
  | rawRef mutable => cases mutable <;> cases frozen <;> decide

private theorem paired_retag {r : Res} {s t : State} {base : Location} {parent tag : Tag}
    {ty : PointeeType} {kind : RetagKind} {ptr : PointerKind} {call : CallId}
    {stacks : Stacks} {counter : Nat}
    (world : Res.Wsat r s t)
    (pointer : Res.ScalarRel r (.ptr base parent) (.ptr base parent))
    (success : retagTyped t.memory.stacks t.nextTag t.calls call base parent kind ptr ty =
      some (tag, stacks, counter))
    (swf : ({s with memory := {s.memory with stacks}, nextTag := counter} : State).Wf)
    (twf : ({t with memory := {t.memory with stacks}, nextTag := counter} : State).Wf) :
    Res.Wsat r {s with memory := {s.memory with stacks}, nextTag := counter}
      {t with memory := {t.memory with stacks}, nextTag := counter} ∧
      (tag = parent ∨ tag = .untagged ∨ tag = .tagged t.nextTag ∧ counter = t.nextTag + 1) := by
  obtain ⟨oldStacks, oldTags, calls, nextCall, _⟩ := world.stateRel
  have identity (h : (tag, stacks, counter) = (parent, t.memory.stacks, t.nextTag)) :
      Res.Wsat r {s with memory := {s.memory with stacks}, nextTag := counter}
        {t with memory := {t.memory with stacks}, nextTag := counter} ∧
        (tag = parent ∨ tag = .untagged ∨ tag = .tagged t.nextTag ∧ counter = t.nextTag + 1) := by
    obtain ⟨rfl, eq⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    refine ⟨?_, .inl rfl⟩
    exact wsat_edit world swf twf rfl rfl calls nextCall rfl (Nat.le_refl _)
      (fun _ => cell_unchanged rfl ⟨rfl, rfl⟩) (fun _ _ => .inl ⟨rfl, rfl⟩)
  have info := retagTyped_eq_some_iff.mp success
  cases hplan : retagPlan t.nextTag call kind ptr with
  | none => exact identity (by simpa only [hplan] using info)
  | some plan =>
    obtain ⟨fresh, rb, pro⟩ := plan
    rw [hplan] at info
    by_cases zero : ty.size = 0
    · exact identity (by simpa only [zero, ite_true] using info)
    · simp only [zero, ite_false] at info
      obtain ⟨rfl, rfl, inside, outside⟩ := info
      have hnew := plan_tag hplan
      refine ⟨wsat_edit world swf twf rfl rfl calls nextCall rfl (Nat.le_succ _) ?_
        (fun _ _ => .inl ⟨rfl, rfl⟩), ?_⟩
      · intro loc
        have len := reborrowRuns_size ty rb
        by_cases covered : loc ∈ base.range ty.size
        · obtain ⟨i, bound, rfl⟩ := mem_range.mp covered
          obtain ⟨old, new, found, got, rel⟩ := inside i (len ▸ bound)
          rw [found, got]
          apply cell_grant (loc := base) pointer (world.targetWf.stackItems _ _ found).2 rel
          · intro id bound
            rcases hnew with rfl | rfl
            · intro equal
              exact (Nat.lt_irrefl _ (Tag.tagged.inj equal ▸ bound))
            · intro equal
              cases equal
          · exact grant_enabled _ _
          · exact ⟨rfl, rfl⟩
        · exact cell_unchanged (outside loc (len ▸ covered)) ⟨rfl, rfl⟩
      · exact hnew.elim (fun h => .inr (.inr ⟨h, rfl⟩)) (fun h => .inr (.inl h))

/-- The public memory steps in frozen
[`refl_mem_step.v`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/refl_mem_step.v).
A matching step extends the local resource and retains the active call. -/
theorem memory_match {frame r : Res} {s t t' : State} {redex result : HeadExpr Expr}
    {event : HeadEvent} (ready : PublicExpr r redex.toExpr) (world : Res.Wsat (frame • r) s t)
    (step : MemoryHeadStep t redex event t' result) :
    ∃ extra s' event', MemoryHeadStep s redex event' s' result ∧
      Res.Wsat (frame • (r • extra)) s' t' ∧ PublicExpr (r • extra) result.toExpr ∧
      t'.calls = t.calls := by
  have ⟨stacks, tags, calls, nextCall, _⟩ := world.stateRel
  cases step with
  | @alloc base tag ty after alloc =>
    cases alloc with
    | alloc _ tm tcells =>
      let sm := s.memory.initializeAllocation ⟨s.memory.heap.freshBlock, 0⟩ ty.size s.nextTag
      have scells := initializeAllocation_cells s.memory ⟨s.memory.heap.freshBlock, 0⟩ ty.size s.nextTag
      have source : LifecycleStep s (.alloc ⟨t.memory.heap.freshBlock, 0⟩ (.tagged t.nextTag) ty)
          ⟨sm, s.calls, s.nextTag + 1, s.nextCall⟩ := by
        rw [← fresh_block world, ← tags]
        exact .alloc ty sm scells
      have w := wsat_alloc world scells tcells
      have newWorld := wsat_public_token w (nextTag_absent world) (Nat.lt_succ_self _)
      rw [← assoc'] at newWorld
      exact ⟨publicToken t.nextTag, _, _, .alloc source, newWorld,
        public_token_new (valid_local newWorld.valid), rfl⟩
  | initCall => contradiction
  | endCall => contradiction
  | @copy base tag ty v α read access bounded =>
    have ptr : Res.ScalarRel (frame • r) (.ptr base tag) (.ptr base tag) :=
      scalar_frame world.valid (pointer_rel_iff.mpr ready)
    obtain ⟨readS, rel⟩ := paired_read world ptr read access
    have source : MemoryHeadStep (Body := Expr) s (.copy base tag ty) (.copy base tag ty v)
        {s with memory := {s.memory with stacks := α}} (.value v) :=
      .copy readS (by rwa [stacks, calls]) (tags.symm ▸ bounded)
    have tgt := (MemoryHeadStep.copy (Body := Expr) read access bounded)
    have w := wsat_edit world (source.preserves_wf world.sourceWf) (tgt.preserves_wf world.targetWf)
      rfl tags calls nextCall rfl (Nat.le_refl _)
      (access_cells world.targetWf ptr access (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩))
      (fun _ _ => .inl ⟨rfl, rfl⟩)
    have w' : Res.Wsat (frame • (r • core (frame • r)))
        {s with memory := {s.memory with stacks := α}}
        {t with memory := {t.memory with stacks := α}} := by
      rw [combine_frame_core]
      exact w
    have resultRel : Res.ValueRel (r • core (frame • r)) v v := by
      rw [comm']
      apply value_mono (r := core (frame • r)) (frame := r) ?_ (value_core rel)
      rw [comm']
      exact valid_local w'.valid
    exact ⟨_, _, _, source, w', resultRel, rfl⟩
  | @write base tag ty v α length defined access bounded =>
    have ptr : Res.ScalarRel (frame • r) (.ptr base tag) (.ptr base tag) :=
      scalar_frame world.valid (pointer_rel_iff.mpr ready.1)
    have stored : Res.ValueRel r v v := ready.2
    have source : MemoryHeadStep (Body := Expr) s (.write base tag ty v) (.write base tag ty v)
        {s with memory := ⟨writeMem s.memory.heap base v, α⟩} (.value [.poison]) :=
      .write length (fun i hi => (heap_domain world _).2 (defined i hi))
        (by rwa [stacks, calls]) (tags.symm ▸ bounded)
    have tgt := MemoryHeadStep.write (Body := Expr) length defined access bounded
    have outside (loc : Location) (h : loc ∉ base.range ty.size) :
        (writeMem s.memory.heap base v)[loc]? = s.memory.heap[loc]? ∧
          (writeMem t.memory.heap base v)[loc]? = t.memory.heap[loc]? := by
      rw [← length] at h
      exact ⟨writeMem_outside h, writeMem_outside h⟩
    have w := wsat_edit world (source.preserves_wf world.sourceWf) (tgt.preserves_wf world.targetWf)
      rfl tags calls nextCall rfl (Nat.le_refl _)
      (access_cells world.targetWf ptr access outside (by intro eq; contradiction)) (by
        intro loc _
        by_cases h : loc ∈ base.range ty.size
        · right
          obtain ⟨i, covered, rfl⟩ := mem_range.mp h
          have hi : i < v.length := length ▸ covered
          intro st found
          change (writeMem t.memory.heap base v)[base.shift i]? = some st at found
          rw [writeMem_inside hi, List.getElem?_eq_getElem hi] at found
          have eq := Option.some.inj found
          subst st
          exact ⟨_, (writeMem_inside hi).trans (List.getElem?_eq_getElem hi), scalar_frame world.valid
            (value_refl_iff.mp stored _ (List.getElem_mem hi))⟩
        · exact .inl (outside loc h))
    refine ⟨unit, _, _, source, ?_, ?_, rfl⟩
    · rwa [unit_right_id_L]
    · exact value_refl_iff.mpr (by simp [Res.ScalarRel])
  | @free base tag ty α exactBlock access =>
    have ptr : Res.ScalarRel (frame • r) (.ptr base tag) (.ptr base tag) :=
      scalar_frame world.valid (pointer_rel_iff.mpr ready)
    have source : MemoryHeadStep (Body := Expr) s (.free base tag ty) (.free base tag ty)
        {s with memory := ⟨freeMem s.memory.heap base ty.size, α⟩} (.value [.poison]) :=
      .free (fun loc h => (heap_domain world loc).trans (exactBlock loc h))
        (by rwa [stacks, calls])
    have tgt := MemoryHeadStep.free (Body := Expr) exactBlock access
    have outside (loc : Location) (h : loc ∉ base.range ty.size) :
        (freeMem s.memory.heap base ty.size)[loc]? = s.memory.heap[loc]? ∧
          (freeMem t.memory.heap base ty.size)[loc]? = t.memory.heap[loc]? := by
      simp [freeMem_lookup, h]
    have w := wsat_edit world (source.preserves_wf world.sourceWf) (tgt.preserves_wf world.targetWf)
      rfl tags calls nextCall rfl (Nat.le_refl _)
      (free_cells ptr access outside) (by
        intro loc live
        change ((freeMem t.memory.heap base ty.size)[loc]?).isSome at live
        by_cases h : loc ∈ base.range ty.size
        · simp [freeMem_lookup, h] at live
        · exact .inl (outside loc h))
    refine ⟨unit, _, _, source, ?_, ?_, rfl⟩
    · rwa [unit_right_id_L]
    · exact value_refl_iff.mpr (by simp [Res.ScalarRel])
  | @retag base parent tag ptr ty kind call rest α counter top retag =>
    have rel : Res.ScalarRel r (.ptr base parent) (.ptr base parent) :=
      value_refl_iff.mp ready (.ptr base parent) (by simp)
    have source : MemoryHeadStep (Body := Expr) s (.retag base parent ptr ty kind) (.retag base parent tag ptr ty kind)
        {s with memory := {s.memory with stacks := α}, nextTag := counter} (.value [.ptr base tag]) :=
      .retag (calls.symm ▸ top) (by rwa [stacks, tags, calls])
    have target := MemoryHeadStep.retag (Body := Expr) top retag
    obtain ⟨w, tagShape⟩ := paired_retag world (scalar_frame world.valid rel) retag
      (source.preserves_wf world.sourceWf) (target.preserves_wf world.targetWf)
    rcases tagShape with rfl | rfl | ⟨rfl, hcounter⟩
    · refine ⟨unit, _, _, source, ?_, ?_, rfl⟩
      · rwa [unit_right_id_L]
      · rw [unit_right_id_L]
        exact ready
    · refine ⟨unit, _, _, source, ?_, ?_, rfl⟩
      · rwa [unit_right_id_L]
      · exact value_refl_iff.mpr (by simp [Res.ScalarRel])
    · have w' := wsat_public_token w (nextTag_absent world) (by simp [hcounter])
      rw [← assoc'] at w'
      exact ⟨_, _, _, source, w', value_refl_iff.mpr (by
        simp only [List.mem_singleton]
        intro item eq
        subst item
        exact ⟨rfl, rfl, public_token_new (valid_local w'.valid)⟩), rfl⟩

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity
