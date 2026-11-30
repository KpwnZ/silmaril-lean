module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Examples.Example2.Defs
public import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example1.CellSteps
import all Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example1.CellSteps
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Memory.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Lifecycle.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.HeadStep.Thms
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Steps
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.World

/-!
The stack slot has the shared-reference type from Example 2. The physical
one-cell operations and exclusive local heaplet are those used in Example 1.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example2

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Silmaril.Semantics.Rust.StackedBorrows.POPL20.Example2
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example1 hiding slotPlace
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity
open Iris Iris.Algebra Iris.ORA Iris.Std.PartialMap Iris.Std.LawfulPartialMap
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

abbrev slotPlace (loc : Location) (id : Nat) : Expr := .place loc (.tagged id) refType

theorem pairedSlotWrite {fs ft : FunctionEnv} {post : LocalPost} {ctxS ctxT : Context}
    {s t : State} {r : Res} {n id : Nat} {loc : Location} {old v : Scalar}
    (bounded : ∀ frame, Res.Wsat (frame • (r • slot id loc old)) s t →
      ValueTagsIncluded [v] t.nextTag)
    (cont : LocalBody fs ft post (r • slot id loc v) n
      (ctxS.plug (.value [.poison]), written s loc v) (ctxT.plug (.value [.poison]), written t loc v)) :
    LocalBody fs ft post (r • slot id loc old) n
      (ctxS.plug (.write (slotPlace loc id) (.value [v])), s)
      (ctxT.plug (.write (slotPlace loc id) (.value [v])), t) := by
  apply pairedExact rfl rfl
  intro frame w _
  have w' := w
  rw [assoc'] at w'
  obtain ⟨ht, hs, head⟩ := slot_live w'
  have bound := bounded frame w
  have stS : MemoryHeadStep (Body := Expr) s
      (.write loc (.tagged id) refType [v]) _ (written s loc v) (.value [.poison]) :=
    write_head rfl hs (w.stateRel.1.symm ▸ head) (w.stateRel.2.1.symm ▸ bound)
  have stT := write_head (ty := refType) rfl ht head bound
  have next := write_world (by intro h; cases h) w' head
    (stS.preserves_wf w.sourceWf) (stT.preserves_wf w.targetWf) head (.inl rfl)
  rw [← assoc'] at next
  exact ⟨_, _, _, _, _, head_thread (.memory stS), head_thread (.memory stT),
    fun _ _ step => write_exact rfl head step, next, cont⟩

theorem pairedSlotCopy {fs ft : FunctionEnv} {post : LocalPost} {ctxS ctxT : Context}
    {s t : State} {r : Res} {n id : Nat} {loc : Location} {v : Scalar}
    (cont : LocalBody fs ft post (r • slot id loc v) n
      (ctxS.plug (.value [v]), s) (ctxT.plug (.value [v]), t)) :
    LocalBody fs ft post (r • slot id loc v) n
      (ctxS.plug (.copy (slotPlace loc id)), s) (ctxT.plug (.copy (slotPlace loc id)), t) := by
  apply pairedExact rfl rfl
  intro frame w _
  have w' := w
  rw [assoc'] at w'
  obtain ⟨ht, hs, head⟩ := slot_live w'
  exact ⟨_, _, _, _, _, copy_head rfl hs (w.stateRel.1.symm ▸ head) w.sourceWf,
    copy_head rfl ht head w.targetWf, fun _ _ step => copy_exact rfl ht head step, w, cont⟩

theorem pairedSlotAlloc {fs ft : FunctionEnv} {post : LocalPost} {ctxS ctxT : Context}
    {s t : State} {r : Res} {n : Nat}
    (cont : ∀ loc id s' t', t'.calls = t.calls →
      LocalBody fs ft post (r • slot id loc .poison) n
        (ctxS.plug (slotPlace loc id), s') (ctxT.plug (slotPlace loc id), t')) :
    LocalBody fs ft post r n (ctxS.plug (.alloc refType), s)
      (ctxT.plug (.alloc refType), t) := by
  apply pairedExact rfl rfl
  intro frame world _
  let loc : Location := ⟨t.memory.heap.freshBlock, 0⟩
  let id := t.nextTag
  let ty := refType
  let sm := s.memory.initializeAllocation ⟨s.memory.heap.freshBlock, 0⟩ ty.size s.nextTag
  let tm := t.memory.initializeAllocation loc ty.size id
  have scells := initializeAllocation_cells s.memory ⟨s.memory.heap.freshBlock, 0⟩ ty.size s.nextTag
  have tcells := initializeAllocation_cells t.memory loc ty.size id
  have source : LifecycleStep s (.alloc loc (.tagged id) ty)
      ⟨sm, s.calls, s.nextTag + 1, s.nextCall⟩ := by
    dsimp only [loc, id]
    rw [← fresh_block world, ← world.stateRel.2.1]
    exact .alloc ty sm scells
  have target : LifecycleStep t (.alloc loc (.tagged id) ty)
      ⟨tm, t.calls, t.nextTag + 1, t.nextCall⟩ := .alloc ty tm tcells
  have world' := wsat_alloc world scells tcells
  have inside : loc ∈ loc.range ty.size := by
    change loc ∈ loc.range 1
    simp
  have hs : sm.heap[loc]? = some .poison := by
    have cell := (scells loc).1
    rw [fresh_block world] at cell
    rw [ite_eq_left inside] at cell
    have eq : sm = s.memory.initializeAllocation loc ty.size s.nextTag := by
      dsimp only [sm, loc]
      rw [fresh_block world]
    exact congrArg (fun m : Memory => m.heap[loc]?) eq |>.trans cell
  have ht : tm.heap[loc]? = some .poison := by
    have h := (tcells loc).1
    rwa [ite_eq_left inside] at h
  have stack : tm.stacks[loc]? = some [uniqueItem id] := by
    have h := (tcells loc).2
    rwa [ite_eq_left inside] at h
  have newWorld := add_cell (kind := .local) world' (nextTag_absent world)
    (Nat.lt_succ_self _) hs ht stack
  rw [← assoc'] at newWorld
  refine ⟨_, _, _, _, _, head_thread (.memory (.alloc source)), head_thread (.memory (.alloc target)),
    ?_, newWorld, cont loc id _ _ rfl⟩
  intro out after step
  obtain ⟨mem, rfl, rfl, cells⟩ := alloc_inv step
  have heaps : mem.heap = tm.heap := by
    apply Std.ExtHashMap.ext_getElem?
    intro l
    exact ((cells l).1).trans ((tcells l).1).symm
  have stacksEq : mem.stacks = tm.stacks := by
    apply Std.ExtHashMap.ext_getElem?
    intro l
    exact ((cells l).2).trans ((tcells l).2).symm
  have mem_ext {a b : Memory} (heaps : a.heap = b.heap) (stacks : a.stacks = b.stacks) : a = b := by
    cases a
    cases b
    cases heaps
    cases stacks
    rfl
  have eq := mem_ext heaps stacksEq
  exact ⟨rfl, by rw [eq]⟩

theorem pairedSlotFree {fs ft : FunctionEnv} {post : LocalPost} {ctxS ctxT : Context}
    {s t : State} {r : Res} {n id : Nat} {loc : Location} {v : Scalar}
    (cont : ∀ s' t', t'.calls = t.calls →
      LocalBody fs ft post (r • owns id .local ∅) n
        (ctxS.plug (.value [.poison]), s') (ctxT.plug (.value [.poison]), t')) :
    LocalBody fs ft post (r • slot id loc v) n
      (ctxS.plug (.free (slotPlace loc id)), s) (ctxT.plug (.free (slotPlace loc id)), t) := by
  apply pairedExact rfl rfl
  rintro frame w ⟨out, after, source⟩
  obtain ⟨stacks, rfl, rfl, access, block⟩ := free_inv source
  let ty := refType
  have targetBlock (l : Location) (eq : l.block = loc.block) :
      (t.memory.heap[l]?).isSome ↔ l ∈ loc.range ty.size :=
    (heap_domain w l).symm.trans (block l eq)
  have accessT := access
  rw [w.stateRel.1, w.stateRel.2.2.1] at accessT
  have stS := MemoryHeadStep.free (Body := Expr) block access
  have stT := MemoryHeadStep.free (Body := Expr) targetBlock accessT
  have w' := w
  rw [assoc'] at w'
  have head := (slot_live w').2.2
  have absent := own_absent ((fun h => nomatch h) : Res.TagKind.local ≠ .publicTag) w'.valid
  obtain ⟨edited, outside⟩ := memoryDeallocated_eq_some_iff.mp accessT
  obtain ⟨_, _, removed, _, _⟩ := edited 0 (by decide)
  simp only [Int.natCast_zero, shift_zero] at removed
  have next := replace_cell (by intro h; cases h) w'
    (stS.preserves_wf w.sourceWf) (stT.preserves_wf w.targetWf)
    ⟨rfl, w.stateRel.2.1, w.stateRel.2.2.1, w.stateRel.2.2.2.1⟩ rfl rfl
    (new := ∅) Heap.valid_empty
    (fun l ne => by
      have off : l ∉ loc.range ty.size := by simpa [ty, PointeeType.size] using ne
      exact ⟨freeMem_lookup.trans (ite_eq_right off), freeMem_lookup.trans (ite_eq_right off), outside l off⟩)
    (by
      intro i ne k h lookup a b agree pre
      cases k with
      | «local» =>
        exact (other_cell_impossible w' head ne
          ((own_off absent ne.symm).trans lookup) agree trivial).elim
      | unique | publicTag =>
        obtain ⟨_, _, _, found, _, _⟩ := pre
        change stacks[loc]? = _ at found
        rw [removed] at found
        contradiction)
    (by intro l a b lookup; rw [get?_empty] at lookup; contradiction)
    (by
      intro item stack active got mem
      rw [head] at got
      cases got
      have eq := List.mem_singleton.mp mem
      subst item
      simp [Item.isProtected, uniqueItem] at active)
    (by
      intro live
      change ((freeMem t.memory.heap loc ty.size)[loc]?).isSome at live
      simp [freeMem_lookup, ty, PointeeType.size] at live)
  rw [← assoc'] at next
  refine ⟨_, _, _, _, _, source, head_thread (.memory stT), ?_, next, cont _ _ rfl⟩
  intro out' after' step
  obtain ⟨stacks', rfl, rfl, access', _⟩ := free_inv step
  rw [accessT] at access'
  cases access'
  exact ⟨rfl, rfl⟩

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example2
