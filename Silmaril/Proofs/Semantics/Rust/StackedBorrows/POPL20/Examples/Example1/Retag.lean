module

public import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example1.CellSteps
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.HeadStep.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Retag.Thms
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Stack
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Steps

/-!
Default mutable retagging for the one-cell integer. The new tag is exclusive
in the resource and is installed at the head of the borrow stack.
-/


public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example1

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity
open Iris Iris.Algebra Iris.ORA
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

private theorem unique_grant_head {s : State} {loc : Location} {old new : Stack} {parent : Tag}
    (wf : s.Wf) (before : s.memory.stacks[loc]? = some old)
    (grant : GrantRel old parent (uniqueItem s.nextTag) s.calls new) :
    ∃ tail, new = uniqueItem s.nextTag :: tail := by
  have grant' : ∃ i accessed, AccessRel old .write parent s.calls i accessed ∧
      new = insertDedup accessed (uniqueItem s.nextTag) 0 := by
    simpa [GrantRel, uniqueItem, Permission.grants] using grant
  obtain ⟨i, accessed, access, rfl⟩ := grant'
  have fresh (mem : uniqueItem s.nextTag ∈ accessed) : False := by
    have oldMem := access_old_item access mem (by simp [uniqueItem])
    have bound := (wf.stackItems loc old before).1 (uniqueItem s.nextTag) oldMem
    exact (Nat.lt_irrefl _ (show s.nextTag < s.nextTag from bound.1))
  refine ⟨accessed, ?_⟩
  cases accessed with
  | nil => simp [insertDedup]
  | cons head tail =>
    have ne : head ≠ uniqueItem s.nextTag := by
      rintro rfl
      exact fresh (by simp)
    simp [insertDedup, ne]

/-- Default mutable retagging creates an exclusive singleton heaplet. The
physical heaps are read through the synchronized stack domains. -/
theorem pairedRetag {fs ft : FunctionEnv} {post : LocalPost} {ctxS ctxT : Context}
    {s t : State} {r : Res} {n : Nat} {v : Scalar}
    (publicValue : ∀ frame, Res.Wsat (frame • r) s t → Res.ScalarRel (frame • r) v v)
    (cont : ∀ loc id ss st s' t', t'.calls = t.calls →
      LocalBody fs ft post (r • unique id loc ss st) n
        (ctxS.plug (.value [.ptr loc (.tagged id)]), s')
        (ctxT.plug (.value [.ptr loc (.tagged id)]), t')) :
    LocalBody fs ft post r n
      (ctxS.plug (.retag (.value [v]) (.ref true) (.fixedSize 1) .default), s)
      (ctxT.plug (.retag (.value [v]) (.ref true) (.fixedSize 1) .default), t) := by
  apply pairedExact rfl rfl
  rintro frame w ⟨out, after, step⟩
  obtain ⟨loc, parent, tag, stacks, counter, call, rest, valueEq, rfl, rfl, top, retag⟩ := retag_inv step
  have eq : v = .ptr loc parent := List.cons.inj valueEq |>.1
  subst v
  have ⟨sameStacks, sameTags, sameCalls, nextCall, _⟩ := w.stateRel
  have targetRetag := retag
  rw [sameStacks, sameTags, sameCalls] at targetRetag
  have shape := retagTyped_eq_some_iff.mp targetRetag
  change tag = .tagged t.nextTag ∧ counter = t.nextTag + 1 ∧
    ReborrowPointwise t.memory.stacks stacks loc [true]
      parent (.tagged t.nextTag) (.uniqueRef false) none t.calls at shape
  obtain ⟨rfl, rfl, cells, outside⟩ := shape
  have targetTop := sameCalls ▸ top
  have hS := MemoryHeadStep.retag (Body := Expr) top retag
  have hT := MemoryHeadStep.retag (Body := Expr) targetTop targetRetag
  let s' : State := {s with memory := {s.memory with stacks}, nextTag := t.nextTag + 1}
  let t' : State := {t with memory := {t.memory with stacks}, nextTag := t.nextTag + 1}
  have ws : s'.Wf := hS.preserves_wf w.sourceWf
  have wt : t'.Wf := hT.preserves_wf w.targetWf
  have cell (l : Location) (eq : l = loc) :
      ∃ old new, t.memory.stacks[l]? = some old ∧ stacks[l]? = some new ∧
        GrantRel old parent (uniqueItem t.nextTag) t.calls new := by
    subst l
    simpa only [Int.natCast_zero, shift_zero, uniqueItem, ReborrowKind.permission] using cells 0 (by decide)
  have w' : Res.Wsat (frame • r) s' t' := by
    apply wsat_edit w ws wt rfl rfl sameCalls nextCall rfl (Nat.le_succ _)
    · intro l
      by_cases eq : l = loc
      · obtain ⟨old, new, got, wrote, grant⟩ := cell l eq
        change CellFrame _ _ _ _ _ stacks[l]?
        rw [got, wrote]
        exact cell_grant (loc := loc) (publicValue frame w) (w.targetWf.stackItems l old got).2 grant
          (fun id lt eq => Nat.ne_of_lt lt (Tag.tagged.inj eq))
          (by simp [uniqueItem]) ⟨rfl, rfl⟩
      · exact cell_unchanged (outside l (by simpa using eq)) ⟨rfl, rfl⟩
    · exact fun _ _ => .inl ⟨rfl, rfl⟩
  obtain ⟨old, new, got, wrote, grant⟩ := cell loc rfl
  obtain ⟨tail, rfl⟩ := unique_grant_head w.targetWf got grant
  have live : (t.memory.heap[loc]?).isSome := by rw [w.targetWf.domains, got]; rfl
  obtain ⟨st, ht⟩ := Option.isSome_iff_exists.mp live
  obtain ⟨ss, hs⟩ := Option.isSome_iff_exists.mp ((heap_domain w loc).2 live)
  have next := add_cell (kind := .unique) w' (nextTag_absent w) (Nat.lt_succ_self _)
    hs ht ⟨none, tail, wrote⟩
  rw [← assoc'] at next
  refine ⟨_, _, _, _, _, step, head_thread (.memory hT), ?_, next,
    cont loc t.nextTag ss st s' t' rfl⟩
  intro out after taken
  obtain ⟨l, p, otherTag, otherStacks, otherCounter, c, cs, eq, rfl, rfl, top', retag'⟩ :=
    retag_inv taken
  have samePtr := List.cons.inj eq |>.1
  cases samePtr
  rw [targetTop] at top'
  cases top'
  rw [targetRetag] at retag'
  cases retag'
  exact ⟨rfl, rfl⟩

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example1
