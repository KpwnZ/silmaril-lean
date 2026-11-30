module

public import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example2.Shared
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.HeadStep.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Retag.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Resource.Thms
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Stack
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Steps

/-!
The default shared retag creates a public singleton agreement heaplet. Its
grant reads through the old public pointer, which supplies the scalar's
public relation before the new tag is added.
-/

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example2

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example1 hiding slotPlace
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity
open Iris Iris.Algebra Iris.ORA
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

private theorem shared_retag_inv {fs : FunctionEnv} {v : Value} {out : Expr} {s s' : State} {kind : RetagKind}
    (step : ThreadStep fs (.retag (.value v) (.ref false) (.fixedSize 1) kind, s) (out, s')) :
    ∃ loc parent tag stacks counter call rest,
      v = [.ptr loc parent] ∧
      out = .value [.ptr loc tag] ∧ s' = {s with memory := {s.memory with stacks}, nextTag := counter} ∧
      s.calls = call :: rest ∧
      retagTyped s.memory.stacks s.nextTag s.calls call loc parent kind (.ref false) (.fixedSize 1) =
        some (tag, stacks, counter) := by
  obtain ⟨_, head⟩ := ready_head (.retag v _ _ _) step
  generalize eq : Expr.retag (.value v) (.ref false) (.fixedSize 1) kind = redex at head
  cases head with
  | pure h => cases h <;> contradiction
  | memory h =>
    cases h with
    | retag top retag => cases eq; exact ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, top, retag⟩
    | _ => contradiction

private theorem shared_grant_head {s : State} {loc : Location} {old new : Stack} {parent : Tag}
    {pro : Option CallId}
    (wf : s.Wf) (before : s.memory.stacks[loc]? = some old)
    (grant : GrantRel old parent ⟨.sharedRO, .tagged s.nextTag, pro⟩ s.calls new) :
    (∃ i accessed, AccessRel old .read parent s.calls i accessed) ∧
      ∃ tail, new = ⟨.sharedRO, .tagged s.nextTag, pro⟩ :: tail := by
  let fresh : Item := ⟨.sharedRO, .tagged s.nextTag, pro⟩
  have grant' : ∃ i accessed, AccessRel old .read parent s.calls i accessed ∧
      new = insertDedup accessed fresh 0 := by
    simpa [GrantRel, fresh, Permission.grants] using grant
  obtain ⟨i, accessed, access, rfl⟩ := grant'
  refine ⟨⟨i, accessed, access⟩, accessed, ?_⟩
  have absent (mem : fresh ∈ accessed) : False := by
    have oldMem := access_old_item access mem (by simp [fresh])
    have bound := (wf.stackItems loc old before).1 fresh oldMem
    exact (Nat.lt_irrefl _ (show s.nextTag < s.nextTag from bound.1))
  change insertDedup accessed fresh 0 = fresh :: accessed
  cases accessed with
  | nil => simp [insertDedup]
  | cons head tail =>
    have ne : head ≠ fresh := by
      rintro rfl
      exact absent (by simp)
    simp [insertDedup, ne]

/-- Both sides install the same fresh shared tag and retain the related scalar
recorded by the new heaplet. -/
theorem pairedSharedRetag {fs ft : FunctionEnv} {post : LocalPost} {ctxS ctxT : Context}
    {s t : State} {r : Res} {n : Nat} {v : Scalar}
    (publicValue : ∀ frame, Res.Wsat (frame • r) s t → Res.ScalarRel (frame • r) v v)
    (cont : ∀ loc id scalar extra s' t', t'.calls = t.calls →
      Res.ScalarRel extra scalar scalar →
      (∃ stack, t'.memory.stacks[loc]? = some stack ∧ id ∈ Res.activeSRO stack) →
      LocalBody fs ft post ((r • extra) • shared id loc scalar) n
        (ctxS.plug (.value [.ptr loc (.tagged id)]), s')
        (ctxT.plug (.value [.ptr loc (.tagged id)]), t')) :
    LocalBody fs ft post r n
      (ctxS.plug (.retag (.value [v]) (.ref false) (.fixedSize 1) .default), s)
      (ctxT.plug (.retag (.value [v]) (.ref false) (.fixedSize 1) .default), t) := by
  apply pairedExact rfl rfl
  rintro frame w ⟨out, after, step⟩
  obtain ⟨loc, parent, tag, stacks, counter, call, rest, valueEq, rfl, rfl, top, retag⟩ := shared_retag_inv step
  have eq : v = .ptr loc parent := List.cons.inj valueEq |>.1
  subst v
  have ⟨sameStacks, sameTags, sameCalls, nextCall, _⟩ := w.stateRel
  have targetRetag := retag
  rw [sameStacks, sameTags, sameCalls] at targetRetag
  have shape := retagTyped_eq_some_iff.mp targetRetag
  change tag = .tagged t.nextTag ∧ counter = t.nextTag + 1 ∧
    ReborrowPointwise t.memory.stacks stacks loc [true]
      parent (.tagged t.nextTag) .sharedRef none t.calls at shape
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
        GrantRel old parent ⟨.sharedRO, .tagged t.nextTag, none⟩ t.calls new := by
    subst l
    simpa only [Int.natCast_zero, shift_zero, ReborrowKind.permission, List.getElem?_cons_zero, Option.getD_some, ite_true] using cells 0 (by decide)
  have w' : Res.Wsat (frame • r) s' t' := by
    apply wsat_edit w ws wt rfl rfl sameCalls nextCall rfl (Nat.le_succ _)
    · intro l
      by_cases eq : l = loc
      · obtain ⟨old, new, got, wrote, grant⟩ := cell l eq
        change CellFrame _ _ _ _ _ stacks[l]?
        rw [got, wrote]
        exact cell_grant (loc := loc) (publicValue frame w) (w.targetWf.stackItems l old got).2 grant
          (fun id lt eq => Nat.ne_of_lt lt (Tag.tagged.inj eq))
          (by simp) ⟨rfl, rfl⟩
      · exact cell_unchanged (outside l (by simpa using eq)) ⟨rfl, rfl⟩
    · exact fun _ _ => .inl ⟨rfl, rfl⟩
  obtain ⟨old, new, got, wrote, grant⟩ := cell loc rfl
  obtain ⟨⟨i, accessed, access⟩, tail, rfl⟩ := shared_grant_head w.targetWf got grant
  have live : (t.memory.heap[loc]?).isSome := by rw [w.targetWf.domains, got]; rfl
  obtain ⟨value, ht⟩ := Option.isSome_iff_exists.mp live
  obtain ⟨valueS, hs, rel⟩ := read_is_public w (publicValue frame w) got access live value ht
  cases Res.scalarRel_eq rel
  have topShared : t.nextTag ∈ Res.activeSRO (⟨.sharedRO, .tagged t.nextTag, none⟩ :: tail) :=
    shared_head ..
  have next := add_cell (kind := .publicTag) w' (nextTag_absent w) (Nat.lt_succ_self _)
    hs ht ⟨_, wrote, topShared⟩
  let extra := core (frame • r)
  have withCore : Res.Wsat (frame • ((r • extra) • shared t.nextTag loc value)) s' t' := by
    rw [assoc', show frame • (r • extra) = frame • r from combine_frame_core frame r]
    exact next
  have coreRel : Res.ScalarRel extra value value := scalar_core rel
  refine ⟨_, _, _, _, _, step, head_thread (.memory hT), ?_, withCore,
    cont loc t.nextTag value extra s' t' rfl coreRel ⟨_, wrote, topShared⟩⟩
  intro out after taken
  obtain ⟨l, p, otherTag, otherStacks, otherCounter, c, cs, eq, rfl, rfl, top', retag'⟩ :=
    shared_retag_inv taken
  have samePtr := List.cons.inj eq |>.1
  cases samePtr
  rw [targetTop] at top'
  cases top'
  rw [targetRetag] at retag'
  cases retag'
  exact ⟨rfl, rfl⟩

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example2
