module

public import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example2Down.Protector
import all Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example2.Retag
import all Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example1.Body
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.HeadStep.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Retag.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Resource.Thms
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Stack
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Steps

/-!
The actual FnEntry head step establishes the protected item and the shared
heaplet before the continuation acquires the new exclusive call token.
-/

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example2Down

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example1
  (pairedExact shift_zero add_cell swapLast)
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example2
  (shared shared_head shared_retag_inv shared_grant_head)
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity
open Iris Iris.Algebra Iris.ORA
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

/-- Match both retags and transfer the empty call token to a singleton protector. -/
theorem pairedFnEntry {fs ft : FunctionEnv} {post : LocalPost} {ctxS ctxT : Context}
    {s t : State} {r : Res} {n c : Nat} {v : Scalar} {calls : ActiveCalls}
    (stack : t.calls = c :: calls)
    (publicValue : ∀ frame, Res.Wsat (frame • (r • Res.callToken c ∅)) s t →
      Res.ScalarRel (frame • (r • Res.callToken c ∅)) v v)
    (cont : ∀ loc id scalar extra s' t', t'.calls = t.calls →
      Res.ScalarRel extra scalar scalar →
      LocalBody fs ft post (((r • extra) • protectorToken c id loc) • shared id loc scalar) n
        (ctxS.plug (.value [.ptr loc (.tagged id)]), s')
        (ctxT.plug (.value [.ptr loc (.tagged id)]), t')) :
    LocalBody fs ft post (r • Res.callToken c ∅) n
      (ctxS.plug (.retag (.value [v]) (.ref false) (.fixedSize 1) .fnEntry), s)
      (ctxT.plug (.retag (.value [v]) (.ref false) (.fixedSize 1) .fnEntry), t) := by
  apply pairedExact rfl rfl
  rintro frame w ⟨out, after, step⟩
  obtain ⟨loc, parent, tag, stacks, counter, call, rest, valueEq, rfl, rfl, top, retag⟩ := shared_retag_inv step
  have eq : v = .ptr loc parent := List.cons.inj valueEq |>.1
  subst v
  have ⟨sameStacks, sameTags, sameCalls, nextCall, _⟩ := w.stateRel
  have targetRetag := retag
  rw [sameStacks, sameTags, sameCalls] at targetRetag
  have targetTop := sameCalls ▸ top
  have ⟨sameCall, sameRest⟩ := List.cons.inj (stack.symm.trans targetTop)
  subst call rest
  have shape := retagTyped_eq_some_iff.mp targetRetag
  change tag = .tagged t.nextTag ∧ counter = t.nextTag + 1 ∧
    ReborrowPointwise t.memory.stacks stacks loc [true]
      parent (.tagged t.nextTag) .sharedRef (some c) t.calls at shape
  obtain ⟨rfl, rfl, cells, outside⟩ := shape
  have hS := MemoryHeadStep.retag (Body := Expr) top retag
  have hT := MemoryHeadStep.retag (Body := Expr) targetTop targetRetag
  let s' : State := {s with memory := {s.memory with stacks}, nextTag := t.nextTag + 1}
  let t' : State := {t with memory := {t.memory with stacks}, nextTag := t.nextTag + 1}
  have ws : s'.Wf := hS.preserves_wf w.sourceWf
  have wt : t'.Wf := hT.preserves_wf w.targetWf
  have cell (l : Location) (eq : l = loc) :
      ∃ old new, t.memory.stacks[l]? = some old ∧ stacks[l]? = some new ∧
        GrantRel old parent ⟨.sharedRO, .tagged t.nextTag, some c⟩ t.calls new := by
    subst l
    simpa only [Int.natCast_zero, shift_zero, ReborrowKind.permission, List.getElem?_cons_zero, Option.getD_some, ite_true] using cells 0 (by decide)
  have w' : Res.Wsat (frame • (r • Res.callToken c ∅)) s' t' := by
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
  have topShared : t.nextTag ∈ Res.activeSRO (⟨.sharedRO, .tagged t.nextTag, some c⟩ :: tail) :=
    shared_head ..
  have next := add_cell (kind := .publicTag) w' (nextTag_absent w) (Nat.lt_succ_self _)
    hs ht ⟨_, wrote, topShared⟩
  rw [assoc', swapLast (frame • r)] at next
  have withProtection := install_protector next (Nat.lt_succ_self _) wrote
  let extra := core (frame • r)
  have withCore : Res.Wsat (frame • (((r • extra) • protectorToken c t.nextTag loc) •
      shared t.nextTag loc value)) s' t' := by
    rw [assoc', assoc', show frame • (r • extra) = frame • r from combine_frame_core frame r,
      swapLast (frame • r)]
    exact withProtection
  have tagMap : (frame • (r • Res.callToken c ∅)).1 = (frame • r).1 := by
    rw [assoc', tags_with_call]
  have coreRel : Res.ScalarRel extra value value := scalar_core (scalar_sameTags tagMap rel)
  refine ⟨_, _, _, _, _, step, head_thread (.memory hT), ?_, withCore,
    cont loc t.nextTag value extra s' t' rfl coreRel⟩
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

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example2Down
