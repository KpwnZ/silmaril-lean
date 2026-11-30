module

public import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example3.ProtectedWrite
import all Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example3.Retag
import all Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Examples.Example1.Body
import all Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.MemoryWorld
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.HeadStep.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Retag.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Resource.Thms
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Stack
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Steps

/-!
The frozen mutable retag records both the protected unique cell and the
public relation of the scalar that it contains.
[Frozen retag rule](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/refl_mem_step.v#L1664-1985)
-/

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example1Down

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example1
  (pairedExact shift_zero add_cell swapLast unique)
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example2Down
  (protectorToken tags_with_call scalar_sameTags)
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example3
  (mutable_retag_inv mutable_grant_head install_unique_protector)
open Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity
open Iris Iris.Algebra Iris.ORA
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

/-- A successful write by a public pointer cannot use a private local tag or
invalidate a different unique tag protected by an active call. -/
private theorem write_is_public {r : Res} {s t : State} {loc : Location} {old new : Stack} {idx : Nat}
    {tag : Tag} (world : Res.Wsat r s t) (related : Res.ScalarRel r (.ptr loc tag) (.ptr loc tag))
    (lookup : t.memory.stacks[loc]? = some old) (access : AccessRel old .write tag t.calls idx new)
    (live : (t.memory.heap[loc]?).isSome) : Res.PublicLoc r loc s t := by
  rcases world.stateRel.2.2.2.2 loc live with publicLoc | ⟨id, kind, h, own, cell, priv⟩
  · exact publicLoc
  obtain ⟨ss, st, agrees⟩ := private_value world.valid own cell
  have inv := (world.tagInv id kind h own).2 loc ss st agrees
  rcases priv with rfl | ⟨rfl, c, p, ls, ownCall, tags, inLoc⟩
  · have localPost := (inv trivial).2.2
    change t.memory.stacks[loc]? = some [⟨.unique, .tagged id, none⟩] at localPost
    rw [lookup] at localPost
    cases localPost
    exact (access_singleton_impossible (public_untag related id (by intro h; cases h) own) access).elim
  · obtain ⟨active, owned⟩ := world.callInv c p ownCall
    obtain ⟨stk, pm, found, mem, enabled⟩ := (owned id ls tags).2 loc inLoc
    obtain ⟨_, _, pro, rest, head⟩ := inv ⟨stk, pm, some c, found, mem, enabled⟩
    rw [lookup] at found head
    cases found
    cases head
    let item : Item := ⟨.unique, .tagged id, pro⟩
    have nd := (world.targetWf.stackItems loc _ lookup).2
    have eq : Item.mk pm (.tagged id) (some c) = item :=
      tagged_item_eq nd mem (by simp [item]) rfl rfl
    have isActive : item.isProtected t.calls = true := eq ▸ item_protected active pm id
    have filterEq := access1_preserves_protected (access1_eq_some_iff.mpr access)
    have kept := List.mem_filter.mpr ⟨show item ∈ item :: rest from by simp, isActive⟩
    rw [← filterEq] at kept
    have cannot := access_unique_removed access nd (head := item) rfl rfl
      (Ne.symm (public_untag related id (by intro h; cases h) own))
    exact (cannot (List.mem_filter.mp kept).1).elim

/-- The parent grants the write access needed by the mutable retag. That public
access recovers a related scalar, which the caller keeps in its persistent core
when acquiring the protected unique heaplet. -/
theorem pairedReadableFnEntry {fs ft : FunctionEnv} {post : LocalPost} {ctxS ctxT : Context}
    {s t : State} {r : Res} {n c : Nat} {v : Scalar} {calls : ActiveCalls}
    (stack : t.calls = c :: calls)
    (publicValue : ∀ frame, Res.Wsat (frame • (r • Res.callToken c ∅)) s t →
      Res.ScalarRel (frame • (r • Res.callToken c ∅)) v v)
    (cont : ∀ loc id value extra s' t', t'.calls = t.calls →
      Res.ScalarRel extra value value →
      LocalBody fs ft post (((r • extra) • protectorToken c id loc) • unique id loc value value) n
        (ctxS.plug (.value [.ptr loc (.tagged id)]), s')
        (ctxT.plug (.value [.ptr loc (.tagged id)]), t')) :
    LocalBody fs ft post (r • Res.callToken c ∅) n
      (ctxS.plug (.retag (.value [v]) (.ref true) (.fixedSize 1) .fnEntry), s)
      (ctxT.plug (.retag (.value [v]) (.ref true) (.fixedSize 1) .fnEntry), t) := by
  apply pairedExact rfl rfl
  rintro frame w ⟨out, after, step⟩
  obtain ⟨loc, parent, tag, stacks, counter, call, rest, valueEq, rfl, rfl, top, retag⟩ := mutable_retag_inv step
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
      parent (.tagged t.nextTag) (.uniqueRef false) (some c) t.calls at shape
  obtain ⟨rfl, rfl, cells, outside⟩ := shape
  have hS := MemoryHeadStep.retag (Body := Expr) top retag
  have hT := MemoryHeadStep.retag (Body := Expr) targetTop targetRetag
  let s' : State := {s with memory := {s.memory with stacks}, nextTag := t.nextTag + 1}
  let t' : State := {t with memory := {t.memory with stacks}, nextTag := t.nextTag + 1}
  have ws : s'.Wf := hS.preserves_wf w.sourceWf
  have wt : t'.Wf := hT.preserves_wf w.targetWf
  have cell (l : Location) (eq : l = loc) :
      ∃ old new, t.memory.stacks[l]? = some old ∧ stacks[l]? = some new ∧
        GrantRel old parent ⟨.unique, .tagged t.nextTag, some c⟩ t.calls new := by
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
  have grantAccess : ∃ index accessed, AccessRel old .write parent t.calls index accessed ∧
      new = insertDedup accessed ⟨.unique, .tagged t.nextTag, some c⟩ 0 := by
    simpa [GrantRel, Permission.grants] using grant
  obtain ⟨index, accessed, access, _⟩ := grantAccess
  obtain ⟨tail, rfl⟩ := mutable_grant_head w.targetWf got grant
  have live : (t.memory.heap[loc]?).isSome := by rw [w.targetWf.domains, got]; rfl
  obtain ⟨value, ht⟩ := Option.isSome_iff_exists.mp live
  obtain ⟨sourceValue, hs, rel⟩ := write_is_public w (publicValue frame w) got access live value ht
  cases Res.scalarRel_eq rel
  have next := add_cell (kind := .unique) w' (nextTag_absent w) (Nat.lt_succ_self _)
    hs ht ⟨some c, tail, wrote⟩
  rw [assoc', swapLast (frame • r)] at next
  have protectedWorld := install_unique_protector next (Nat.lt_succ_self _) wrote
  let extra := core (frame • r)
  have afterWorld : Res.Wsat (frame • (((r • extra) • protectorToken c t.nextTag loc) •
      unique t.nextTag loc value value)) s' t' := by
    rw [assoc', assoc', show frame • (r • extra) = frame • r from combine_frame_core frame r,
      swapLast (frame • r)]
    exact protectedWorld
  have tagMap : (frame • (r • Res.callToken c ∅)).1 = (frame • r).1 := by
    rw [assoc', tags_with_call]
  have coreRel : Res.ScalarRel extra value value := scalar_core (scalar_sameTags tagMap rel)
  refine ⟨_, _, _, _, _, step, head_thread (.memory hT), ?_, afterWorld,
    cont loc t.nextTag value extra s' t' rfl coreRel⟩
  intro out after taken
  obtain ⟨l, p, otherTag, otherStacks, otherCounter, c, cs, eq, rfl, rfl, top', retag'⟩ :=
    mutable_retag_inv taken
  have samePtr := List.cons.inj eq |>.1
  cases samePtr
  rw [targetTop] at top'
  cases top'
  rw [targetRetag] at retag'
  cases retag'
  exact ⟨rfl, rfl⟩

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Example1Down
