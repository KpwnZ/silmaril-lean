module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Mask

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family
open PhaseScheduler (Model)
open OpenCall (seq)

private theorem unmask_selected {m : Model} {fs : List Footprint} {plans : Plans} {t s : Pool} {j : Nat}
    {plan : Plan} (related : Related m fs plans t s) (atPlan : plans[j]? = some (some plan)) :
    Pending m fs j plan.parent plan.child plan.parentT plan.parentS plan.childT plan.childS
      (mask (plans.set j none) t) (mask (plans.set j none) s) := by
  have cert := related.atPending atPlan
  have visible := clear_selected (List.getElem?_eq_some_iff.mp atPlan).1
  obtain ⟨a, b, mainT, mainS, frames, main⟩ := related.framed
  obtain ⟨_, _, _, _, _, permitT, permitS⟩ := frames.atPeer cert.split.original
  refine ⟨(mask_length ..).trans ((mask_length ..).symm.trans frames.targetLength),
    (mask_length ..).trans ((mask_length ..).symm.trans frames.sourceLength),
    (mask_visible t visible).trans cert.target, (mask_visible s visible).trans cert.source,
    cert.parentScript, cert.childScript, permitT, permitS, ?_, ?_⟩
  · intro k f other lookup
    obtain ⟨x, y, foundT, foundS, pair, pt, ps⟩ := frames.atPeer lookup
    have apart : k + 1 ≠ j + 1 := fun eq => other (Nat.succ.inj eq)
    exact ⟨x, y, (mask_clear_other plans t apart).trans foundT, (mask_clear_other plans s apart).trans foundS,
      pair, pt, ps⟩
  · refine ⟨a, b, (mask_clear_other plans t (Nat.zero_ne_add_one j)).trans mainT,
      (mask_clear_other plans s (Nat.zero_ne_add_one j)).trans mainS, ?_⟩
    rcases main with entry | ⟨phase, grammar⟩
    · exact .inl entry
    · exact .inr ⟨phase, fun eq => grammar (mainS.trans (congrArg some eq))⟩

theorem consume_count {plans : Plans} {j : Nat} {plan : Plan} (atPlan : plans[j]? = some (some plan)) :
    remaining (consume plans j) + 1 = remaining plans := by
  obtain ⟨bound, actual⟩ := List.getElem?_eq_some_iff.mp atPlan
  have member : some plan ∈ plans := actual ▸ List.getElem_mem (h := bound)
  have positive : 0 < plans.countP Option.isSome :=
    List.countP_pos_iff.mpr ⟨some plan, member, rfl⟩
  simp [remaining, consume, List.countP_set bound, actual]
  omega

theorem match_birth {m : Model} {fs : List Footprint} {plans : Plans} {t s t' : Pool} {j : Nat}
    {plan : Plan} {spawned : List Source.Expr}
    (policy : Policy m fs) (related : Related m fs plans t s) (atPlan : plans[j]? = some (some plan))
    (actual : Step m.targetProgram t (j + 1) spawned t') :
    spawned = [plan.childT] ∧ Policy m (splitFootprints fs j plan.parent plan.child) ∧
      ∃ s', Birth m.sourceProgram (j + 1) plan t s t' s' ∧
        Related m (splitFootprints fs j plan.parent plan.child) (consume plans j) t' s' := by
  have cert := related.atPending atPlan
  obtain ⟨rfl, rfl⟩ := fork_selected_inv cert.target actual
  let nextT : Thread := .inl (seq (.val [.poison]) plan.parentT)
  let nextS : Thread := .inl (seq (.val [.poison]) plan.parentS)
  let t' := replaceAndAppend t (j + 1) nextT t.state [plan.childT]
  let s' := replaceAndAppend s (j + 1) nextS s.state [plan.childS]
  have sourceStep : Step m.sourceProgram s (j + 1) [plan.childS] s' := fork_selected cert.source
  have pending := unmask_selected related atPlan
  have lenT : t.threads.length = plans.length + 1 := by
    rw [← mask_length (plans.set j none) t, pending.targetLength, related.length]
  have lenS : s.threads.length = plans.length + 1 := by
    rw [← mask_length (plans.set j none) s, pending.sourceLength, related.length]
  have maskT := mask_append_child lenT j nextT plan.childT
  have maskS := mask_append_child lenS j nextS plan.childS
  have shadow : Step m.targetProgram (mask (plans.set j none) t) (j + 1) [plan.childT]
      (mask (consume plans j) t') := maskT.symm ▸ fork_selected pending.forkT
  obtain ⟨_, newPolicy, sourceShadow, matched, endpoint⟩ := match_peer_fork policy cert.split pending shadow
  have shadowEq : sourceShadow = mask (consume plans j) s' :=
    (fork_selected_inv pending.forkS matched.sourceStep).2.trans maskS.symm
  rw [shadowEq] at matched endpoint
  have oldLookups (k : Nat) (old : k < t.threads.length) (apart : k ≠ j + 1) :
      t'.threads[k]? = t.threads[k]? ∧ s'.threads[k]? = s.threads[k]? := by
    have oldS : k < s.threads.length := (lenT.trans lenS.symm) ▸ old
    exact ⟨Fair.steps_other (.cons actual .refl) old (by simpa using apart),
      Fair.steps_other (.cons sourceStep .refl) oldS (by simpa using apart)⟩
  have childVisible : pendingAt (consume plans j) t.threads.length = none := by
    rw [lenT]
    simp [pendingAt, consume_child]
  have childSlots : t'.threads[t.threads.length]? = some (asThread plan.childT) ∧
      s'.threads[t.threads.length]? = some (asThread plan.childS) := by
    simpa only [mask_length, mask_visible _ childVisible] using matched.childSlots
  have birth : Birth m.sourceProgram (j + 1) plan t s t' s' :=
    ⟨sourceStep, ⟨rfl, rfl⟩, by simpa only [mask_length] using matched.lengths, childSlots, oldLookups⟩
  refine ⟨rfl, newPolicy, s', birth, ⟨by simp [consume, splitFootprints, related.length], endpoint, ?_⟩⟩
  intro k other lookup
  obtain ⟨apart, previous⟩ := consume_pending_other lookup
  have original := related.atPending previous
  have bound := (List.getElem?_eq_some_iff.mp original.split.original).1
  have kept := oldLookups (k + 1) (by rw [lenT, related.length]; omega) (fun eq => apart (Nat.succ.inj eq))
  have atNew : (splitFootprints fs j plan.parent plan.child)[k]? = some (other.parent ++ other.child) := by
    rw [splitFootprints, List.getElem?_append_left (by simpa using bound), List.getElem?_set_ne apart.symm]
    exact original.split.original
  exact ⟨⟨atNew, original.split.separate⟩, kept.1.trans original.target, kept.2.trans original.source,
    original.parentScript, original.childScript⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family
