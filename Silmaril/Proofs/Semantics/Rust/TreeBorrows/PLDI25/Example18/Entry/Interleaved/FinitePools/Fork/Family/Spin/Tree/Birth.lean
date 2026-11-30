module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Append
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Discard
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Plans

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry.Interleaved.FinitePools (Footprint Policy PeerRelated)
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin (Site)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry (installed)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree
open PhaseScheduler (Model)
open OpenCall (seq)

private theorem parent_pair {m : Model} {plan : Plan} (cert : plan.Certified m.scalarRel) :
    PeerRelated m.scalarRel plan.shallow.parent
      (if plan.parentNext.isSome then .inr (.val []) else .inl (Plan.discard plan.shallow.parentT))
      (if plan.parentNext.isSome then .inr (.val []) else .inl (Plan.discard plan.shallow.parentS)) := by
  cases plan <;> first | exact .bind cert.1 | exact .done

private theorem child_pair {m : Model} {plan : Plan} (cert : plan.Certified m.scalarRel) :
    PeerRelated m.scalarRel plan.shallow.child
      (asThread (if plan.next.isSome then .val [] else plan.shallow.childT))
      (asThread (if plan.next.isSome then .val [] else plan.shallow.childS)) := by
  cases plan <;> first
    | exact .done
    | have script := cert.2.2
      cases script with
      | done => exact .done
      | write member values tail => exact .write member values tail

theorem parent_certificate {r : OpenCall.ScalarRel} {fs : List Footprint} {j : Nat} {plan parent : Plan}
    {t s : Pool} (cert : plan.Certified r) (next : plan.parentNext = some parent)
    (footprint : fs[j]? = some plan.shallow.parent)
    (target : t.threads[j + 1]? = some (.inl (Plan.discard plan.shallow.parentT)))
    (source : s.threads[j + 1]? = some (.inl (Plan.discard plan.shallow.parentS))) :
    Pending r fs j parent t s := by
  cases plan <;> simp [Plan.parentNext] at next
  all_goals subst parent; exact ⟨cert.1, footprint, .inr ⟨target, source⟩⟩

theorem child_certificate {r : OpenCall.ScalarRel} {program : OpenCall.Program} {fs : List Footprint}
    {j : Nat} {plan child : Plan} {t s t' s' : Pool}
    (cert : plan.Certified r) (next : plan.next = some child)
    (length : t.threads.length = fs.length + 1)
    (birth : Family.Birth program (j + 1) plan.shallow t s t' s') :
    Pending r (splitFootprints fs j plan.shallow.parent plan.shallow.child) fs.length child t' s' := by
  have shape : child.Certified r ∧ plan.shallow.child = child.shallow.parent ++ child.shallow.child ∧
      plan.shallow.childT = child.target ∧ plan.shallow.childS = child.source := by
    cases plan <;> simp [Plan.next] at next
    all_goals subst child; exact ⟨cert.2.2, rfl, rfl, rfl⟩
  have footprint : (splitFootprints fs j plan.shallow.parent plan.shallow.child)[fs.length]? =
      some plan.shallow.child := by
    rw [splitFootprints, List.getElem?_append_right (by simp)]
    simp
  obtain ⟨childCode, childFootprint, exprT, exprS⟩ := shape
  refine ⟨childCode, footprint.trans (congrArg some childFootprint), .inl ?_⟩
  have ⟨foundT, foundS⟩ := birth.childSlots
  rw [length, exprT] at foundT
  rw [length, exprS] at foundS
  exact ⟨foundT, foundS⟩

theorem match_ready_birth {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {j : Nat} {plan : Plan} {spawned : List Source.Expr}
    (policy : Policy m fs) (rel : Related m site fs plans t s) (atPlan : plans[j]? = some (some plan))
    (readyT : t.threads[j + 1]? = some (.inl plan.target))
    (readyS : s.threads[j + 1]? = some (.inl plan.source))
    (actual : Step (installed m site).targetProgram t (j + 1) spawned t') :
    spawned = [plan.shallow.childT] ∧ Policy m (splitFootprints fs j plan.shallow.parent plan.shallow.child) ∧
      ∃ s', Family.Birth (installed m site).sourceProgram (j + 1) plan.shallow t s t' s' ∧
        Related m site (splitFootprints fs j plan.shallow.parent plan.shallow.child) (consume plans j plan) t' s' ∧
        remaining (consume plans j plan) + 1 = remaining plans := by
  have cert := rel.atPending atPlan
  have notLoop : j ≠ site.peer := by
    intro eq
    rw [eq, rel.loopOrdinary] at atPlan
    cases atPlan
  have loopIndex : j + 1 ≠ site.peer + 1 := fun eq => notLoop (Nat.succ.inj eq)
  have length := frames_length rel
  have loopBound := (List.getElem?_eq_some_iff.mp rel.loopPlace).1
  obtain ⟨rfl, rfl⟩ := fork_selected_inv readyT actual
  let nextT : Thread := .inl (seq (.val [.poison]) plan.shallow.parentT)
  let nextS : Thread := .inl (seq (.val [.poison]) plan.shallow.parentS)
  let t' := replaceAndAppend t (j + 1) nextT t.state [plan.shallow.childT]
  let s' := replaceAndAppend s (j + 1) nextS s.state [plan.shallow.childS]
  have source : Step (installed m site).sourceProgram s (j + 1) [plan.shallow.childS] s' :=
    fork_selected readyS
  have split : Split fs j plan.shallow.parent plan.shallow.child :=
    ⟨cert.footprint, by
      intro p q pMem qMem
      have static := cert.certified
      cases plan <;> exact static.2.1 pMem qMem⟩
  have oldLookups (k : Nat) (old : k < t.threads.length) (other : k ≠ j + 1) :
      t'.threads[k]? = t.threads[k]? ∧ s'.threads[k]? = s.threads[k]? :=
    ⟨Fair.steps_other (.cons actual .refl) old (by simpa using other),
      Fair.steps_other (.cons source .refl) (by omega) (by simpa using other)⟩
  have lengthEq := length.1.trans length.2.symm
  have birth : Family.Birth (installed m site).sourceProgram (j + 1) plan.shallow t s t' s' :=
    ⟨source, ⟨rfl, rfl⟩, ⟨append_length .., append_length ..⟩,
      ⟨append_child .., lengthEq.symm ▸ append_child s (j + 1) nextS plan.shallow.childS⟩, oldLookups⟩
  have frame := frame_append rel.framed split (parent_pair cert.certified) (child_pair cert.certified)
  have viewT := view_append site plans plan t j nextT plan.shallow.childT
    (by rw [length.1, rel.length]) (by omega) loopIndex
  have viewS := view_append site plans plan s j nextS plan.shallow.childS
    (by rw [length.2, rel.length]) (by omega) loopIndex
  change Example18.Entry.Interleaved.FinitePools.Aliases.Related m _
    (replaceAndAppend (view site plans t) (j + 1)
      (if plan.parentNext.isSome then .inr (.val []) else nextT) t.state
      [if plan.next.isSome then .val [] else plan.shallow.childT])
    (replaceAndAppend (view site plans s) (j + 1)
      (if plan.parentNext.isSome then .inr (.val []) else nextS) s.state
      [if plan.next.isSome then .val [] else plan.shallow.childS]) at frame
  rw [← viewT, ← viewS] at frame
  refine ⟨rfl, split_policy policy split, s', birth, ⟨?_, frame, ?_, ?_, ?_, ?_⟩, consume_births atPlan⟩
  · simp [consume_length, splitFootprints, rel.length]
  · rw [splitFootprints, List.getElem?_append_left (by simpa using loopBound), List.getElem?_set_ne notLoop]
    exact rel.loopPlace
  · rw [consume_other _ (by rw [rel.length]; exact loopBound) notLoop.symm]
    exact rel.loopOrdinary
  · have kept := oldLookups (site.peer + 1) (by omega) loopIndex.symm
    rw [kept.1, kept.2]
    exact rel.loop
  · intro k other found
    have bound := (List.getElem?_eq_some_iff.mp found).1
    rw [consume_length] at bound
    by_cases newborn : k = plans.length
    · subst k
      rw [consume_child] at found
      rw [rel.length]
      exact child_certificate cert.certified (Option.some.inj found) length.1 birth
    · have old : k < plans.length := by omega
      by_cases selected : k = j
      · subst k
        rw [consume_parent _ old] at found
        have footprint : (splitFootprints fs j plan.shallow.parent plan.shallow.child)[j]? =
            some plan.shallow.parent := by
          have within : j < fs.length := by rwa [rel.length] at old
          rw [splitFootprints, List.getElem?_append_left (by simpa using within), List.getElem?_set_self within]
        exact parent_certificate cert.certified (Option.some.inj found) footprint
          (append_parent nextT plan.shallow.childT (List.getElem?_eq_some_iff.mp readyT).1)
          (append_parent nextS plan.shallow.childS (List.getElem?_eq_some_iff.mp readyS).1)
      · have previous := (consume_other plan old selected).symm.trans found
        have oldCert := rel.atPending previous
        have kept := oldLookups (k + 1) (by rw [rel.length] at old; omega)
          (fun eq => selected (Nat.succ.inj eq))
        refine ⟨oldCert.certified, ?_, ?_⟩
        · rw [splitFootprints, List.getElem?_append_left (by simpa [rel.length] using old),
            List.getElem?_set_ne (Ne.symm selected)]
          exact oldCert.footprint
        · rw [kept.1, kept.2]
          exact oldCert.code

theorem match_birth {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {j : Nat} {plan : Plan} {spawned : List Source.Expr}
    (policy : Policy m fs) (rel : Related m site fs plans t s) (atPlan : plans[j]? = some (some plan))
    (actual : Step (installed m site).targetProgram t (j + 1) spawned t')
    (nonempty : spawned ≠ []) :
    spawned = [plan.shallow.childT] ∧ Policy m (splitFootprints fs j plan.shallow.parent plan.shallow.child) ∧
      ∃ s', Family.Birth (installed m site).sourceProgram (j + 1) plan.shallow t s t' s' ∧
        Related m site (splitFootprints fs j plan.shallow.parent plan.shallow.child) (consume plans j plan) t' s' ∧
        remaining (consume plans j plan) + 1 = remaining plans := by
  rcases (rel.atPending atPlan).code with ⟨tookT, tookS⟩ | ⟨discardT, _⟩
  · exact match_ready_birth policy rel atPlan tookT tookS actual
  · exact (nonempty (discard_selected_inv discardT actual).1).elim

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree
