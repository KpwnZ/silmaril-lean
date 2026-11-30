module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Frame

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry.Interleaved.FinitePools (Footprint Policy)
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family (Plans Plan Birth consume)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin
open PhaseScheduler (Model)
open OpenCall (seq)

theorem match_birthWith {tp sp : OpenCall.Program} {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {j : Nat} {plan : Plan} {spawned : List Source.Expr}
    (policy : Policy m fs) (related : Entry.Related m site fs plans t s) (atPlan : plans[j]? = some (some plan))
    (actual : Step tp t (j + 1) spawned t') :
    spawned = [plan.childT] ∧ Policy m (splitFootprints fs j plan.parent plan.child) ∧
      ∃ s', Birth sp (j + 1) plan t s t' s' ∧
        Entry.Related m site (splitFootprints fs j plan.parent plan.child) (consume plans j) t' s' := by
  have other : j ≠ site.peer := by
    intro eq
    rw [eq, related.loopOrdinary] at atPlan
    cases atPlan
  have apart : j + 1 ≠ site.peer + 1 := fun eq => other (Nat.succ.inj eq)
  have lengths := parked_family_lengths related.family
  have old : site.peer < fs.length := (List.getElem?_eq_some_iff.mp related.loopPlace).1
  have boundT : site.peer + 1 < t.threads.length := by omega
  have boundS : site.peer + 1 < s.threads.length := by omega
  have cert := related.family.atPending atPlan
  have foundT := (park_other site t apart).symm.trans cert.target
  have foundS := (park_other site s apart).symm.trans cert.source
  obtain ⟨rfl, rfl⟩ := fork_selected_inv foundT actual
  let nextT : Thread := .inl (seq (.val [.poison]) plan.parentT)
  let nextS : Thread := .inl (seq (.val [.poison]) plan.parentS)
  let t' := replaceAndAppend t (j + 1) nextT t.state [plan.childT]
  let s' := replaceAndAppend s (j + 1) nextS s.state [plan.childS]
  have sourceStep : Step sp s (j + 1) [plan.childS] s' := fork_selected foundS
  have parkedT := park_append site t apart boundT nextT plan.childT
  have parkedS := park_append site s apart boundS nextS plan.childS
  have projected : Step m.targetProgram (park site t) (j + 1) [plan.childT] (park site t') :=
    parkedT.symm ▸ fork_selected cert.target
  obtain ⟨_, policy', shadow, birth, after⟩ := Family.match_birth policy related.family atPlan projected
  have shadowEq : shadow = park site s' :=
    (fork_selected_inv cert.source birth.sourceStep).2.trans parkedS.symm
  rw [shadowEq] at birth after
  have keeps (k : Nat) (bound : k < t.threads.length) (different : k ≠ j + 1) :
      t'.threads[k]? = t.threads[k]? ∧ s'.threads[k]? = s.threads[k]? := by
    have sourceBound : k < s.threads.length := by omega
    exact ⟨Fair.steps_other (.cons actual .refl) bound (by simpa using different),
      Fair.steps_other (.cons sourceStep .refl) sourceBound (by simpa using different)⟩
  have childOther : t.threads.length ≠ site.peer + 1 := Nat.ne_of_gt boundT
  have childSlots : t'.threads[t.threads.length]? = some (asThread plan.childT) ∧
      s'.threads[t.threads.length]? = some (asThread plan.childS) := by
    simpa only [park_length, park_other _ _ childOther] using birth.childSlots
  have physical : Birth sp (j + 1) plan t s t' s' :=
    ⟨sourceStep, ⟨rfl, rfl⟩, by simpa only [park_length] using birth.lengths, childSlots, keeps⟩
  have keptLoop := keeps (site.peer + 1) boundT apart.symm
  refine ⟨rfl, policy', s', physical, ⟨after, ?_, ?_, ?_⟩⟩
  · rw [splitFootprints, List.getElem?_append_left (by simpa using old), List.getElem?_set_ne other]
    exact related.loopPlace
  · rw [Family.consume_other plans other.symm ((List.getElem?_eq_some_iff.mp related.loopOrdinary).1)]
    exact related.loopOrdinary
  · rw [keptLoop.1, keptLoop.2]
    exact related.loop

theorem match_birth {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {j : Nat} {plan : Plan} {spawned : List Source.Expr}
    (policy : Policy m fs) (related : Related m site fs plans t s) (atPlan : plans[j]? = some (some plan))
    (actual : Step m.targetProgram t (j + 1) spawned t') :
    spawned = [plan.childT] ∧ Policy m (splitFootprints fs j plan.parent plan.child) ∧
      ∃ s', Birth m.sourceProgram (j + 1) plan t s t' s' ∧
        Related m site (splitFootprints fs j plan.parent plan.child) (consume plans j) t' s' := by
  obtain ⟨spawn, policy', s', birth, after⟩ := match_birthWith (sp := m.sourceProgram) policy
    ⟨related.family, related.loopPlace, related.loopOrdinary, related.loop⟩ atPlan actual
  have bound := (List.getElem?_eq_some_iff.mp related.mainT).1
  have main := birth.oldLookups 0 bound (Nat.zero_ne_add_one j)
  exact ⟨spawn, policy', s', birth, ⟨after.family, after.loopPlace, after.loopOrdinary, after.loop,
    main.1.trans related.mainT, main.2.trans related.mainS, by
      rw [birth.states.1, birth.states.2]
      exact related.post⟩⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin
