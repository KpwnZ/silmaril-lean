module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Mask

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry
open Example18.Entry.Interleaved (SourceGrammar transport_suffix)
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family
open PhaseScheduler (Model RelatedPrograms)
open PhaseScheduler.Peer.Adapter (Observes physicalRank)
open Concurrent (PoolStep PoolSteps PoolSafe)

private theorem ordinary_mask_edge {program : OpenCall.Program} {plans : Plans} {p q : Pool} {i : Nat}
    (visible : pendingAt plans i = none) (edge : PoolStep (Scheduled.Step program) p i q) :
    PoolStep (Scheduled.Step program) (mask plans p) i (mask plans q) := by
  cases edge with
  | run found step =>
    rw [← mask_replace p visible]
    exact .run ((mask_visible p visible).trans found) step

/-- Replay all ordinary steps of the masked view. Each queried index had
an ordinary thread in the real source pool throughout that step. -/
private theorem replay {program : OpenCall.Program} {plans : Plans} {p q : Pool} {schedule : List Nat}
    (run : PoolSteps (Scheduled.Step program) (mask plans p) schedule q) :
    ∃ last, Finite.Steps program p schedule last ∧ q = mask plans last ∧
      ∀ i ∈ schedule, pendingAt plans i = none := by
  induction schedule generalizing p q with
  | nil =>
    cases run
    exact ⟨p, .refl, rfl, by simp⟩
  | cons i rest ih =>
    cases run with
    | cons edge tail =>
      cases edge with
      | @run e next state found step =>
        have visible := visible_of_running found
        rw [mask_replace _ visible] at tail
        obtain ⟨last, run', endpoint, ordinary⟩ := ih tail
        have atReal := (mask_visible p visible).symm.trans found
        refine ⟨last, .cons (empty_step_iff.mpr (.run atReal step)) run', endpoint, ?_⟩
        intro k member
        rcases List.mem_cons.mp member with rfl | later
        · exact visible
        · exact ordinary k later

private theorem masked_safe {m : Model} {plans : Plans} {s : Pool} (programs : RelatedPrograms m)
    (safe : Finite.Safe m.sourceProgram s) (grammar : SourceGrammar m (mask plans s)) :
    PoolSafe (Scheduled.Step m.sourceProgram) (mask plans s) := by
  intro _ _ run i e found
  have admitted := (transport_suffix programs grammar run).2 found
  obtain ⟨last, actual, rfl, _⟩ := replay run
  have atReal := (mask_visible last (visible_of_running found)).symm.trans found
  obtain ⟨spawn, next, edge⟩ := safe actual atReal
  have empty := Finite.empty_of_grammar atReal admitted edge
  subst spawn
  cases empty_step_iff.mp edge with
  | run found' step =>
    cases Option.some.inj (atReal.symm.trans found')
    exact ⟨_, _, step⟩

theorem ordinary_step {m : Model} {fs : List Footprint} {plans : Plans} {t s t' : Pool} {i : Nat}
    {spawned : List Source.Expr} (programs : RelatedPrograms m) (policy : Policy m fs)
    (related : Related m fs plans t s) (safe : Finite.Safe m.sourceProgram s)
    (visible : pendingAt plans i = none) (actual : Step m.targetProgram t i spawned t') :
    spawned = [] ∧ t'.threads.length = t.threads.length ∧
    ∃ n s', Finite.Steps m.sourceProgram s (List.replicate n i) s' ∧
      Related m fs plans t' s' ∧ (n = 0 → physicalRank t' i < physicalRank t i) := by
  obtain ⟨_, found⟩ := Finite.selected_lookup actual
  have ready := Aliases.progress_of_grammar programs related.framed (masked_safe programs safe)
    ((mask_visible t visible).trans found)
  have empty := Finite.empty_of_ready found ready actual
  subst spawned
  have edge := empty_step_iff.mp actual
  obtain ⟨n, shadow, run, framed', _, rank⟩ := Aliases.match_step_of_grammar programs policy related.framed
    (masked_safe programs safe) (ordinary_mask_edge visible edge)
  obtain ⟨s', actualS, rfl, allVisible⟩ := replay run
  have sameLength : t'.threads.length = t.threads.length := by
    cases edge
    exact List.length_set
  refine ⟨rfl, sameLength, n, s', actualS, ⟨related.length, framed', ?_⟩, ?_⟩
  · intro j plan atPlan
    have cert := related.atPending atPlan
    have marked := at_pending_iff.mpr atPlan
    have skipped : j + 1 ≠ i := by
      intro eq
      rw [eq, visible] at marked
      cases marked
    have omitted : j + 1 ∉ List.replicate n i := by
      intro mem
      rw [allVisible _ mem] at marked
      cases marked
    have keepT := Fair.steps_other (.cons actual .refl)
      (List.getElem?_eq_some_iff.mp cert.target).1 (by simpa using skipped)
    have keepS := Fair.steps_other actualS (List.getElem?_eq_some_iff.mp cert.source).1 omitted
    exact ⟨cert.split, keepT.trans cert.target, keepS.trans cert.source, cert.parentScript, cert.childScript⟩
  · simpa only [physicalRank, mask_visible _ visible] using rank

theorem progress {m : Model} {fs : List Footprint} {plans : Plans} {t s : Pool} {i : Nat} {e : Source.Expr}
    (programs : RelatedPrograms m) (related : Related m fs plans t s) (safe : Finite.Safe m.sourceProgram s)
    (found : t.threads[i]? = some (.inl e)) : ∃ spawned next, Step m.targetProgram t i spawned next := by
  cases visible : pendingAt plans i with
  | none =>
    obtain ⟨_, _, ready⟩ := Aliases.progress_of_grammar programs related.framed (masked_safe programs safe)
      ((mask_visible t visible).trans found)
    exact ⟨[], _, empty_step_iff.mpr (.run found ready)⟩
  | some plan =>
    cases i with
    | zero => cases visible
    | succ j =>
      have cert := related.atPending (at_pending_iff.mp visible)
      exact ⟨_, _, fork_selected cert.target⟩

theorem returns {m : Model} {fs : List Footprint} {plans : Plans} {t s : Pool} {i : Nat} {v : Source.Result}
    (programs : RelatedPrograms m) (related : Related m fs plans t s)
    (found : t.threads[i]? = some (.inr v)) :
    ∃ w, s.threads[i]? = some (.inr w) ∧ Observes m i t v s w := by
  have visible : pendingAt plans i = none := by
    cases marked : pendingAt plans i with
    | none => rfl
    | some plan =>
      cases i with
      | zero => cases marked
      | succ j =>
        have cert := related.atPending (at_pending_iff.mp marked)
        have same := cert.target
        rw [found] at same
        cases same
  obtain ⟨w, source, obs⟩ := Aliases.returns programs related.framed ((mask_visible t visible).trans found)
  exact ⟨w, (mask_visible s visible).symm.trans source, obs⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family
