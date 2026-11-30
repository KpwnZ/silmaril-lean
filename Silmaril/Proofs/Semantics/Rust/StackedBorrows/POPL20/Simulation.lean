module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Simulation.Defs
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Lifecycle.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.ThreadStep.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20

open Silmaril.Semantics.Rust.StackedBorrows.POPL20

private theorem neverStuck_after {fs : FunctionEnv} {src src' : ThreadConfig}
    (steps : ThreadStep.RTC fs src src') (safe : NeverStuck fs src) :
    NeverStuck fs src' :=
  fun next rest => safe next (steps.trans rest)

private theorem not_stuck {ft : FunctionEnv} {tgt : ThreadConfig}
    (available : Terminal tgt ∨ Reducible ft tgt) (dead : Stuck ft tgt) : False :=
  available.elim dead.1 dead.2

private theorem matchSteps {fs ft : FunctionEnv} {idx : Nat} {src tgt stop : ThreadConfig}
    (sim : GlobalSim fs ft idx src tgt) (srcWf : src.2.Wf) (tgtWf : tgt.2.Wf)
    (safe : NeverStuck fs src) (steps : ThreadStep.RTC ft tgt stop) :
    ∃ idx' src', ThreadStep.RTC fs src src' ∧ GlobalSim fs ft idx' src' stop := by
  induction steps with
  | refl => exact ⟨idx, src, .refl, sim⟩
  | tail steps step ih =>
    obtain ⟨_, middle, path, sim'⟩ := ih
    cases sim' with
    | intro clauses =>
      obtain ⟨idx', src', advance, next⟩ :=
        (clauses (neverStuck_after path safe) (path.preserves_state_wf srcWf)
          (ThreadStep.RTC.preserves_state_wf steps tgtWf)).2.2 _ step
      rcases advance with nonempty | ⟨_, rfl⟩
      · exact ⟨idx', src', path.trans nonempty.to_reflTransGen, next⟩
      · exact ⟨idx', middle, path, next⟩

private theorem unrollInfinite {ft : FunctionEnv} {tgt : ThreadConfig}
    (behavior : Behaves ft tgt .infinite) :
    Stuck ft tgt ∨ ∃ next, ThreadStep ft tgt next ∧ Behaves ft next .infinite := by
  cases behavior with
  | stuck path dead =>
    rcases path.cases_head with rfl | ⟨next, step, rest⟩
    · exact .inl dead
    · exact .inr ⟨next, step, .stuck ft rest dead⟩
  | silent path step rest =>
    rcases path.cases_head with rfl | ⟨next, first, tail⟩
    · exact .inr ⟨_, step, rest⟩
    · exact .inr ⟨next, first, .silent ft tail step rest⟩

-- Between nonempty source segments, every target step strictly decreases the index.
private theorem matchInfinite {fs ft : FunctionEnv} {idx : Nat} {src tgt : ThreadConfig}
    (sim : GlobalSim fs ft idx src tgt) (srcWf : src.2.Wf) (tgtWf : tgt.2.Wf)
    (safe : NeverStuck fs src) (behavior : Behaves ft tgt .infinite) :
    ∃ idx' src' tgt', ThreadStep.TC fs src src' ∧
      GlobalSim fs ft idx' src' tgt' ∧ tgt'.2.Wf ∧ Behaves ft tgt' .infinite := by
  induction idx using Nat.strongRecOn generalizing tgt with
  | ind idx ih =>
    cases sim with
    | intro clauses =>
      have base := clauses safe srcWf tgtWf
      rcases unrollInfinite behavior with dead | ⟨tgt', step, rest⟩
      · exact (not_stuck base.1 dead).elim
      obtain ⟨idx', src', advance, next⟩ := base.2.2 _ step
      rcases advance with nonempty | ⟨decrease, rfl⟩
      · exact ⟨idx', src', tgt', nonempty, next, step.preserves_state_wf tgtWf, rest⟩
      · exact ih idx' decrease next (step.preserves_state_wf tgtWf) rest

private theorem returnAfterSteps {fs ft : FunctionEnv} {idx : Nat} {src tgt : ThreadConfig}
    (sim : GlobalSim fs ft idx src tgt) (srcWf : src.2.Wf) (tgtWf : tgt.2.Wf)
    (safe : NeverStuck fs src) {result : Result} (behavior : Behaves ft tgt (.returned result)) :
    ∃ stop, ThreadStep.RTC fs src stop ∧ Returns stop result := by
  have terminalOrStuck :
      ∃ stop, ThreadStep.RTC ft tgt stop ∧ (Stuck ft stop ∨ Returns stop result) := by
    cases behavior with
    | stuck path dead => exact ⟨_, path, .inl dead⟩
    | returned path ret => exact ⟨_, path, .inr ret⟩
  obtain ⟨stop, steps, last⟩ := terminalOrStuck
  obtain ⟨_, _, path, sim'⟩ := matchSteps sim srcWf tgtWf safe steps
  cases sim' with
  | intro clauses =>
    have base := clauses (neverStuck_after path safe) (path.preserves_state_wf srcWf)
      (steps.preserves_state_wf tgtWf)
    rcases last with dead | ret
    · exact (not_stuck base.1 dead).elim
    obtain ⟨src', finish, _, sameResult⟩ := base.2.1 ⟨result, ret⟩
    exact ⟨src', path.trans finish, sameResult result ret⟩

theorem adequacyNeverStuck {fs ft : FunctionEnv} {idx : Nat} {src tgt : ThreadConfig}
    (sim : GlobalSim fs ft idx src tgt) (srcWf : src.2.Wf) (tgtWf : tgt.2.Wf)
    (safe : NeverStuck fs src) {obs : Observation} (behavior : Behaves ft tgt obs) :
    Behaves fs src obs := by
  refine Behaves.coinduct fs
    (fun src obs => ∃ idx tgt, GlobalSim fs ft idx src tgt ∧ src.2.Wf ∧ tgt.2.Wf ∧
      NeverStuck fs src ∧ Behaves ft tgt obs)
    ?_ src obs ⟨idx, tgt, sim, srcWf, tgtWf, safe, behavior⟩
  rintro src obs ⟨idx, tgt, sim, srcWf, tgtWf, safe, behavior⟩
  cases obs with
  | returned result =>
    obtain ⟨stop, steps, ret⟩ := returnAfterSteps sim srcWf tgtWf safe behavior
    exact .inr (.inl ⟨stop, result, steps, ret, rfl⟩)
  | infinite =>
    obtain ⟨idx', src', tgt', nonempty, next, tgtWf', rest⟩ := matchInfinite sim srcWf tgtWf safe behavior
    obtain ⟨stop, steps, step⟩ := Relation.TransGen.tail'_iff.mp nonempty
    exact .inr (.inr ⟨stop, src', steps, step,
      ⟨idx', tgt', next, nonempty.preserves_state_wf srcWf, tgtWf',
        neverStuck_after nonempty.to_reflTransGen safe, rest⟩, rfl⟩)

theorem stuckDecidable_of_excludedMiddle (em : ∀ p : Prop, p ∨ ¬ p) (fs : FunctionEnv) :
    StuckDecidable fs := by
  intro start
  rcases em (∃ stop, ThreadStep.RTC fs start stop ∧ Stuck fs stop) with stuck | noStuck
  · exact .inr stuck
  refine .inl fun stop steps => ?_
  rcases em (Terminal stop) with term | noTerm
  · exact .inl term
  rcases em (Reducible fs stop) with red | noRed
  · exact .inr red
  exact (noStuck ⟨stop, steps, noTerm, noRed⟩).elim

theorem adequacyClassical {fs ft : FunctionEnv} {idx : Nat} {src tgt : ThreadConfig}
    (decideStuck : StuckDecidable fs) (sim : GlobalSim fs ft idx src tgt)
    (srcWf : src.2.Wf) (tgtWf : tgt.2.Wf) {obs : Observation}
    (behavior : Behaves ft tgt obs) : Behaves fs src obs := by
  rcases decideStuck src with safe | ⟨_, steps, dead⟩
  · exact adequacyNeverStuck sim srcWf tgtWf safe behavior
  · exact .stuck fs steps dead

theorem behavesProgram_of_globalSim {fs ft : FunctionEnv} {idx : Nat}
    (sim : GlobalSim fs ft idx ThreadConfig.initial ThreadConfig.initial)
    {obs : Observation} (behavior : BehavesProgram ft obs) : BehavesProgram fs obs :=
  adequacyClassical (stuckDecidable_of_excludedMiddle Classical.em fs) sim
    State.initial_wf State.initial_wf behavior

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20
