module

public import Silmaril.SSA.SeaOfNodes.GCM.Execution.Denotation.Defs
import Silmaril.Semantics.Elgot.Thms

public section

namespace Silmaril.SSA.SeaOfNodes.GCM.Execution.DenotationProofs

open Silmaril.Elgot.Part (Runs mem_run_iff)
open Silmaril.MLIR.Arith (Env Width)
open Silmaril.MLIR.CF (Cfg Frame)
open Silmaril.MLIR.Pure (Eval OpSignature)

variable {Op : OpSignature} {Label : List Width → Type} {Input Result : List Width}
variable {cfg : Cfg Op Label Input Result} {evalOp : Eval Op} {input : Env Input}
variable {current : Option (Frame Label)} {result : Env Result}

private theorem prefix_of_runs (run : Runs (iterationBody cfg evalOp input) current result) :
    ∃ fuel, (runPrefixFrom cfg evalOp input fuel current).result = some result := by
  induction run with
  | @done start returned step =>
    cases stepEq : evalAt cfg evalOp input start with
    | inl frame => simp [iterationBody, stepEq] at step
    | inr value =>
      have equal : returned = value := by simpa [iterationBody, stepEq] using step
      exact ⟨1, by simp [runPrefixFrom, stepEq, equal]⟩
  | @more start next returned step _ ih =>
    cases stepEq : evalAt cfg evalOp input start with
    | inl frame =>
      have equal : next = some frame := by simpa [iterationBody, stepEq] using step
      obtain ⟨fuel, found⟩ := ih
      exact ⟨fuel + 1, by simpa [runPrefixFrom, stepEq, equal] using found⟩
    | inr value => simp [iterationBody, stepEq] at step

private theorem runs_of_prefix (fuel : Nat)
    (found : (runPrefixFrom cfg evalOp input fuel current).result = some result) :
    Runs (iterationBody cfg evalOp input) current result := by
  induction fuel generalizing current with
  | zero => cases found
  | succ fuel ih =>
    cases step : evalAt cfg evalOp input current with
    | inl next =>
      exact .more (a' := some next) (by simp [iterationBody, step])
        (ih (by simpa [runPrefixFrom, step] using found))
    | inr returned =>
      have equal : returned = result := by simpa [runPrefixFrom, step] using found
      subst returned
      exact .done (by simp [iterationBody, step])

theorem mem_denoteFrom_iff_prefix :
    result ∈ denoteFrom cfg evalOp input current ↔
      ∃ fuel, (runPrefixFrom cfg evalOp input fuel current).result = some result := by
  rw [denoteFrom, mem_run_iff]
  exact ⟨prefix_of_runs, fun ⟨fuel, found⟩ => runs_of_prefix fuel found⟩

theorem denoteFrom_eq_none_iff :
    denoteFrom cfg evalOp input current = Part.none ↔
      ∀ fuel, (runPrefixFrom cfg evalOp input fuel current).result = none := by
  rw [Part.eq_none_iff]
  constructor
  · intro absent fuel
    cases found : (runPrefixFrom cfg evalOp input fuel current).result with
    | none => rfl
    | some result => exact (absent result (mem_denoteFrom_iff_prefix.mpr ⟨fuel, found⟩)).elim
  · rintro exhausted result member
    obtain ⟨fuel, found⟩ := mem_denoteFrom_iff_prefix.mp member
    rw [exhausted fuel] at found
    cases found

theorem all_prefixes_exhausted_iff :
    (∀ fuel, (runPrefixFrom cfg evalOp input fuel current).result = none) ↔
      ∃ frames : Nat → Option (Frame Label), frames 0 = current ∧
        ∀ n, ∃ next, evalAt cfg evalOp input (frames n) = .inl next ∧ frames (n + 1) = some next := by
  constructor
  · intro exhausted
    let advance : Option (Frame Label) → Option (Frame Label) := fun frame =>
      match evalAt cfg evalOp input frame with
      | .inl next => some next
      | .inr _ => none
    let frames : Nat → Option (Frame Label) := Nat.rec current (fun _ frame => advance frame)
    have step {frame : Option (Frame Label)}
        (absent : ∀ fuel, (runPrefixFrom cfg evalOp input fuel frame).result = none) :
        ∃ next, evalAt cfg evalOp input frame = .inl next ∧
          ∀ fuel, (runPrefixFrom cfg evalOp input fuel (some next)).result = none := by
      cases transfer : evalAt cfg evalOp input frame with
      | inl next =>
        exact ⟨next, rfl, fun fuel => by simpa [runPrefixFrom, transfer] using absent (fuel + 1)⟩
      | inr result => simpa [runPrefixFrom, transfer] using absent 1
    have absent (n : Nat) : ∀ fuel, (runPrefixFrom cfg evalOp input fuel (frames n)).result = none := by
      induction n with
      | zero => exact exhausted
      | succ n ih =>
        obtain ⟨next, transfer, later⟩ := step ih
        simpa [frames, advance, transfer] using later
    refine ⟨frames, rfl, fun n => ?_⟩
    obtain ⟨next, transfer, _⟩ := step (absent n)
    exact ⟨next, transfer, by simp [frames, advance, transfer]⟩
  · rintro ⟨frames, rfl, continues⟩ fuel
    suffices ∀ n, (runPrefixFrom cfg evalOp input fuel (frames n)).result = none from this 0
    induction fuel with
    | zero => intro; rfl
    | succ fuel ih =>
      intro n
      obtain ⟨next, transfer, frame⟩ := continues n
      simpa [runPrefixFrom, transfer, frame] using ih (n + 1)

end Silmaril.SSA.SeaOfNodes.GCM.Execution.DenotationProofs
