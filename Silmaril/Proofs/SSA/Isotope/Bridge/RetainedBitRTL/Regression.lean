module

import Silmaril.SSA.Isotope.Bridge.RetainedBitRTL.Thms

/-! Literal two-opcode graphs with a nonzero start and three Bit exits. -/

namespace Silmaril.Isotope.Bridge.RetainedBitRTL.Regression

open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check (Witness)
open Silmaril.Elgot.ITree (HasTrace hasTrace_vis_request)
open Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (bit)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll (encodeBit)

/-- Left replies cycle through both rows and write the payload into the
only register. Right replies take one of the ordered exits. -/
private def cycle (exit : Fin 3) : Graph 1 3 :=
  ⟨(Row.jump (.inl 1)).body,
   [(.inl 0, ⟨(), (Row.ask true (.inl 1) (.inr exit)).body⟩),
    (.inl 1, ⟨(), (Row.ask false (.inl 0) (.inr 0)).body⟩)]⟩

private def forwarded : Graph 2 3 :=
  ⟨(Row.jump (.inl 2)).body,
   [(.inl 0, ⟨(), (Row.ask true (.inl 1) (.inr 1)).body⟩),
    (.inl 1, ⟨(), (Row.ask false (.inl 0) (.inr 0)).body⟩),
    (.inl 2, ⟨(), (Row.jump (.inl 1)).body⟩)]⟩

private def admitted (exit : Fin 3) : TableRTL 1 3 := (admit? (cycle exit)).getD
  ⟨0, fun _ => .jump (.inr 0)⟩

example : (admit? (cycle 1)).isSome = true := by decide

example : compare? (cycle 1) forwarded = some true := by decide

example : compare? (cycle 1) (cycle 2) = some false := by decide

private theorem admitted_one : admit? (cycle 1) = some (admitted 1) := by
  -- The test below forces the executable validator; the result includes a
  -- function of positions, so we compare only the Option tag by computation.
  cases h : admit? (cycle 1) with
  | none => have found : (admit? (cycle 1)).isSome = true := by decide
            simp [h] at found
  | some t => simp [admitted, h]

private theorem admitted_two : admit? (cycle 2) = some (admitted 2) := by
  cases h : admit? (cycle 2) with
  | none => have found : (admit? (cycle 2)).isSome = true := by decide
            simp [h] at found
  | some t => simp [admitted, h]

private def found : Option (Witness 3) := (admitted 1).counterexample (admitted 2)

example : (found.map fun w => (w.word.toList.length, w.observation)) = some (4, .returned 1 false) := by
  decide

example : ∃ w : Witness 3, found = some w ∧
    HasTrace (run (cycle 1) w.input) (trace w.word w.observation.outcome) ∧
    ¬ HasTrace (run (cycle 2) w.input) (trace w.word w.observation.outcome) := by
  cases h : found with
  | none => have present : found.isSome = true := by decide
            simp [h] at present
  | some w => exact ⟨w, rfl, counterexample_trace admitted_one admitted_two h⟩

private def compiled : Outline.Compiled 3 :=
  Outline.compile (admitted 1).lower (admitted 1).lower.start

-- Inspect the physical request reached after the false-tag reply writes true.
private def seed : Fin compiled.count := ⟨1, by decide⟩
private def next : Fin compiled.count := ⟨2, by decide⟩

private theorem pending_after_write : HasTrace (run (cycle 1) false)
    (.exchange (.ask (false,false)) (false,true) (.request (.ask (true,true)))) := by
  rw [run_eq_lower admitted_one, Source.runAt_eq_compiled, runRegion_eq_run]
  change HasTrace (WeakTree.run compiled.table (compiled.select false)) _
  have start : compiled.select false = .jump seed.succ := rfl
  rw [start, run_request]
  have query : (compiled.table.opcode seed, compiled.table.query seed) = (false, false) := by decide
  rw [query, Silmaril.Elgot.ITree.hasTrace_vis_exchange_iff]
  have jump : compiled.table.reply seed false true = .jump next.succ := rfl
  rw [jump, run_request]
  have changed : (compiled.table.opcode next, compiled.table.query next) = (true, true) := by decide
  rw [changed]
  exact hasTrace_vis_request _ _

end Silmaril.Isotope.Bridge.RetainedBitRTL.Regression
