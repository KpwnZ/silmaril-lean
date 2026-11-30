module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.FiniteFibers.Example.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.FiniteFibers.Thms
import Mathlib.Data.Fintype.EquivFin

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.FiniteFibers.Example

open BinaryFibers (Fiber)

theorem simulation_proof : RowSimulation original compact quotientRow where
  start := rfl
  label i := by fin_cases i <;> rfl
  branch i tag := by fin_cases i <;> cases tag <;> rfl

theorem cardinalities_proof :
    Fintype.card (Fiber quotientRow 0) = 3 ∧ Fintype.card (Fiber quotientRow 1) = 1 := by
  decide

theorem right_inverse_proof : Function.RightInverse representative quotientRow := by
  intro j
  fin_cases j <;> rfl

private theorem bound (j : Fin 2) : Fintype.card (Fiber quotientRow j) ≤ 2 + 1 := by
  fin_cases j <;> decide

private theorem missing_card : Fintype.card (Missing quotientRow 2) = 2 := by
  decide

private theorem missing_class (slot : Missing quotientRow 2) : slot.1 = 1 := by
  obtain ⟨j, i⟩ := slot
  fin_cases j
  · exact Fin.elim0 i
  · rfl

theorem uniform_proof : padded.UniformCopies compact (paddedMap quotientRow (P := 1) (fun _ => 1)) 2 := by
  let indices : Fin 2 ≃ Missing quotientRow 2 :=
    Fintype.equivOfCardEq ((Fintype.card_fin 2).trans missing_card.symm)
  have classes : (fun i => (indices i).1) = fun _ => 1 :=
    funext fun i => missing_class (indices i)
  simpa only [padded, classes] using
    (padded_uniform simulation_proof bound indices representative right_inverse_proof)

theorem reachable_proof (i : Fin 4) : original.Reachable i := by
  have r0 : original.Reachable 0 := .entry
  have r1 : original.Reachable 1 := .jump r0 (tag := false) rfl
  have r2 : original.Reachable 2 := .jump r1 (tag := false) rfl
  have r3 : original.Reachable 3 := .jump r2 (tag := true) rfl
  fin_cases i <;> assumption

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.FiniteFibers.Example
