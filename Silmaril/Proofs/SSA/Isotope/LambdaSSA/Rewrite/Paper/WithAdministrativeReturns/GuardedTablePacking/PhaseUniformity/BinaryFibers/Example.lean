module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.BinaryFibers.Example.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.BinaryFibers.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.BinaryFibers.Example

theorem simulation_proof : RowSimulation original compact quotientRow where
  start := rfl
  label i := by fin_cases i <;> rfl
  branch i tag := by fin_cases i <;> cases tag <;> rfl

theorem cardinalities_proof :
    Fintype.card (Fiber quotientRow 0) = 1 ∧
      Fintype.card (Fiber quotientRow 1) = 2 ∧ Fintype.card (Fiber quotientRow 2) = 2 := by
  decide

theorem bound_proof (j : Fin 3) : Fintype.card (Fiber quotientRow j) ≤ 2 := by
  fin_cases j <;> decide

theorem right_inverse_proof : Function.RightInverse representative quotientRow := by
  intro j
  fin_cases j <;> rfl

@[expose] def singletonIndex_proof : Fin 1 ≃ Singletons quotientRow where
  toFun := fun _ => ⟨0, cardinalities_proof.1⟩
  invFun := fun _ => 0
  left_inv j := (Fin.eq_zero j).symm
  right_inv := by
    rintro ⟨j, h⟩
    fin_cases j
    · rfl
    · exact False.elim ((by decide : Fintype.card (Fiber quotientRow 1) ≠ 1) h)
    · exact False.elim ((by decide : Fintype.card (Fiber quotientRow 2) ≠ 1) h)

theorem prefix_jump_proof :
    (paddedTable original compact singletonIndex_proof representative).branch 0 false = .goto 2 := by
  rfl

theorem reachable_proof (i : Fin 5) : original.Reachable i := by
  have r0 : original.Reachable 0 := .entry
  have r1 : original.Reachable 1 := .jump r0 (tag := false) rfl
  have r3 : original.Reachable 3 := .jump r1 (tag := false) rfl
  have r2 : original.Reachable 2 := .jump r3 (tag := false) rfl
  have r4 : original.Reachable 4 := .jump r2 (tag := false) rfl
  fin_cases i <;> assumption

theorem depend_proof {Q : Nat} (f : Fin 5 → Fin (Q + 1)) (agree : RowsAgree original f) :
    (f 1 = f 2 → f 3 = f 4) ∧ (f 3 = f 4 → f 1 = f 2) :=
  ⟨fun e => NLeaf.goto.inj (agree.branch 1 2 e false),
    fun e => (NLeaf.goto.inj (agree.branch 3 4 e false)).symm⟩

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.BinaryFibers.Example
