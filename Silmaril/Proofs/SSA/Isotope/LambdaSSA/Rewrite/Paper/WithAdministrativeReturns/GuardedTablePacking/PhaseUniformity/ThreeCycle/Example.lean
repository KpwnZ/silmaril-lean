module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ThreeCycle.Example.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.MergeSchedule.Thms
import Mathlib.Data.Fintype.Card

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.CycleLift.Example

theorem reachable_proof (i : Fin 3) : original.Reachable i := by
  have r0 : original.Reachable 0 := .entry
  have r1 : original.Reachable 1 := .jump r0 (tag := true) rfl
  have r2 : original.Reachable 2 := .jump r1 (tag := true) rfl
  fin_cases i <;> assumption

theorem no_intermediate_proof (l : Bool) (f : Fin 3 → Fin 2) (onto : Function.Surjective f) :
    ¬ RowsAgree (cycleN l) f := by
  intro agree
  have collision : f 0 = f 1 ∨ f 1 = f 2 ∨ f 2 = f 0 := by
    by_contra! h
    have inj : Function.Injective f := by
      intro i j eq
      fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | exact (h.1 eq).elim
        | exact (h.1 eq.symm).elim
        | exact (h.2.1 eq).elim
        | exact (h.2.1 eq.symm).elim
        | exact (h.2.2 eq).elim
        | exact (h.2.2 eq.symm).elim
    have impossible : 3 ≤ 2 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inj
    omega
  have advance (i j : Fin 3) (e : f i = f j) : f (cycNext i) = f (cycNext j) :=
    NLeaf.goto.inj (agree.branch i j e true)
  have constant : f 0 = f 1 ∧ f 1 = f 2 := by
    rcases collision with a | b | c
    · exact ⟨a, advance 0 1 a⟩
    · exact ⟨advance 2 0 (advance 1 2 b), b⟩
    · exact ⟨advance 2 0 c, advance 0 1 (advance 2 0 c)⟩
  have same (i : Fin 3) : f i = f 0 := by
    fin_cases i
    · rfl
    · exact constant.1.symm
    · exact (constant.1.trans constant.2).symm
  obtain ⟨i, hi⟩ := onto 0
  obtain ⟨j, hj⟩ := onto 1
  exact (by decide : (0 : Fin 2) ≠ 1) (hi.symm.trans ((same i).trans ((same j).symm.trans hj)))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.CycleLift.Example
