module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Source.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Checker

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement

variable {K L N M m : Nat} (g : UnitTable N m) (h : UnitTable M m)
  (a : Bool → ResidualAction N m) (b : Bool → ResidualAction M m)

theorem included_iff_proof :
    included g h a b = true ↔ ∀ q, (observe (g.enter a) q).outcomes ⊆ (observe (h.enter b) q).outcomes := by
  constructor
  · intro ok q
    simpa only [UnitTable.enter, selected_observe, ActionSubset] using accepted_subset_proof g h a b ok q
  · intro incl
    cases result : included g h a b with
    | true => rfl
    | false =>
      obtain ⟨w, _, left, separates⟩ := (rejection_proof g h a b).1 result
      simp only [Witness.Distinguishes, Witness.DistinguishesRegions, left, ↓reduceIte] at separates
      exact (separates.2 (incl w.input separates.1)).elim

theorem witness_proof {w : Witness m} (found : counterexample g h a b = some w) :
    w.onLeft = true ∧ w.Distinguishes g h a b := by
  have rejected : included g h a b = false := by
    unfold included
    unfold counterexample at found
    cases result : searchWith inspect g h a b with
    | accept => simp [result] at found
    | exhausted => simp [result] at found
    | mismatch _ => rfl
  obtain ⟨w',eq,left,distinguishes⟩ := (rejection_proof g h a b).1 rejected
  have same := Option.some.inj (eq.symm.trans found)
  exact same ▸ ⟨left,distinguishes⟩

theorem source_included_proof (t : Table K m) (u : Table L m) :
    sourceIncluded t u = true ↔ ∀ q, (observe t.source q).outcomes ⊆ (observe u.source q).outcomes := by
  unfold sourceIncluded
  rw [included_iff_proof]
  exact forall_congr' (fun q => by
    simp only [Source.compile_observe t q, Source.compile_observe u q, Outline.Compiled.enter])

theorem source_witness_proof {t : Table K m} {u : Table L m} {w : Witness m}
    (found : sourceCounterexample t u = some w) :
    w.onLeft = true ∧ w.DistinguishesRegions t.source u.source := by
  unfold sourceCounterexample at found
  obtain ⟨left,separates⟩ := witness_proof _ _ _ _ found
  refine ⟨left,?_⟩
  simpa only [Witness.Distinguishes, Witness.DistinguishesRegions, Source.compile_observe t w.input,
    Source.compile_observe u w.input, Outline.Compiled.enter] using separates

theorem source_rejection_proof (t : Table K m) (u : Table L m) :
    sourceIncluded t u = false ↔ ∃ w, sourceCounterexample t u = some w ∧ w.onLeft = true ∧
      w.DistinguishesRegions t.source u.source := by
  constructor
  · intro rejected
    unfold sourceIncluded at rejected
    obtain ⟨w, found, _, _⟩ := (rejection_proof _ _ _ _).1 rejected
    exact ⟨w, found, source_witness_proof found⟩
  · rintro ⟨w, found, _, _⟩
    unfold sourceIncluded
    exact (rejection_proof _ _ _ _).2 ⟨w, found, witness_proof _ _ _ _ found⟩

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement
