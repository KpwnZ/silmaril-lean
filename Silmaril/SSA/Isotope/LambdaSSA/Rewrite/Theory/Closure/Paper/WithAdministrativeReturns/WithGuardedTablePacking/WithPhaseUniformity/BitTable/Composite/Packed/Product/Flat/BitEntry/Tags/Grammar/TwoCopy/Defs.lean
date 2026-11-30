module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.MergeSchedule.Defs

/-! # Forget the copy in a two-copy simulation -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable

variable {N K : Nat}

/-- Each target row has precisely one source row in each of two copies.
The copies may have different reply destinations, provided forgetting
the copy makes the opcodes and both reply arms agree. -/
structure TwoCopy (source : NTable N) (target : NTable K)
    (ρ : Fin (N + 1) → Fin (K + 1)) : Prop extends RowSimulation source target ρ where
  layout : ∃ e : Fin (N + 1) ≃ (Fin (K + 1) ⊕ Fin (K + 1)), ∀ i, (e i).elim id id = ρ i

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable
