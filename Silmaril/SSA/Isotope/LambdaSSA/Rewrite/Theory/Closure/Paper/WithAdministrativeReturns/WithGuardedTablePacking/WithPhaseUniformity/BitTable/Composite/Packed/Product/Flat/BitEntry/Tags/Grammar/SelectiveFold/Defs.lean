module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ClosedTail.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseReturns.BinaryFold.Selective.Defs

/-! # Certify a map merging one pair of positional rows -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable

open Paper.WithCaseReturns.BinaryFold (foldLastIndex)

variable {K : Nat}

/-- Permutations exhibit the two merged rows as the final pair. All
other rows stay distinct. The actual positional endpoints retain their
own entry and numbering. Both reply arms carry their payload unchanged. -/
structure SelectiveFold (large : NTable (K + 2)) (small : NTable (K + 1))
    (ρ : Fin (K + 3) → Fin (K + 2)) : Prop where
  layout : ∃ σ : Fin (K + 3) ≃ Fin (K + 3), ∃ υ : Fin (K + 2) ≃ Fin (K + 2),
    ∀ i, foldLastIndex (K + 1) (σ i) = υ (ρ i)
  start : ρ large.start = small.start
  label : ∀ i, large.label i = small.label (ρ i)
  branch : ∀ i tag, (large.branch i tag).rename ρ = small.branch (ρ i) tag

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable
