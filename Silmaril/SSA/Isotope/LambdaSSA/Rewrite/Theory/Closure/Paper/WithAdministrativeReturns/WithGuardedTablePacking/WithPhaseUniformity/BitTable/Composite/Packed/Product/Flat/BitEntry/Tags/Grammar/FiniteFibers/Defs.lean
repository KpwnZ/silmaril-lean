module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.BinaryFibers.Defs
public import Mathlib.Data.Fintype.Sigma

/-! # Balance the fibers of a finite row simulation -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable

variable {N K P : Nat}

/-- An indexing of the source as `n + 1` copies of the target positions.
The row simulation may choose a different destination copy on each reply. -/
structure UniformCopies (source : NTable N) (target : NTable K)
    (ρ : Fin (N + 1) → Fin (K + 1)) (n : Nat) : Prop extends RowSimulation source target ρ where
  layout : ∃ e : Fin (N + 1) ≃ (Fin (n + 1) × Fin (K + 1)), ∀ i, (e i).2 = ρ i

namespace FiniteFibers

/-- The extra positions for each target class when filling it to `n + 1` copies. -/
abbrev Missing (ρ : Fin (N + 1) → Fin (K + 1)) (n : Nat) :=
  Σ j : Fin (K + 1), Fin (n + 1 - Fintype.card (BinaryFibers.Fiber ρ j))

/-- Label each added prefix position by its target class. -/
def paddedMap (ρ : Fin (N + 1) → Fin (K + 1)) (classes : Fin (P + 1) → Fin (K + 1)) :
    Fin (N + (P + 1) + 1) → Fin (K + 1) :=
  joinIdx P classes ρ

/-- Add literal copies of the selected target rows in a prefix. Added jumps
go to real representatives. The entry and all original jumps lie in the suffix. -/
def paddedTable (source : NTable N) (target : NTable K)
    (classes : Fin (P + 1) → Fin (K + 1)) (pick : Fin (K + 1) → Fin (N + 1)) : NTable (N + (P + 1)) where
  label := joinIdx P (fun i => target.label (classes i)) source.label
  branch i tag := joinIdx P
    (fun j => (target.branch (classes j) tag).rename (tailIdx P ∘ pick))
    (fun j => (source.branch j tag).rename (tailIdx P)) i
  start := tailIdx P source.start

end FiniteFibers
end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable
