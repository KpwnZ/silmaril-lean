module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.TwoCopy.Defs
public import Mathlib.Data.Fintype.Card

/-! # Pad the singleton fibers of a finite row map -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.BinaryFibers

variable {N K P : Nat}

/-- The source rows that map to target row `j`. -/
abbrev Fiber (ρ : Fin (N + 1) → Fin (K + 1)) (j : Fin (K + 1)) := {i // ρ i = j}

/-- The target rows whose fiber needs one more copy. -/
abbrev Singletons (ρ : Fin (N + 1) → Fin (K + 1)) :=
  { j : Fin (K + 1) // Fintype.card (Fiber ρ j) = 1 }

/-- The map sends each new prefix row to its singleton class. -/
def paddedMap (ρ : Fin (N + 1) → Fin (K + 1)) (indices : Fin (P + 1) ≃ Singletons ρ) :
    Fin (N + (P + 1) + 1) → Fin (K + 1) :=
  joinIdx P (fun i => (indices i).val) ρ

/-- The prefix copies the singleton target rows. Their jumps go to chosen
real representatives. The original entry and all originally written
jumps stay in the suffix. -/
def paddedTable (source : NTable N) (target : NTable K) {ρ : Fin (N + 1) → Fin (K + 1)}
    (indices : Fin (P + 1) ≃ Singletons ρ) (pick : Fin (K + 1) → Fin (N + 1)) :
    NTable (N + (P + 1)) where
  label := joinIdx P (fun i => target.label (indices i).val) source.label
  branch i tag := joinIdx P
    (fun j => (target.branch (indices j).val tag).rename (tailIdx P ∘ pick))
    (fun j => (source.branch j tag).rename (tailIdx P)) i
  start := tailIdx P source.start

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.BinaryFibers
