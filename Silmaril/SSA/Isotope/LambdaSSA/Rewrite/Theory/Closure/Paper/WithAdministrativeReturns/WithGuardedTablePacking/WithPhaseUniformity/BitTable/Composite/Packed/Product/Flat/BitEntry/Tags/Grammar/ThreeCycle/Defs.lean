module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ClosedTail.Defs

/-! # A three-phase cyclic lift of a written one-row table -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable

def cycleSuccessor (order : Fin 3 ≃ Fin 3) (i : Fin 3) : Fin 3 :=
  order.symm (cycNext (order i))

/-- An outward reply still exits. A recursive reply advances one phase. -/
def cycleLeaf (next : Fin 3) : NLeaf 0 → NLeaf 2
  | .exit => .exit
  | .goto _ => .goto next

/-- The row order identifies the literal entry with phase zero and every
recursive arm with the next phase of the same written target round. -/
structure CycleLift (three : NTable 2) (one : NTable 0) (order : Fin 3 ≃ Fin 3) : Prop where
  start : order three.start = 0
  label : ∀ i, three.label i = one.label one.start
  branch : ∀ i tag, three.branch i tag = cycleLeaf (cycleSuccessor order i) (one.branch one.start tag)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable
