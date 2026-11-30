module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ClosedTail.Defs

/-! # A two-to-one simulation of literal positional tables -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable

/-- Both rows keep the one-row table's opcode. On each reply arm, mapping
the destination preserves the jump or exit and its payload. -/
structure PhaseFold (two : NTable 1) (one : NTable 0) : Prop where
  label : ∀ i, two.label i = one.label one.start
  branch : ∀ i tag, (two.branch i tag).rename (fun _ => one.start) = one.branch one.start tag

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable
