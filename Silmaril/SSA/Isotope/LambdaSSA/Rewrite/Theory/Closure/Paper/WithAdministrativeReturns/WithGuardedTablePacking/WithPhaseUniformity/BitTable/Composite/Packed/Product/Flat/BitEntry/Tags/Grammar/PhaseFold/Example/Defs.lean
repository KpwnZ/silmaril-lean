module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.PhaseFold.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ClosedTail.Example.Defs

/-! # Two live phases carrying the next request's Bit -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.PhaseFold.Example

open Paper.WithCaseBind.BitQuery (signature)
open Paper.WithCaseBind.BitQuery.RequestTree (Word event)
open ClosedTail.Example (UnitExits exitRoute nextRow)

/-- A left reply changes phase and carries its payload to the next request.
A right reply returns its payload to the ordered exit router. -/
def two : NTable 1 where
  label := fun _ => false
  branch i tag := if tag then .exit else .goto (nextRow i)
  start := 0

/-- The same request loop with a single phase. -/
def one : NTable 0 where
  label := fun _ => false
  branch _ tag := if tag then .exit else .goto 0
  start := 0

def alternating : Region signature.Instr := two.withExit exitRoute
def folded : Region signature.Instr := one.withExit exitRoute

/-- Two backedges with successive state changes, then an ordered exit. -/
def cycleWord (out : Bool) : Word :=
  FreeMonoid.of (event false false (false, true)) *
    (FreeMonoid.of (event false true (false, false)) * FreeMonoid.of (event false false (true, out)))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.PhaseFold.Example
