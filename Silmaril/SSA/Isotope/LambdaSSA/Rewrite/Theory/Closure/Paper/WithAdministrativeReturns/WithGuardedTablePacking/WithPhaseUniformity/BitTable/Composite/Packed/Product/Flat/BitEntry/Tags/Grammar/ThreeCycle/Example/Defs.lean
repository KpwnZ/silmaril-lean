module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ThreeCycle.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ClosedTail.Example.Defs

/-! # Three state-changing repeats before a selected ordered exit -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.CycleLift.Example

open Paper.WithCaseBind.BitQuery (signature)
open Paper.WithCaseBind.BitQuery.RequestTree (Word event)
open ClosedTail.Example (exitRoute)

def original : NTable 2 := cycleN false

def compact : NTable 0 where
  label := fun _ => false
  branch _ tag := if tag then .goto 0 else .exit
  start := 0

def before : Region signature.Instr := original.withExit exitRoute
def after : Region signature.Instr := compact.withExit exitRoute

/-- Visit 0, 1, 2, 0 with a changed Bit on each right reply. The final
left reply selects one of the two ordered Unit exits. -/
def cycleWord (out : Bool) : Word :=
  FreeMonoid.of (event false false (true, true)) *
    (FreeMonoid.of (event false true (true, false)) *
      (FreeMonoid.of (event false false (true, true)) *
        FreeMonoid.of (event false true (false, out))))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.CycleLift.Example
