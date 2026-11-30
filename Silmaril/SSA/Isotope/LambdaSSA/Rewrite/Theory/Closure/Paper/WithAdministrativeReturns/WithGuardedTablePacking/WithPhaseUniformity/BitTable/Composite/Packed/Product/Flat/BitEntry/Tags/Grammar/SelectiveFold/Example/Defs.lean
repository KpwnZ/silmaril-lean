module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.SelectiveFold.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ClosedTail.Example.Defs

/-! # A three-row cycle with a distinct middle opcode -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.SelectiveFold.Example

open Paper.WithCaseBind.BitQuery (signature)
open Paper.WithCaseBind.BitQuery.RequestTree (Word event)
open ClosedTail.Example (exitRoute)

/-- Rows 0 and 2 have the same opcode. A left reply goes to row 1.
Row 1 uses a different opcode and chooses between them by its reply tag. -/
def large : NTable 2 where
  label i := decide (i = 1)
  branch i tag :=
    if i = 1 then .goto (if tag then 2 else 0)
    else if tag then .exit else .goto 1
  start := 0

/-- Row 0 is the retained middle row and row 1 is the merged pair. -/
def small : NTable 1 where
  label i := decide (i = 0)
  branch i tag :=
    if i = 0 then .goto 1 else if tag then .exit else .goto 0
  start := 1

def quotientRow (i : Fin 3) : Fin 2 := if i = 1 then 0 else 1

def original : Region signature.Instr := large.withExit exitRoute
def folded : Region signature.Instr := small.withExit exitRoute

/-- Visit all three rows, changing the request Bit on every repeat,
before choosing either ordered outward position. -/
def cycleWord (out : Bool) : Word :=
  FreeMonoid.of (event false false (false, true)) *
    (FreeMonoid.of (event true true (true, false)) *
      (FreeMonoid.of (event false false (false, true)) *
        (FreeMonoid.of (event true true (false, false)) *
          FreeMonoid.of (event false false (true, out)))))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.SelectiveFold.Example
