module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.FiniteFibers.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ClosedTail.Example.Defs

/-! # A triple fiber with nonpermutation feedback and a singleton fiber -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.FiniteFibers.Example

open Paper.WithCaseBind.BitQuery (signature)
open Paper.WithCaseBind.BitQuery.RequestTree (Word event)
open ClosedTail.Example (exitRoute)

/-- The first three rows have the same opcode. On left replies they run
0 → 1 → 2 → 2. A right reply enters row 3, whose left reply restarts at
row 0 and whose right reply exits. -/
def original : NTable 3 where
  label i := decide (i = 3)
  branch i tag :=
    if i = 3 then if tag then .exit else .goto 0
    else if tag then .goto 3 else .goto (if i = 0 then 1 else 2)
  start := 0

def compact : NTable 1 where
  label i := decide (i = 1)
  branch i tag := if i = 0 then .goto (if tag then 1 else 0) else if tag then .exit else .goto 0
  start := 0

def quotientRow (i : Fin 4) : Fin 2 := if i = 3 then 1 else 0

def representative (j : Fin 2) : Fin 4 := if j = 0 then 0 else 3

/-- The copies of the singleton row complete both fibers to size three. -/
def padded : NTable 5 := paddedTable (P := 1) original compact (fun _ => 1) representative

def before : Region signature.Instr := original.withExit exitRoute
def after : Region signature.Instr := compact.withExit exitRoute

/-- Visit 0, 1, 2, 2, 3, 0, 3 while changing the carried Bit on every
repeat. The final reply chooses either ordered Unit exit. -/
def cycleWord (out : Bool) : Word :=
  FreeMonoid.of (event false false (false, true)) *
    (FreeMonoid.of (event false true (false, false)) *
      (FreeMonoid.of (event false false (false, true)) *
        (FreeMonoid.of (event false true (true, false)) *
          (FreeMonoid.of (event true false (false, true)) *
            (FreeMonoid.of (event false true (true, false)) *
              FreeMonoid.of (event true false (true, out)))))))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.FiniteFibers.Example
