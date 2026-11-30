module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.BinaryFibers.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ClosedTail.Example.Defs

/-! # A reachable singleton and two mutually dependent pairs -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.BinaryFibers.Example

open Paper.WithCaseBind.BitQuery (signature)
open Paper.WithCaseBind.BitQuery.RequestTree (Word event)
open ClosedTail.Example (exitRoute)

/-- Row 0 has its own opcode and enters the first pair. Rows 1 and 2
continue to different copies of the second pair. Rows 3 and 4 continue
back to different copies of the first pair, or back to row 0. -/
def original : NTable 4 where
  label i := decide (i = 0)
  branch i tag :=
    if i = 0 then .goto (if tag then 2 else 1)
    else if i.val < 3 then
      if tag then .exit else .goto (if i = 1 then 3 else 4)
    else if tag then .goto 0 else .goto (if i = 3 then 2 else 1)
  start := 0

def compact : NTable 2 where
  label i := decide (i = 0)
  branch i tag :=
    if i = 0 then .goto 1
    else if i = 1 then if tag then .exit else .goto 2
    else if tag then .goto 0 else .goto 1
  start := 0

def quotientRow (i : Fin 5) : Fin 3 :=
  if i = 0 then 0 else if i.val < 3 then 1 else 2

/-- The prefix row uses these real representatives for its jumps. -/
def representative (j : Fin 3) : Fin 5 :=
  if j = 0 then 0 else if j = 1 then 1 else 3

def before : Region signature.Instr := original.withExit exitRoute
def after : Region signature.Instr := compact.withExit exitRoute

/-- Visit 0, 1, 3, 2, 4, 0, 1 before the final reply selects an exit.
The feedback payload alternates the carried Bit. -/
def cycleWord (out : Bool) : Word :=
  FreeMonoid.of (event true false (false, true)) *
    (FreeMonoid.of (event false true (false, false)) *
      (FreeMonoid.of (event false false (false, true)) *
        (FreeMonoid.of (event false true (false, false)) *
          (FreeMonoid.of (event false false (true, true)) *
            (FreeMonoid.of (event true true (false, false)) *
              FreeMonoid.of (event false false (true, out)))))))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.BinaryFibers.Example
