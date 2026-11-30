module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.Defs

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.OrderedExits.Example

open Paper.WithCaseBind.BitQuery.RequestTree (Word event)

def next (i : Fin 3) : Fin 3 := if i = 0 then 1 else if i = 1 then 2 else 0

/-- Three same-typed ordered exits. Left replies rotate through the
headers and right replies exit. Only the last right arm is variable. -/
def cycle (last : Fin 3) : Table 2 3 where
  start := 0
  label i := decide (i = 1)
  branch i tag :=
    if tag then .exit (if i = 0 then 0 else if i = 1 then 1 else last) else .jump (next i)

/-- Add an effectful, unreachable fourth header without changing the
three original positions or the outward interface. -/
def padded (last : Fin 3) : Table 3 3 where
  start := (cycle last).start.castSucc
  label := Fin.lastCases true (cycle last).label
  branch := Fin.lastCases (fun _ => .jump (Fin.last 3))
    (fun i flag => ((cycle last).branch i flag).map Fin.castSucc)

/-- Make one full circuit with a changing carried Bit, revisit the second
opcode, and leave from the third header with a true payload. -/
def cycleWord : Word :=
  FreeMonoid.of (event false false (false,true)) *
   (FreeMonoid.of (event true true (false,false)) *
    (FreeMonoid.of (event false false (false,true)) *
     (FreeMonoid.of (event false true (false,false)) *
      (FreeMonoid.of (event true false (false,true)) *
       (FreeMonoid.of (event false true (true,true)) * 1)))))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.OrderedExits.Example
