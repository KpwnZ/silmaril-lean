module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.DelimitedTree.Defs

/-! # Two literal unmarked CFGs with different feedback rounds -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.Regrouping

open DelimitedTree (Tree)
open Paper.WithCaseBind.BitQuery (signature)
open Paper.WithCaseBind.BitQuery.RequestTree (Word event)

/-- Regular queries supply both the continuation tag and the new Bit. -/
def query : Tm signature.Instr := .op (.ask false) (.var 0)

def exitsRow : Region signature.Instr :=
  .case query (.br 1 (.var 0)) (.br 2 (.var 0))

/-- One request can take the backedge. On the other tag, ask once
more to distinguish the two ordered positions. -/
def oneRow : Region signature.Instr :=
  .case query (.br 0 (.var 0)) exitsRow

/-- Inline one extra row after the first repeat. The first outward
continuation is literally the same. -/
def twoRow : Region signature.Instr :=
  .case query oneRow exitsRow

def one : Region signature.Instr := cfg oneRow

def two : Region signature.Instr := cfg twoRow

def exitTree : Tree := .ask (.ret 1) (.ret 2)
def oneTree : Tree := .ask (.ret 0) exitTree
def twoTree : Tree := .ask oneTree exitTree

/-- This event changes a false header Bit to true. -/
def repeatWord : Word := FreeMonoid.of (event false false (false, true))

/-- After a repeat, the first request queries the actual next state.
The terminal reply carries false to either outward position. -/
def afterRepeat (right : Bool) : Word :=
  repeatWord *
    (FreeMonoid.of (event false true (true, false)) * FreeMonoid.of (event false false (right, false)))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.Regrouping
