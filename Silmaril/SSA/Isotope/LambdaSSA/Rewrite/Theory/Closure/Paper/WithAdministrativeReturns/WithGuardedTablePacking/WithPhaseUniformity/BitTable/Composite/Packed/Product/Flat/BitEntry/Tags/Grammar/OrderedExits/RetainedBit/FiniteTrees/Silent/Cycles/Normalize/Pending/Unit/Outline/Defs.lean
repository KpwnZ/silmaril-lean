module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Defs

/-! # Positional outlining for mixed Unit-row plans -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Outline

variable {N M m : Nat}

/-- Only proper request subtrees become workers. Base rows, including
the silent loop, keep their positions in the first block. -/
def properRequests : Plan N m → List (Plan N m)
  | .stop _ => []
  | .ask _ _ a b c d => a.requests ++ b.requests ++ c.requests ++ d.requests

def requests (rows : Fin (N+1) → Plan N m) : List (Plan N m) :=
  (List.ofFn rows).flatMap properRequests

abbrev workerCount (rows : Fin (N+1) → Plan N m) := (requests rows).length
abbrev size (rows : Fin (N+1) → Plan N m) := N+1+workerCount rows

/-- The unused worker at zero keeps this block nonempty even when
there are no proper requests. It transfers to the base spin row. -/
def worker (rows : Fin (N+1) → Plan N m) (i : Fin (workerCount rows+1)) : Plan N m :=
  (spinPlan N m :: requests rows).get i

def index (rows : Fin (N+1) → Plan N m) (p : Plan N m) : Fin (workerCount rows+1) :=
  if h : p ∈ requests rows then
    ⟨(requests rows).idxOf p + 1, Nat.succ_lt_succ (List.idxOf_lt_length_iff.2 h)⟩
  else 0

def baseTag (rows : Fin (N+1) → Plan N m) (i : Fin (N+1)) : Fin (size rows+1) :=
  i.castAdd (workerCount rows+1)

def workerTag (rows : Fin (N+1) → Plan N m) (i : Fin (workerCount rows+1)) : Fin (size rows+1) :=
  i.natAdd (N+1)

def route (rows : Fin (N+1) → Plan N m) : Plan N m → ResidualAction (size rows) m
  | .stop a => (unitAction a).map (baseTag rows)
  | p@(.ask ..) => .jump (workerTag rows (index rows p))

/-- A flat row is either a terminal action or one request with four
terminal reply actions. -/
inductive FlatRow (N m : Nat)
  | terminal (a : ResidualAction N m)
  | request (opcode query : Bool) (next : Bool → Bool → ResidualAction N m)

def FlatRow.plan : FlatRow N m → Plan N m
  | .terminal a => .stop (ResidualAction.toTransfer a)
  | .request op q next => .ask op q
    (.stop (ResidualAction.toTransfer (next false false)))
    (.stop (ResidualAction.toTransfer (next false true)))
    (.stop (ResidualAction.toTransfer (next true false)))
    (.stop (ResidualAction.toTransfer (next true true)))

def flatRow (rows : Fin (N+1) → Plan N m) : Plan N m → FlatRow (size rows) m
  | .stop a => .terminal (route rows (.stop a))
  | .ask op q a b c d => .request op q (fun tag pl => route rows (arm tag pl a b c d))

def atRow (rows : Fin (N+1) → Plan N m) (i : Fin (size rows+1)) : Plan N m :=
  ((finSumFinEquiv (m := N+1) (n := workerCount rows+1)).symm i).elim rows (worker rows)

def flat (rows : Fin (N+1) → Plan N m) (i : Fin (size rows+1)) : FlatRow (size rows) m :=
  flatRow rows (atRow rows i)

def selected (rows : Fin (N+1) → Plan N m) (seeds : Bool → ResidualAction N m) : Region Instr :=
  selectedUnitCFG (fun i => (flat rows i).plan) (fun b => (seeds b).map (baseTag rows))

/-- A selector may reach the distinguished spin, a request row, or
an exact ordered return. -/
def Target (rows : Fin (N+1) → FlatRow N m) : ResidualAction N m → Prop
  | .exit .. => True
  | .jump j => j = 0 ∨ ∃ op q next, rows j = .request op q next

/-- All transfers in the plan point to the canonical spin, a request
root, or an ordered exit. This includes leaves of proper subtrees. -/
def Safe (rows : Fin (N+1) → Plan N m) : Plan N m → Prop
  | .stop (.exit _ _) => True
  | .stop (.jump j _) => j = 0 ∨ ∃ op q a b c d, rows j = .ask op q a b c d
  | .ask _ _ a b c d => Safe rows a ∧ Safe rows b ∧ Safe rows c ∧ Safe rows d

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Outline
