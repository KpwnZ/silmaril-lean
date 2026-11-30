module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Outline.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Orbit.Normalize.Defs

/-! # Executable trimming of flat retained-Bit rows -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Outline

variable {K N m : Nat}

namespace Trim

def FlatRow.isRequest : FlatRow N m → Bool
  | .terminal _ => false
  | .request .. => true

/-- Request positions, in their original positional order. -/
def active (rows : Fin (N+1) → FlatRow N m) : List (Fin (N+1)) :=
  (List.ofFn id).filter (fun j => FlatRow.isRequest (rows j))

/-- Read a compact position back into the full graph, reserving zero for spin. -/
def place (rows : Fin (N+1) → FlatRow N m) : Fin ((active rows).length+1) → Fin (N+1) :=
  Fin.cases 0 (fun i => (active rows).get i)

/-- Inverse lookup for requests, with exact spin and ordered returns.
A jump to a discarded slot falls back to spin. The target theorems
exclude that case for executable selectors and request replies. -/
def lift (rows : Fin (N+1) → FlatRow N m) : ResidualAction N m → ResidualAction (active rows).length m
  | .exit e b => .exit e b
  | .jump j =>
    if j = 0 then .jump 0
    else if mem : j ∈ active rows then
      .jump ⟨(active rows).idxOf j + 1, Nat.succ_lt_succ (List.idxOf_lt_length_iff.2 mem)⟩
    else .jump 0

def fields : FlatRow N m → Bool × Bool × (Bool → Bool → ResidualAction N m)
  | .terminal a => (false, false, fun _ _ => a)
  | .request op q k => (op, q, k)

def table (rows : Fin (N+1) → FlatRow N m) : UnitTable (active rows).length m :=
  let row i := fields (rows ((active rows).get i))
  ⟨fun i => (row i).1, fun i => (row i).2.1, fun i tag pl => lift rows ((row i).2.2 tag pl)⟩

end Trim

/-- A compact Unit table and both of its public Bit selectors. -/
structure Compiled (m : Nat) where
  count : Nat
  table : UnitTable count m
  select : Bool → ResidualAction count m

def Compiled.enter (result : Compiled m) : Region Instr :=
  result.table.enter result.select

def compact (rows : Fin (N+1) → Plan N m) (a : Bool → ResidualAction N m) : Compiled m :=
  ⟨(Trim.active (flat rows)).length, Trim.table (flat rows),
    fun b => Trim.lift (flat rows) ((a b).map (baseTag rows))⟩

/-- Compile the actual positional CFG at a selected original header. -/
def compile (t : Table K m) (i : Fin (K+1)) : Compiled m :=
  compact t.computedRows (fun b => t.computedAction (i,b))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Outline
