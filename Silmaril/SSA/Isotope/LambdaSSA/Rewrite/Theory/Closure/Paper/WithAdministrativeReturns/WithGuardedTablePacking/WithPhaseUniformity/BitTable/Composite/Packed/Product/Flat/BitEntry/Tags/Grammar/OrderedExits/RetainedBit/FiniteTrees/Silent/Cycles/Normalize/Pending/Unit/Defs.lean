module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Defs

/-! # Unit request tables with a canonical silent row -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending

/-- There are `N` request rows and one silent row, at position zero.
Both public selectors and reply arms can jump to a row or return an
exact ordered exit. When `N = 0` only spin and return are available. -/
structure UnitTable (N m : Nat) where
  opcode : Fin N → Bool
  query : Fin N → Bool
  reply : Fin N → Bool → Bool → ResidualAction N m

variable {N M m : Nat}

def ResidualAction.toTransfer : ResidualAction N m → Transfer N m
  | .jump j => .jump j false
  | .exit i b => .exit i b

def UnitTable.requestRow (g : UnitTable N m) (i : Fin N) : Plan N m :=
  .ask (g.opcode i) (g.query i)
    (.stop (ResidualAction.toTransfer (g.reply i false false)))
    (.stop (ResidualAction.toTransfer (g.reply i false true)))
    (.stop (ResidualAction.toTransfer (g.reply i true false)))
    (.stop (ResidualAction.toTransfer (g.reply i true true)))

def UnitTable.row (g : UnitTable N m) : Fin (N+1) → Plan N m :=
  Fin.cases (spinPlan N m) g.requestRow

def UnitTable.enter (g : UnitTable N m) (a : Bool → ResidualAction N m) : Region Instr :=
  selectedUnitCFG g.row a

def withSpin (f : Fin N → Fin M) : Fin (N+1) → Fin (M+1) :=
  Fin.cases 0 (Fin.succ ∘ f)

/-- A position map keeps all outward ordinal and payload data. -/
def mapTransfer (f : Fin (N+1) → Fin (M+1)) : Transfer N m → Transfer M m
  | .jump j b => .jump (f j) b
  | .exit i b => .exit i b

/-- Request rows map to request rows. The extended map preserves
position zero, exact ordered returns, and all four reply edges. -/
structure UnitMap (g : UnitTable N m) (h : UnitTable M m) (f : Fin N → Fin M) : Prop where
  opcode : ∀ i, g.opcode i = h.opcode (f i)
  query : ∀ i, g.query i = h.query (f i)
  reply : ∀ i tag pl, (g.reply i tag pl).map (withSpin f) = h.reply (f i) tag pl

/-- Terminal observations match exactly. A request pair can be
related by any supplied relation on the finite product. -/
inductive ActionMatch (R : Fin N → Fin M → Prop) : ResidualAction N m → ResidualAction M m → Prop
  | spin : ActionMatch R (.jump 0) (.jump 0)
  | exit (e : Fin m) (b : Bool) : ActionMatch R (.exit e b) (.exit e b)
  | request (i : Fin N) (j : Fin M) (related : R i j) : ActionMatch R (.jump i.succ) (.jump j.succ)

/-- The same finite graph compares both public selectors. Its two maps
can omit rows in the original tables. -/
structure CommonUnit (g : UnitTable N m) (h : UnitTable M m)
    (a : Bool → ResidualAction N m) (b : Bool → ResidualAction M m) where
  size : Nat
  graph : UnitTable size m
  entry : Bool → ResidualAction size m
  left : Fin size → Fin N
  right : Fin size → Fin M
  leftMap : UnitMap graph g left
  rightMap : UnitMap graph h right
  leftEntry : ∀ q, (entry q).map (withSpin left) = a q
  rightEntry : ∀ q, (entry q).map (withSpin right) = b q

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending
