module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Defs

/-! # Closed silent components with ordered exits -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles

open OrderedExits (Bits)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K m N M : Nat}

/-- The same positional request and forwarding bodies, with no rank
assumption. A header's root may be a request or a pure transfer. -/
structure Table (K m : Nat) where
  start : Fin (K+1)
  program : Fin (K+1) → Program K m 0

def Table.block (t : Table K m) (i : Fin (K+1)) : Region Instr :=
  (t.program i).written emptyHistory

def Table.enter (t : Table K m) (i : Fin (K+1)) : Region Instr :=
  .cfg (.br i.val (.var 0)) (K+1) t.block

def Table.source (t : Table K m) : Region Instr := t.enter t.start

/-- Forgetting the rank keeps the actual written blocks and entry. -/
def ofRanked (t : Silent.Table N M m) : Table (lastHeader N M) m :=
  ⟨t.start, t.program⟩

def Table.plan (t : Table K m) (s : State K) : Plan K m :=
  (t.program s.1).close (push emptyHistory s.2)

inductive Landing (K m : Nat)
  | request (state : State K)
  | exit (index : Fin m) (payload : Bool)
  deriving DecidableEq

/-- Pure forwarding is the only transition followed by the silent
orbit. The exact request state or ordered result stops it. -/
def Table.silentStep (t : Table K m) (s : State K) : Landing K m ⊕ State K :=
  match t.plan s with
  | .stop (.jump j b) => .inr (j,b)
  | .stop (.exit e b) => .inl (.exit e b)
  | .ask .. => .inl (.request s)

def Table.advance (t : Table K m) (s : State K) : State K :=
  (t.silentStep s).elim (fun _ => s) id

def Table.orbit (t : Table K m) (s : State K) (n : Nat) : State K :=
  (t.advance^[n]) s

def Table.Diverges (t : Table K m) (s : State K) : Prop :=
  ∀ n, ∃ v, t.silentStep (t.orbit s n) = .inr v

/-- Marked states form a closed pure component. The certificate can
mark lead-ins to a cycle as well as states on the cycle. -/
structure Closed (t : Table K m) where
  marked : State K → Bool
  closed : ∀ s, marked s = true → ∃ v, t.silentStep s = .inr v ∧ marked v = true

def Closed.index {t : Table K m} (c : Closed t) (s : State K) : Fin (count K+1) :=
  if c.marked s then 0 else (residualIndex s).succ

def Closed.map {t : Table K m} (c : Closed t) : Transfer K m → Transfer (count K) m
  | .jump j b => .jump (c.index (j,b)) false
  | .exit e b => .exit e b

def mapPlan (f : Transfer K m → Transfer N m) : Plan K m → Plan N m
  | .stop a => .stop (f a)
  | .ask op q a b c d => .ask op q (mapPlan f a) (mapPlan f b) (mapPlan f c) (mapPlan f d)

def spinPlan (N m : Nat) : Plan N m :=
  .stop (.jump 0 false)

/-- Number the retained original states after the canonical loop.
Old positions remain allocated, but a transfer to any marked state
enters position zero. -/
def Closed.row {t : Table K m} (c : Closed t) (i : Fin (count K+1)) : Plan (count K) m :=
  Fin.cases (spinPlan _ _) (fun j => mapPlan c.map (t.plan (residualState j))) i

def unitAction : Transfer N m → ResidualAction N m
  | .jump j _ => .jump j
  | .exit e b => .exit e b

/-- Literal Unit-parameter rows with closed query operands and exact
ordered outward branches. A silent row is just a literal transfer. -/
def unitBlock : Plan N m → Region Instr
  | .stop a => (unitAction a).render
  | .ask op q a b c d => .case (.op (.ask op) (literal q))
    (.case (.var 0) (unitBlock a) (unitBlock b)) (.case (.var 0) (unitBlock c) (unitBlock d))

def unitCFG (rows : Fin (N+1) → Plan N m) (entry : Bool → Fin (N+1)) : Region Instr :=
  .cfg (residualEntry entry) (N+1) (fun j => unitBlock (rows j))

def Closed.collapsed {t : Table K m} (c : Closed t) (i : Fin (K+1)) : Region Instr :=
  unitCFG c.row (fun b => c.index (i,b))

/-- The canonical silent CFG at any ordered Bit exit interface. -/
def spinCFG (m : Nat) : Region Instr :=
  unitCFG (fun _ => spinPlan 0 m) (fun _ => 0)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles
