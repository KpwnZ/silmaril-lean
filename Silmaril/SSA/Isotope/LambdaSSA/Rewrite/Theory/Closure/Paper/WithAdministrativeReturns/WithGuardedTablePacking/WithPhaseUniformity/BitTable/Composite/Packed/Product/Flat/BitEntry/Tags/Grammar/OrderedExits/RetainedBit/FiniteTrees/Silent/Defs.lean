module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Defs

/-! # Ranked silent headers interleaved with finite request trees -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent

open OrderedExits (Bits)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {V S m N n : Nat}

/-- Both header blocks are nonempty. Their positions in the written
CFG are arbitrary. -/
abbrev lastHeader (V S : Nat) := V+1+S

/-- The rank is on silent headers paired with their incoming Bit.
A jump into a request or an outward return ends the silent path. -/
structure Table (V S m : Nat) where
  layout : Fin (V+1) ⊕ Fin (S+1) ≃ Fin (lastHeader V S+1)
  start : Fin (lastHeader V S+1)
  opcode : Fin (V+1) → Bool
  query : Fin (V+1) → History 1 → Bool
  left : Fin (V+1) → Program (lastHeader V S) m 1
  right : Fin (V+1) → Program (lastHeader V S) m 1
  silent : Fin (S+1) → Bool → Transfer (lastHeader V S) m
  rank : State S → Nat
  falls : ∀ (s : State S) i b j, silent s.1 s.2 = .jump i b →
    layout.symm i = .inr j → rank (j,b) < rank s

def Table.program (t : Table V S m) (i : Fin (lastHeader V S+1)) : Program (lastHeader V S) m 0 :=
  (t.layout.symm i).elim (fun j => .ask (t.opcode j) (t.query j) (t.left j) (t.right j))
    (fun j => .stop (fun h => t.silent j (h 0)))

def Table.block (t : Table V S m) (i : Fin (lastHeader V S+1)) : Region Instr :=
  (t.program i).written emptyHistory

def Table.enter (t : Table V S m) (i : Fin (lastHeader V S+1)) : Region Instr :=
  .cfg (.br i.val (.var 0)) (lastHeader V S+1) t.block

def Table.source (t : Table V S m) : Region Instr := t.enter t.start

/-- Follow silent transfers until the next request or outward return. -/
def Table.chase (t : Table V S m) (s : State S) : Transfer V m :=
  match _ha : t.silent s.1 s.2 with
  | .exit e b => .exit e b
  | .jump i b =>
    match _hj : t.layout.symm i with
    | .inl j => .jump j b
    | .inr j => t.chase (j,b)
termination_by t.rank s
decreasing_by exact t.falls s i b j _ha _hj

def Table.resolve (t : Table V S m) : Transfer (lastHeader V S) m → Transfer V m
  | .exit e b => .exit e b
  | .jump i b => (t.layout.symm i).elim (fun j => .jump j b) (fun j => t.chase (j,b))

def Program.mapTransfer {K K' : Nat} (f : Transfer K m → Transfer K' m) :
    {n : Nat} → Program K m n → Program K' m n
  | _, .stop a => .stop (f ∘ a)
  | _, .ask p q l r => .ask p q (mapTransfer f l) (mapTransfer f r)

def Table.visible (t : Table V S m) : FiniteTrees.Table V m where
  start := 0
  opcode := t.opcode
  query := t.query
  left j := Program.mapTransfer t.resolve (t.left j)
  right j := Program.mapTransfer t.resolve (t.right j)

def Table.seed (t : Table V S m) (i : Fin (lastHeader V S+1)) (b : Bool) :
    ResidualAction (size t.visible) m :=
  match t.resolve (.jump i b) with
  | .jump j q => .jump (rootEntry t.visible j q)
  | .exit e q => .exit e q

/-- Each public constructor either enters a normalized request row or
returns directly at the original ordered exit. -/
def selectedEntry (seeds : Bool → ResidualAction N m) : Region Instr :=
  .case (.var 0) (seeds false).render (seeds true).render

theorem selectedEntry_typed (seeds : Bool → ResidualAction N m) :
    ValueBranches [Bit] (selectedEntry seeds) (Units (N+1) ++ Bits m) :=
  .case (.var (i := 0) rfl) (seeds false).typed (seeds true).typed

/-- A literal Unit-row CFG whose two public selectors can each jump
to an internal row or return directly. -/
def selectedCFG (g : ResidualGraph N m) (seeds : Bool → ResidualAction N m) : Region Instr :=
  .cfg (selectedEntry seeds) (N+1) g.block

theorem selectedCFG_typed (g : ResidualGraph N m) (seeds : Bool → ResidualAction N m) :
    ValueBranches [Bit] (selectedCFG g seeds) (Bits m) :=
  .cfg (fun _ => Ty.unit) (selectedEntry_typed seeds) g.block_typed

def Table.normalized (t : Table V S m) (i : Fin (lastHeader V S+1)) : Region Instr :=
  selectedCFG t.visible.residual (t.seed i)

theorem Table.normalized_typed (t : Table V S m) (i : Fin (lastHeader V S+1)) :
    ValueBranches [Bit] (t.normalized i) (Bits m) :=
  selectedCFG_typed t.visible.residual (t.seed i)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent
