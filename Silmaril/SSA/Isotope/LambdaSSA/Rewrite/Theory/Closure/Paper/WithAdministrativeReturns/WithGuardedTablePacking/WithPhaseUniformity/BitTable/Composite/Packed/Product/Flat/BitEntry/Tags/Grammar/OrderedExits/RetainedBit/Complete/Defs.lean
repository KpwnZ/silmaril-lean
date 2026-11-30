module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.Defs

/-! # Positional residual graphs with Unit parameters and ordered exits -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit

open OrderedExits (Bits)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K L N M m : Nat}

/-- Local jumps carry Unit. Outward transfers carry the computed Bit
at its original ordinal. -/
inductive ResidualAction (N m : Nat)
  | jump (next : Fin (N + 1))
  | exit (index : Fin m) (payload : Bool)

def ResidualAction.map (f : Fin (N+1) → Fin (M+1)) : ResidualAction N m → ResidualAction M m
  | .jump i => .jump (f i)
  | .exit e b => .exit e b

def ResidualAction.render : ResidualAction N m → Region Instr
  | .jump i => .br i.val .unit
  | .exit j b => .br (N+1+j.val) (literal b)

private theorem atUnit {Γ : LCtx (Ty Empty)} (i : Fin (N+1)) : At (Units (N+1) ++ Γ) i.val Ty.unit :=
  (List.getElem?_append_left (by simpa only [List.length_ofFn] using i.isLt)).trans
    (SSA.FiniteSum.at_ofFn (fun _ => Ty.unit) i)

private theorem atExit (i : Fin m) : At (Units (N+1) ++ Bits m) (N+1+i.val) Bit := by
  rw [At, List.getElem?_append_right (by simpa only [List.length_ofFn] using Nat.le_add_right (N+1) i.val),
    List.length_ofFn, Nat.add_sub_cancel_left]
  exact SSA.FiniteSum.at_ofFn (fun _ : Fin m => Bit) i

theorem ResidualAction.typed {Γ : VCtx (Ty Empty)} : (a : ResidualAction N m) →
    ValueBranches Γ a.render (Units (N+1) ++ Bits m)
  | .jump i => .br (atUnit i) .unit
  | .exit j b => .br (atExit j) (literal_value b)

/-- A row requests a literal Bit. Each of the four replies has its own action. -/
structure ResidualGraph (N m : Nat) where
  opcode : Fin (N+1) → Bool
  query : Fin (N+1) → Bool
  action : Fin (N+1) → Bool → Bool → ResidualAction N m

def ResidualGraph.block (g : ResidualGraph N m) (i : Fin (N+1)) : Region Instr :=
  .case (.op (.ask (g.opcode i)) (literal (g.query i)))
    (.case (.var 0) (g.action i false false).render (g.action i false true).render)
    (.case (.var 0) (g.action i true false).render (g.action i true true).render)

theorem ResidualGraph.block_typed (g : ResidualGraph N m) (i : Fin (N+1)) :
    ValueBranches [Ty.unit,Bit] (g.block i) (Units (N+1) ++ Bits m) :=
  .case (.op (literal_value (g.query i)).hasType)
    (.case (.var (i := 0) rfl) (g.action i false false).typed (g.action i false true).typed)
    (.case (.var (i := 0) rfl) (g.action i true false).typed (g.action i true true).typed)

def residualEntry (entry : Bool → Fin (N+1)) : Region Instr :=
  .case (.var 0) (.br (entry false).val .unit) (.br (entry true).val .unit)

theorem residualEntry_typed (entry : Bool → Fin (N+1)) :
    ValueBranches [Bit] (residualEntry entry) (Units (N+1) ++ Bits m) :=
  .case (.var (i := 0) rfl) (.br (atUnit (entry false)) .unit) (.br (atUnit (entry true)) .unit)

def ResidualGraph.enter (g : ResidualGraph N m) (entry : Bool → Fin (N+1)) : Region Instr :=
  .cfg (residualEntry entry) (N+1) g.block

theorem ResidualGraph.enter_typed (g : ResidualGraph N m) (entry : Bool → Fin (N+1)) :
    ValueBranches [Bit] (g.enter entry) (Bits m) :=
  .cfg (fun _ => Ty.unit) (residualEntry_typed entry) g.block_typed

def residualAction : (OrderedExits.Leaf K m × Bool) → ResidualAction (K+1+K) m
  | (.jump j,b) => .jump (residualIndex (j,b))
  | (.exit e,b) => .exit e b

def Table.residualGraph (t : Table K m) : ResidualGraph (K+1+K) m where
  opcode j := t.label (residualState j).1
  query j := t.query (residualState j).1 (residualState j).2
  action j tag pl := residualAction (t.action (residualState j).1 (residualState j).2 tag pl)

/-- A map of the literal Unit rows. No condition of surjectivity is imposed. -/
structure ResidualMap (g : ResidualGraph N m) (h : ResidualGraph M m)
    (f : Fin (N+1) → Fin (M+1)) : Prop where
  opcode : ∀ j, g.opcode j = h.opcode (f j)
  query : ∀ j, g.query j = h.query (f j)
  action : ∀ j tag pl, (g.action j tag pl).map f = h.action (f j) tag pl

/-- Reachability allows either public Bit as the initial input. -/
inductive ResidualGraph.Reachable (g : ResidualGraph N m) (entry : Bool → Fin (N+1)) : Fin (N+1) → Prop
  | start (q : Bool) : Reachable g entry (entry q)
  | next {i j} (h : Reachable g entry i) (tag pl : Bool)
      (hs : g.action i tag pl = .jump j) : Reachable g entry j

/-- A finite common graph of reachable pairs and its two projections. -/
structure CommonResidual (t : Table K m) (u : Table L m) where
  size : Nat
  graph : ResidualGraph size m
  entry : Bool → Fin (size+1)
  left : Fin (size+1) → Fin (count K)
  right : Fin (size+1) → Fin (count L)
  leftMap : ResidualMap graph t.residualGraph left
  rightMap : ResidualMap graph u.residualGraph right
  leftEntry : ∀ q, left (entry q) = residualIndex (t.start,q)
  rightEntry : ∀ q, right (entry q) = residualIndex (u.start,q)
  reachable : ∀ i, graph.Reachable entry i

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit
