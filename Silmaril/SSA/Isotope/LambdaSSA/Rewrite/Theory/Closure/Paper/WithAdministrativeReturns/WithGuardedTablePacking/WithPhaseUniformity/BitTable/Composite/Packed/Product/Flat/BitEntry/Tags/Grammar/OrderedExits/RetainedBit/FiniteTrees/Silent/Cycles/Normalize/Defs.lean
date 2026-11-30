module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Defs

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.BitLoop.Prefix.Defs

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles

open Silmaril.Elgot (iter)
open OrderedExits (Bits)
open Paper.WithCaseBind.BitQuery (Trace queryBit)
open BitLoop.Prefix (prefixRequest)
open TwoExitPoll (Result encodeBit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit bit Answer)

open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)

variable {K N m : Nat}

/-- Distance rank for the original residuals, with the spin at zero. -/
def distanceRank (d : State K → Nat) : Fin (count K+1) → Nat :=
  Fin.cases 0 (fun k => d (residualState k) + 1)

/-- Position zero is the canonical spin. All other pure
forwarding edges decrease the rank. -/
structure RankedHops (rows : Fin (N+1) → Plan N m) where
  spin : rows 0 = spinPlan N m
  rank : Fin (N+1) → Nat
  falls : ∀ i j b, i ≠ 0 → rows i = .stop (.jump j b) → rank j < rank i

/-- Jump destinations are now either a request root or the canonical spin. -/
def RankedHops.resolve {rows : Fin (N+1) → Plan N m} (h : RankedHops rows)
    (i : Fin (N+1)) : ResidualAction N m :=
  if _hz : i = 0 then .jump 0
  else match _hi : rows i with
  | .ask .. => .jump i
  | .stop (.exit e b) => .exit e b
  | .stop (.jump j _b) => h.resolve j
termination_by h.rank i
decreasing_by exact h.falls i j _b _hz _hi

def RankedHops.redirect {rows : Fin (N+1) → Plan N m} (h : RankedHops rows) :
    Transfer N m → Transfer N m
  | .exit e b => .exit e b
  | .jump j _ => match h.resolve j with
    | .exit e b => .exit e b
    | .jump k => .jump k false

/-- The written Unit rows with all leaves redirected. A finite
forwarding slot may still be allocated, with no incoming transfer. -/
def RankedHops.normalRows {rows : Fin (N+1) → Plan N m} (h : RankedHops rows) :
    Fin (N+1) → Plan N m := mapPlan h.redirect ∘ rows

def selectedUnitCFG (rows : Fin (N+1) → Plan N m) (seeds : Bool → ResidualAction N m) :
    Region Instr := .cfg (selectedEntry seeds) (N+1) (fun j => unitBlock (rows j))

def RankedHops.normalized {rows : Fin (N+1) → Plan N m} (h : RankedHops rows)
    (entry : Bool → Fin (N+1)) : Region Instr :=
  selectedUnitCFG h.normalRows (h.resolve ∘ entry)


def actionResult : ResidualAction N m → Result ⊕ Fin (N+1)
  | .exit e b => .inl (e.val, encodeBit (bit b))
  | .jump j => .inr j

/-- Execute one closed request tree with the selected instruction
interpretation, then transfer to another row or the exact outward exit. -/
noncomputable def planStepWith {M : Type → Type _} [Monad M]
    (request : Bool → value Bit → M (value Answer)) : Plan N m → M (Result ⊕ Fin (N+1))
  | .stop a => pure (actionResult (unitAction a))
  | .ask op q a b c d => request op (bit q) >>= fun
    | .inl v => if queryBit v then planStepWith request b else planStepWith request a
    | .inr v => if queryBit v then planStepWith request d else planStepWith request c

/-- Interpret one closed request tree before transferring to another row.
The observation uses the existing visible prefix alphabet. -/
noncomputable def planStep : Plan N m → Trace (Result ⊕ Fin (N+1))
  | .stop a => pure (actionResult (unitAction a))
  | .ask op q a b c d => prefixRequest op (bit q) >>= fun
    | .inl v => if queryBit v then planStep b else planStep a
    | .inr v => if queryBit v then planStep d else planStep c

/-- Observation at an ordered return or a Unit row. Spin is a jump
to row zero in a normalized graph. -/
noncomputable def actionPrefix (rows : Fin (N+1) → Plan N m) (a : ResidualAction N m) :
    Trace Result :=
  Sum.elim pure (iter (planStep ∘ rows)) (actionResult a)

/-- A residual after a visible reply may itself start with a request.
A terminal leaf is interpreted by the same action observer as a seed. -/
noncomputable def planPrefix (rows : Fin (N+1) → Plan N m) (p : Plan N m) :
    Trace Result :=
  planStep p >>= Sum.elim pure (iter (planStep ∘ rows))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles
