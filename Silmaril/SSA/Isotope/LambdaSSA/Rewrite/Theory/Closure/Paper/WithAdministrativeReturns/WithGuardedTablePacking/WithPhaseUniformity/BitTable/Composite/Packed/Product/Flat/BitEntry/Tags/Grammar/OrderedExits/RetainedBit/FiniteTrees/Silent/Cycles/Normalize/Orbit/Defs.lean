module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Defs

/-! # Bounded silent-orbit classification -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles

variable {K m : Nat}

/-- Count pure transfers up to the first landing or repeated state.
The repeat indices refer to the original orbit, beginning at zero. -/
inductive OrbitResult (K m : Nat)
  | landed (hops : Nat) (landing : Landing K m)
  | repeated (first second : Nat) (state : State K)
  deriving DecidableEq

def SilentUntil (t : Table K m) (s : State K) (n : Nat) : Prop :=
  ∀ j < n, ∃ v, t.silentStep (t.orbit s j) = .inr v

/-- Specification of the exact first landing or a repeat reached
entirely through pure forwarding edges. -/
def OrbitResult.Correct (t : Table K m) (s : State K) : OrbitResult K m → Prop
  | .landed n l => SilentUntil t s n ∧ t.silentStep (t.orbit s n) = .inl l
  | .repeated i j v => SilentUntil t s j ∧ i < j ∧ t.orbit s i = v ∧ t.orbit s j = v

def scanOrbit (t : Table K m) : Nat → List (State K) → State K → Option (OrbitResult K m)
  | 0, _, _ => none
  | fuel+1, history, s =>
    if s ∈ history then some (.repeated (history.idxOf s) history.length s)
    else match t.silentStep s with
    | .inl l => some (.landed history.length l)
    | .inr v => scanOrbit t fuel (history ++ [s]) v

/-- There are `count K` header/input pairs. One extra inspection
detects a repeat even when every state has already been visited. -/
def Table.scanSilent (t : Table K m) (s : State K) : Option (OrbitResult K m) :=
  scanOrbit t (count K+1) [] s

def OrbitResult.spins : OrbitResult K m → Bool
  | .landed .. => false
  | .repeated .. => true

def OrbitResult.distance : OrbitResult K m → Nat
  | .landed n _ => n
  | .repeated .. => 0

def OrbitResult.target : OrbitResult K m → ResidualAction (count K) m
  | .landed _ (.request v) => .jump (residualIndex v).succ
  | .landed _ (.exit i b) => .exit i b
  | .repeated .. => .jump 0

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles
