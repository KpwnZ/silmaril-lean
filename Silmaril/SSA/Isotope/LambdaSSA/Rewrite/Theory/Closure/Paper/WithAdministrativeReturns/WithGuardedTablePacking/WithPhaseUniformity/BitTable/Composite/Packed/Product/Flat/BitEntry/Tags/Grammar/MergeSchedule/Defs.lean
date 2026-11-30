module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.SelectiveFold.Defs

/-! # Check a finite quotient order on the original rows -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable

open Paper.WithCaseReturns.BinaryFold (foldLastIndex)

variable {N K M : Nat}

/-- A row simulation preserves the entry, opcode and both reply arms
at their mapped destinations. -/
structure RowSimulation (original : NTable N) (target : NTable K)
    (f : Fin (N + 1) → Fin (K + 1)) : Prop where
  start : f original.start = target.start
  label : ∀ i, original.label i = target.label (f i)
  branch : ∀ i tag, (original.branch i tag).rename f = target.branch (f i) tag

/-- Rows already identified by a proposed stage agree after mapping
their reply destinations through that stage. -/
structure RowsAgree (original : NTable N) (f : Fin (N + 1) → Fin (K + 1)) : Prop where
  label : ∀ i j, f i = f j → original.label i = original.label j
  branch : ∀ i j, f i = f j → ∀ tag, (original.branch i tag).rename f = (original.branch j tag).rename f

/-- The layout of a single pair merge. After temporary renumbering the
merged pair is last. The target may use any numbering. -/
structure MergeLayout (K : Nat) where
  source : Fin (K + 2) ≃ Fin (K + 2)
  target : Fin (K + 1) ≃ Fin (K + 1)

def MergeLayout.rowMap (layout : MergeLayout K) (i : Fin (K + 2)) : Fin (K + 1) :=
  layout.target.symm (foldLastIndex K (layout.source i))

/-- Use the first of the two final phases for the merged row. -/
def MergeLayout.pick (layout : MergeLayout K) (j : Fin (K + 1)) : Fin (K + 2) :=
  layout.source.symm (layout.target j).castSucc

/-- The literal table computed from the original rows and representatives
for the current classes. -/
def quotientBy (original : NTable N) (f : Fin (N + 1) → Fin (K + 1))
    (pick : Fin (K + 1) → Fin (N + 1)) : NTable K where
  start := f original.start
  label j := original.label (pick j)
  branch j tag := (original.branch (pick j) tag).rename f

/-- Each stage supplies a layout and checks the resulting cumulative map
directly on the original rows. No intermediate tables are supplied. -/
inductive MergeSchedule (original : NTable N) :
    (K : Nat) → (Fin (N + 1) → Fin (K + 1)) → Type
  | done : MergeSchedule original N id
  | merge {K : Nat} {f : Fin (N + 1) → Fin (K + 2)}
      (before : MergeSchedule original (K + 1) f) (layout : MergeLayout K)
      (check : RowsAgree original (layout.rowMap ∘ f)) :
      MergeSchedule original K (layout.rowMap ∘ f)

namespace MergeSchedule

variable {original : NTable N}

/-- Select an original representative by reading the layouts backwards. -/
def pick : ∀ {K : Nat} {f : Fin (N + 1) → Fin (K + 1)},
    MergeSchedule original K f → Fin (K + 1) → Fin (N + 1)
  | _, _, .done => id
  | _, _, .merge before layout _ => pick before ∘ layout.pick

/-- The computed intermediate table after the given prefix of a schedule. -/
def output {f : Fin (N + 1) → Fin (K + 1)} (schedule : MergeSchedule original K f) : NTable K :=
  original.quotientBy f schedule.pick

end MergeSchedule
end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable
