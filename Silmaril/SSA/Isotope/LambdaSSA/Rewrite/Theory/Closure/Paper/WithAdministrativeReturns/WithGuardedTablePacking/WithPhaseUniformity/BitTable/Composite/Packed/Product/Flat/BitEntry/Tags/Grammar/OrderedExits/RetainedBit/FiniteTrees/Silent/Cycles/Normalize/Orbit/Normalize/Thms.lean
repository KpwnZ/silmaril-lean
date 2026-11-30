module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Orbit.Normalize.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Orbit.Normalize.Certificates
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Orbit.Normalize.Agreement

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles

open OrderedExits (Bits)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K m : Nat}

/-- The computed component contains exactly the infinite silent orbits,
including their finite lead-ins. -/
theorem Table.computedClosed_exact (t : Table K m) (s : State K) :
    t.computedClosed.marked s = true ↔ t.Diverges s :=
  computed_marks_proof t s

/-- Agreement with the least finite-distance rank of the original normalization. -/
theorem Table.computedHops_rank (t : Table K m) (c : Closed t)
    (marks : ∀ s, c.marked s = true ↔ t.Diverges s) :
    t.computedHops.rank = (c.ranked marks).rank :=
  computed_rank_agreement_proof c marks

/-- Every exact closed-component certificate and valid rank redirects to
the action identified by the scan. -/
theorem Closed.resolve_classifySilent {t : Table K m} (c : Closed t) (h : RankedHops c.row)
    (marks : ∀ s, c.marked s = true ↔ t.Diverges s) (s : State K) :
    h.resolve (c.index s) = (t.classifySilent s).target :=
  computed_target_agreement_proof c h marks s

theorem Table.computedAction_agrees (t : Table K m) (s : State K) :
    t.computedHops.resolve (t.computedClosed.index s) = t.computedAction s :=
  t.computedClosed.resolve_classifySilent t.computedHops t.computedClosed_exact s

theorem Table.computedRows_agree (t : Table K m) :
    t.computedHops.normalRows = t.computedRows :=
  computed_rows_agreement_proof t

theorem Table.computedNormalized_typed (t : Table K m) (i : Fin (K+1)) :
    ValueBranches [Bit] (t.computedNormalized i) (Bits m) :=
  selected_unit_typed _ _

theorem Table.computedNormalized_replay (t : Table K m) (i : Fin (K+1)) :
    WithPhaseUniformity.Eqv false [Bit] (t.enter i) (t.computedNormalized i) (Bits m) := by
  simpa only [RankedHops.normalized, Function.comp_def, t.computedRows_agree,
    t.computedAction_agrees, Table.computedNormalized] using t.computedClosed.normalize_replay t.computedHops i

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles
