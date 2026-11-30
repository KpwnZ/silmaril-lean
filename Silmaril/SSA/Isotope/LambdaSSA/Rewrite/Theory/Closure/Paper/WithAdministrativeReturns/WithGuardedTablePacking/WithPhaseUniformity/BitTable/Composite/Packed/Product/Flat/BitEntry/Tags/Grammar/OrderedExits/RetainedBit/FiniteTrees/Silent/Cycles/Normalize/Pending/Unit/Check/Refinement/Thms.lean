module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Source.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Checker
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Correctness
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Observation

/-! # Observable refinement of retained-Bit tables

Inclusion at a normalized action has three cases. Left spin contributes no
observations. Left return requires the exact right ordinal and payload.
At a left request the empty word forces both operands to match, and a
completed exchange can be cancelled to compare its selected continuation.

The two public inputs share a finite set of checked request pairs. The
accepted certificate transfers any finite outcome by induction on the
number of exchanges. On rejection the worklist's synchronized path gives
an outcome of the left CFG absent from the right. All statements here use
the concrete operand-sensitive ordered observer.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement

variable {K L N M m : Nat} {g : UnitTable N m} {h : UnitTable M m}
  {a : Bool → ResidualAction N m} {b : Bool → ResidualAction M m}

theorem request_subset_iff_step (i : Fin N) (j : Fin M) :
    ActionSubset g h (.jump i.succ) (.jump j.succ) ↔
      g.opcode i = h.opcode j ∧ g.query i = h.query j ∧
        ∀ tag pl, ActionSubset g h (g.reply i tag pl) (h.reply j tag pl) :=
  request_subset_proof g h i j

theorem action_subset_iff (x : ResidualAction N m) (y : ResidualAction M m) :
    ActionSubset g h x y ↔
      ActionRefines (fun i j => g.opcode i = h.opcode j ∧ g.query i = h.query j ∧
        ∀ tag pl, ActionSubset g h (g.reply i tag pl) (h.reply j tag pl)) x y :=
  action_subset_proof g h x y

/-- Acceptance supplies a single directed simulation for both input selectors. -/
theorem accepted_simulation (ok : included g h a b = true) :
    ∃ R : Fin N → Fin M → Prop, (∀ q, ActionRefines R (a q) (b q)) ∧
      ∀ i j, R i j → g.opcode i = h.opcode j ∧ g.query i = h.query j ∧
        ∀ tag pl, ActionRefines R (g.reply i tag pl) (h.reply j tag pl) :=
  accepted_simulation_proof g h a b ok

theorem included_eq_true_iff :
    included g h a b = true ↔ ∀ q, (observe (g.enter a) q).outcomes ⊆ (observe (h.enter b) q).outcomes :=
  included_iff_proof g h a b

theorem included_eq_false_iff_counterexample :
    included g h a b = false ↔ ∃ w, counterexample g h a b = some w ∧ w.onLeft = true ∧
      w.Distinguishes g h a b :=
  rejection_proof g h a b

theorem counterexample_sound {w : Witness m} (found : counterexample g h a b = some w) :
    w.onLeft = true ∧ w.Distinguishes g h a b :=
  witness_proof g h a b found

theorem sourceIncluded_eq_true_iff (t : Table K m) (u : Table L m) :
    sourceIncluded t u = true ↔ ∀ q, (observe t.source q).outcomes ⊆ (observe u.source q).outcomes :=
  source_included_proof t u

theorem sourceCounterexample_sound {t : Table K m} {u : Table L m} {w : Witness m}
    (found : sourceCounterexample t u = some w) :
    w.onLeft = true ∧ w.DistinguishesRegions t.source u.source :=
  source_witness_proof found

theorem sourceIncluded_eq_false_iff_counterexample (t : Table K m) (u : Table L m) :
    sourceIncluded t u = false ↔ ∃ w, sourceCounterexample t u = some w ∧ w.onLeft = true ∧
      w.DistinguishesRegions t.source u.source :=
  source_rejection_proof t u

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement
