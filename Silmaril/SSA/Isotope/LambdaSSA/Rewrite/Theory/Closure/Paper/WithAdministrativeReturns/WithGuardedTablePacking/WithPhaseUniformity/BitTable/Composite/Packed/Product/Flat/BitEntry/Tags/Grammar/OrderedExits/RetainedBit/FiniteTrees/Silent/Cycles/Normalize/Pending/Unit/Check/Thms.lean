module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Thms

import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Correctness
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Witness

/-! # Checked finite comparison

The executable checker starts with the two actual public selectors.
It discharges matching spins and exact ordered returns immediately.
Each request pair enters the visited set at most once, after checking
opcode and query. That expansion schedules all four reply pairs.

There are two initial obligations and at most four more for each
position in the finite request product. Acceptance gives a closed
relation whose reachable part supplies the existing common-graph
replay. Conversely, observation equality matches each reached
action and proves that the finite fuel bound suffices.

On rejection the same worklist returns an input, a completed
exchange word, and a pending tag or ordered return present on
exactly one side. The fuel invariant also rules out exhaustion
on rejected inputs.

The inputs are literal `UnitTable` values and their selectors.
The original retained-Bit outlining theorem still uses classical
silent-orbit classification and classical reindexing of active rows.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check

open OrderedExits (Bits)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {N M m : Nat} {g : UnitTable N m} {h : UnitTable M m}
  {a : Bool → ResidualAction N m} {b : Bool → ResidualAction M m}

theorem compare_eq_true_iff_observe :
    compare g h a b = true ↔ ∀ q, observe (g.enter a) q = observe (h.enter b) q :=
  compare_observe_proof

theorem compare_eq_true_iff_replay :
    compare g h a b = true ↔ WithPhaseUniformity.Eqv false [Bit] (g.enter a) (h.enter b) (Bits m) :=
  compare_eq_true_iff_observe.trans unit_observe_eq_iff_replay

theorem compare_eq_true_iff_valid :
    compare g h a b = true ↔ Valid (g.enter_typed a).hasType (h.enter_typed b).hasType :=
  compare_eq_true_iff_observe.trans unit_observe_eq_iff_valid

/-- Every rejection returns a distinguishing finite observation. -/
theorem compare_eq_false_iff_counterexample :
    compare g h a b = false ↔ ∃ w, counterexample g h a b = some w ∧ w.Distinguishes g h a b :=
  rejection_witness_proof g h a b

theorem counterexample_sound {w : Witness m} (found : counterexample g h a b = some w) :
    w.Distinguishes g h a b :=
  witness_sound_proof g h a b found

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check
