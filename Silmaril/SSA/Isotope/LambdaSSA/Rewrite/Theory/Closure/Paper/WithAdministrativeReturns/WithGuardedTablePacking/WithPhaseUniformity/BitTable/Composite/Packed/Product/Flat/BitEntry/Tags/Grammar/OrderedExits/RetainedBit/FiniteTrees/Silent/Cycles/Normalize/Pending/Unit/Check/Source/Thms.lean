module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Source.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Outline.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Source

/-! # Correctness at the original retained-Bit positional CFGs

Silent-orbit classification, request outlining, and positional trimming
produce the input to the finite Unit-table worklist. The compile replay
preserves both public Bits, full request operands, ordered exits, and spin.
The worklist's finite rejection witness therefore also separates the written CFGs.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Source

open OrderedExits (Bits)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K L m : Nat}

theorem compile_observe (t : Table K m) (q : Bool) :
    observe t.source q = observe (Outline.compile t t.start).enter q :=
  compile_observe_proof t q

theorem compare_eq_true_iff_observe (t : Table K m) (u : Table L m) :
    compare t u = true ↔ ∀ q, observe t.source q = observe u.source q :=
  compare_observe_proof t u

theorem compare_eq_true_iff_replay (t : Table K m) (u : Table L m) :
    compare t u = true ↔ WithPhaseUniformity.Eqv false [Bit] t.source u.source (Bits m) :=
  (compare_eq_true_iff_observe t u).trans (Outline.source_observe_eq_iff_replay t u)

/-- Validity is in the existing coherent shared-tensor, central-unit
strong Elgot Freyd models. -/
theorem compare_eq_true_iff_valid (t : Table K m) (u : Table L m) :
    compare t u = true ↔ Valid t.source_typed.hasType u.source_typed.hasType :=
  (compare_eq_true_iff_observe t u).trans (Outline.source_observe_eq_iff_valid t u)

theorem counterexample_sound {t : Table K m} {u : Table L m} {w : Witness m}
    (found : counterexample t u = some w) : w.DistinguishesRegions t.source u.source :=
  witness_sound_proof found

theorem compare_eq_false_iff_counterexample (t : Table K m) (u : Table L m) :
    compare t u = false ↔ ∃ w, counterexample t u = some w ∧ w.DistinguishesRegions t.source u.source :=
  rejection_witness_proof t u

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Source
