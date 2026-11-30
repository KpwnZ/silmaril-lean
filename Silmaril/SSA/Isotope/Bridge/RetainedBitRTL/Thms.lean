module

public import Silmaril.SSA.Isotope.Bridge.RetainedBitRTL.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.WeakTree.Source.Institution.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.RetainedBitRTL.Execution

/-! # Mutable RTL and retained-Bit state passing -/

public section

namespace Silmaril.Isotope.Bridge.RetainedBitRTL

open Silmaril.Elgot.ITree (HasTrace TraceLE)
open Silmaril.Logic.ITree
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check (Witness)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source

variable {K L m : Nat}

theorem admit_sound {g : Graph K m} {t : TableRTL K m} (h : admit? g = some t) :
    t.written = g :=
  Proofs.admit_sound h

theorem admit_written (t : TableRTL K m) : admit? t.written = some t :=
  Proofs.admit_written t

/-- Both runs start at the actual written entry. Equality of the weak trees
preserves pending requests as well as all completed exchanges and returns. -/
theorem run_eq_lower {g : Graph K m} {t : TableRTL K m} (h : admit? g = some t) (b : Bool) :
    run g b = Source.runAt t.lower t.lower.start b :=
  (admit_sound h) ▸ Proofs.square t b

/-- The existing handled-trace target receives literally the same sentence
from the mutable CFGs and from their state-passing translation. -/
theorem translate_eq_lower {g : Graph K m} {h : Graph L m}
    {t : TableRTL K m} {u : TableRTL L m}
    (left : admit? g = some t) (right : admit? h = some u) (b : Bool) :
    translate g h b = Source.Handled.translate ⟨m, K+m, L+m, t.lower, u.lower⟩ b := by
  simp only [translate, Source.Handled.translate, run_eq_lower left, run_eq_lower right]

theorem check_iff_traceLE (t : TableRTL K m) (u : TableRTL L m) :
    t.check u = true ↔ ∀ b, TraceLE (run t.written b) (run u.written b) := by
  simpa only [TableRTL.check, Proofs.square] using Source.sourceIncluded_iff_traceLE t.lower u.lower

theorem compare_eq_of_admit {g : Graph K m} {h : Graph L m}
    {t : TableRTL K m} {u : TableRTL L m}
    (left : admit? g = some t) (right : admit? h = some u) :
    compare? g h = some (t.check u) := by
  unfold compare?
  rw [left, right]
  rfl

theorem compare_iff_traceLE {g : Graph K m} {h : Graph L m}
    {t : TableRTL K m} {u : TableRTL L m}
    (left : admit? g = some t) (right : admit? h = some u) :
    compare? g h = some true ↔ ∀ b, TraceLE (run g b) (run h b) := by
  rw [compare_eq_of_admit left right, Option.some.injEq, ← admit_sound left, ← admit_sound right]
  exact check_iff_traceLE t u

/-- The worklist decides refinement for the shared handlers of the existing
trace institution, including its all-replies model. -/
theorem compare_iff_valid {g : Graph K m} {h : Graph L m}
    {t : TableRTL K m} {u : TableRTL L m}
    (left : admit? g = some t) (right : admit? h = some u) :
    compare? g h = some true ↔ ∀ M : Model.{0,0} Source.Handled.signature.toSignature,
      ∀ b, TraceInstitution.Sat M (translate g h b) := by
  rw [compare_eq_of_admit left right, Option.some.injEq]
  simpa only [translate_eq_lower left right, TableRTL.check,
    Institution.check] using
    Source.Handled.check_iff_translation_valid ⟨m, K+m, L+m, t.lower, u.lower⟩

/-- An exact finite witness at the original graphs, before any CFG lowering. -/
theorem counterexample_trace {g : Graph K m} {h : Graph L m}
    {t : TableRTL K m} {u : TableRTL L m} {w : Witness m}
    (left : admit? g = some t) (right : admit? h = some u) (found : t.counterexample u = some w) :
    HasTrace (run g w.input) (trace w.word w.observation.outcome) ∧
      ¬ HasTrace (run h w.input) (trace w.word w.observation.outcome) := by
  rw [run_eq_lower left, run_eq_lower right]
  exact Source.sourceCounterexample_trace found

end Silmaril.Isotope.Bridge.RetainedBitRTL
