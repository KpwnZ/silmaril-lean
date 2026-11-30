module

public import Silmaril.SSA.Isotope.Bridge.RetainedBitRTL.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.WeakTree.Source.Institution.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.RetainedBitRTL.Execution
import Silmaril.Proofs.SSA.Isotope.Bridge.RetainedBitRTL.Reverse

/-! # Mutable RTL and retained-Bit state passing -/

public section

namespace Silmaril.Isotope.Bridge.RetainedBitRTL

open Silmaril.Elgot.ITree (HasTrace TraceLE)
open Silmaril.Logic.ITree
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check (Witness)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement (sourceIncluded)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source

open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles (Table)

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

/-- The validator recognizes the direct state-passing spellings of the
forwarding and request rows admitted by this RTL fragment. -/
theorem raise_iff {t : Table K m} {r : TableRTL K m} :
    raise? t = some r ↔ r.direct = t :=
  ⟨Proofs.raise_sound, fun eq => eq ▸ Proofs.raise_direct r⟩

/-- A successful reverse produces a literal graph admitted by the mutable
RTL fragment, with the same source rows and actual start. -/
theorem raiseGraph_admits {t : Table K m} {g : Graph K m} (h : raiseGraph? t = some g) :
    ∃ r, admit? g = some r ∧ r.direct = t := by
  cases found : raise? t with
  | none => simp [raiseGraph?, found] at h
  | some r =>
    have eq : r.written = g := by simpa [raiseGraph?, found] using h
    exact ⟨r, eq ▸ admit_written r, raise_iff.mp found⟩

/-- Read the actual source table directly, with the same Bit and four replies. -/
theorem run_eq_raised {t : Table K m} {r : TableRTL K m} (h : raise? t = some r) (b : Bool) :
    run r.written b = Source.runAt t t.start b :=
  (raise_iff.mp h) ▸ Proofs.direct_square r b

theorem raiseGraph_run {t : Table K m} {g : Graph K m} (h : raiseGraph? t = some g) (b : Bool) :
    run g b = Source.runAt t t.start b := by
  obtain ⟨r, admission, direct⟩ := raiseGraph_admits h
  rw [← admit_sound admission, ← direct]
  exact Proofs.direct_square r b

/-- The SSA round trip preserves the original run at both written entries,
even though the re-lowered table has pure relays for its outward positions. -/
theorem lower_raised_run {t : Table K m} {r : TableRTL K m}
    (h : raise? t = some r) (b : Bool) :
    Source.runAt r.lower r.lower.start b = Source.runAt t t.start b :=
  (run_eq_lower (admit_written r) b).symm.trans (run_eq_raised h b)

/-- The reverse accepts the output of the forward translation, including
its allocated pure outward relays. -/
theorem lower_raises (t : TableRTL K m) : ∃ r, raise? t.lower = some r :=
  Proofs.lower_raises t

/-- The RTL round trip preserves the run of the admitted original graph. -/
theorem raise_lowered_run {g : Graph K m} {t : TableRTL K m} {r : TableRTL (K+m) m}
    (admission : admit? g = some t) (readback : raise? t.lower = some r) (b : Bool) :
    run g b = run r.written b :=
  (run_eq_lower admission b).trans (run_eq_raised readback b).symm

/-- Run the two existing directional checkers on the original SSA pair and
its admitted RTL translation. Their executable answers coincide. -/
theorem compare_raised {t : Table K m} {u : Table L m}
    {r : TableRTL K m} {s : TableRTL L m}
    (left : raise? t = some r) (right : raise? u = some s) :
    compare? r.written s.written = some (sourceIncluded t u) := by
  rw [compare_eq_of_admit (admit_written r) (admit_written s)]
  congr 1
  exact Bool.eq_iff_iff.mpr ((check_iff_traceLE r s).trans (by
    simp only [run_eq_raised left, run_eq_raised right, Source.sourceIncluded_iff_traceLE]))

/-- The same worklist compares a written SSA input against a native RTL
input, preserving the direction of inclusion. -/
theorem check_ssa_rtl {u : Table L m} {r : TableRTL L m} (right : raise? u = some r) (t : Table K m) :
    sourceIncluded t u = true ↔ ∀ b, TraceLE (Source.runAt t t.start b) (run r.written b) := by
  simp only [run_eq_raised right, Source.sourceIncluded_iff_traceLE]

theorem check_rtl_ssa {t : Table K m} {r : TableRTL K m} (left : raise? t = some r) (u : Table L m) :
    sourceIncluded t u = true ↔ ∀ b, TraceLE (run r.written b) (Source.runAt u u.start b) := by
  simp only [run_eq_raised left, Source.sourceIncluded_iff_traceLE]

end Silmaril.Isotope.Bridge.RetainedBitRTL
