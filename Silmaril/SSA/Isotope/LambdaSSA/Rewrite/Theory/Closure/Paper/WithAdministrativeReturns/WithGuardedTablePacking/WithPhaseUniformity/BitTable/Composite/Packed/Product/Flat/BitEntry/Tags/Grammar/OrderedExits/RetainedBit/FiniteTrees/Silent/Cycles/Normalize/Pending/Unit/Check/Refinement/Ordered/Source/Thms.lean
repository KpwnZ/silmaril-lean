module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Source.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Outline.Thms
public import Silmaril.Semantics.NondeterministicTrace.Approximation.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Source

/-! # Ordered refinement at the written CFGs

Executable compilation supplies literal replay at any original header.
The canonical lawful Elgot Kleisli interpretation has the shared tensor
and central unit required by replay soundness. Exact primitive erasure
supplies typing coherence and identifies the resulting ordered observations.
The pointwise model order and bottom-unfolding hypothesis are used only
for the directional Unit-table comparison.

Any compatible erased interpretation can use the compiler square, and
every typed request admits the canonical compatible erasure. This gives
the same validity criterion at both actual public entries. The existing
tagged observer is included in this class and interprets the checker
witness at the written endpoints.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source

open Silmaril.Elgot (Iterate LawfulElgotMonad)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open Paper.WithCaseBind.BitQuery.RequestTree (Word)

variable {K L m : Nat}

/-- The executable compiler commutes with actual evaluation at any
original header and either constructor input. -/
theorem compile_evaluate {F : Type → Type} [Monad F] [LawfulMonad F] [Iterate F] [LawfulElgotMonad F]
    (I : Interpretation F) (t : Table K m) (i : Fin (K+1)) (q : Bool) :
    I.evaluate (t.enter i) q = denote I.request (Outline.compile t i).table ((Outline.compile t i).select q) :=
  compile_evaluate_proof I t i q

theorem compile_valid_iff (t : Table K m) (u : Table L m) :
    ValidInBottomModels t u ↔
      Ordered.ValidInBottomModels (Outline.compile t t.start).table (Outline.compile u u.start).table
        (Outline.compile t t.start).select (Outline.compile u u.start).select :=
  compile_valid_iff_proof t u

theorem sourceIncluded_eq_true_iff_valid (t : Table K m) (u : Table L m) :
    sourceIncluded t u = true ↔ ValidInBottomModels t u :=
  Ordered.included_eq_true_iff_valid.trans (compile_valid_iff t u).symm

theorem tagged_evaluate (r : Region Instr) (q : Bool) :
    tagged.evaluate r q = observe r q := by rfl

theorem sourceCounterexample_tagged_not_le {t : Table K m} {u : Table L m} {w : Witness m}
    (found : sourceCounterexample t u = some w) :
    let _ := Tagged.outcomeOrder Word RequestTag
    ¬ tagged.evaluate t.source w.input ≤ tagged.evaluate u.source w.input :=
  counterexample_tagged_proof found

theorem sourceCounterexample_invalid {t : Table K m} {u : Table L m} {w : Witness m}
    (found : sourceCounterexample t u = some w) : ¬ ValidInBottomModels t u :=
  counterexample_invalid_proof found

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source
