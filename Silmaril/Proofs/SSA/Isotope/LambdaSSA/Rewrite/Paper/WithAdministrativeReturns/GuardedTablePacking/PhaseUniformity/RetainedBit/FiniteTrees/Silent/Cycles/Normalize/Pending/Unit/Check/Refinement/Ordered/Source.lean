module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Source.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Outline.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedReflection.Prefix.Thms
public import Silmaril.Semantics.NondeterministicTrace.Approximation.Defs
import Silmaril.Semantics.NondeterministicTrace.Approximation.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source

open Silmaril.Elgot (Iterate LawfulElgotMonad)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open Paper.WithCaseBind.BitQuery.RequestTree (Word)

variable {F : Type → Type} [Monad F] [LawfulMonad F] [Iterate F] [LawfulElgotMonad F]
  {K L m : Nat}

theorem compile_evaluate_proof (I : Interpretation F) (t : Table K m) (i : Fin (K+1)) (q : Bool) :
    I.evaluate (t.enter i) q = denote I.request (Outline.compile t i).table ((Outline.compile t i).select q) := by
  let c := Outline.compile t i
  have valid : Valid (t.enter_typed i).hasType (c.table.enter_typed c.select).hasType :=
    WithPhaseUniformity.valid_of_eqv false (Outline.compile_replay t i) _ _
  exact (NTable.OrderedReflection.erased_eq_of_valid_requests valid q
    I.request I.raw I.badTerm I.badRegion I.compatible).trans
    (denote_eq_erased I.request I.raw I.badTerm I.badRegion I.compatible c.table c.select q)

theorem compile_valid_iff_proof (t : Table K m) (u : Table L m) :
    ValidInBottomModels t u ↔
      Ordered.ValidInBottomModels (Outline.compile t t.start).table (Outline.compile u u.start).table
        (Outline.compile t t.start).select (Outline.compile u u.start).select := by
  constructor
  · intro sourceValid M monad lawful iteration elgot order bot mono least request q
    let I := Interpretation.ofRequest request ⊥ ⊥
    have le := sourceValid M mono least I q
    change I.evaluate (t.enter t.start) q ≤ I.evaluate (u.enter u.start) q at le
    rw [compile_evaluate_proof I t t.start q, compile_evaluate_proof I u u.start q] at le
    exact le
  · intro compiledValid M monad lawful iteration elgot order bot mono least I q
    change I.evaluate (t.enter t.start) q ≤ I.evaluate (u.enter u.start) q
    rw [compile_evaluate_proof I t t.start q, compile_evaluate_proof I u u.start q]
    exact compiledValid M mono least I.request q

theorem counterexample_tagged_proof {t : Table K m} {u : Table L m} {w : Witness m}
    (found : sourceCounterexample t u = some w) :
    let _ := Tagged.outcomeOrder Word RequestTag
    ¬ tagged.evaluate t.source w.input ≤ tagged.evaluate u.source w.input := by
  obtain ⟨left, separates⟩ := sourceCounterexample_sound found
  simp only [Witness.DistinguishesRegions, left, ↓reduceIte] at separates
  exact fun below => separates.2 (below separates.1)

theorem counterexample_invalid_proof {t : Table K m} {u : Table L m} {w : Witness m}
    (found : sourceCounterexample t u = some w) : ¬ ValidInBottomModels t u := by
  let _ := Tagged.outcomeOrder Word RequestTag
  let _ := Tagged.outcomeBot Word RequestTag
  intro valid
  exact counterexample_tagged_proof found
    (valid Trace Tagged.outcome_bind_monotone Tagged.outcome_bottom_iteration tagged w.input)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source
