module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Source.Institution.Unit.Defs
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedReflection.Prefix.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source.Institution.Unit

variable {m : Nat}

theorem evaluate_replay_proof (M : Model) {p r : Outline.Compiled m} (replay : Replays p r) (q : Bool) :
    evaluate M p q = evaluate M r q := by
  let I := M.interpretation
  have valid : _root_.Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Valid (p.table.enter_typed p.select).hasType (r.table.enter_typed r.select).hasType :=
    WithPhaseUniformity.valid_of_eqv false replay _ _
  have erased := NTable.OrderedReflection.erased_eq_of_valid_requests valid q
    I.request I.raw I.badTerm I.badRegion I.compatible
  rw [denote_eq_erased I.request I.raw I.badTerm I.badRegion I.compatible p.table p.select q,
    denote_eq_erased I.request I.raw I.badTerm I.badRegion I.compatible r.table r.select q] at erased
  exact erased

theorem evaluate_tagged_proof (p : Outline.Compiled m) (q : Bool) :
    evaluate taggedModel p q = observe p.enter q :=
  (selected_observe p.table.row p.select q).symm

theorem evaluate_map_proof (f : Bool → Bool) (M : Model) (p : Outline.Compiled m) (q : Bool) :
    evaluate M (mapPresentation f p) q = evaluate (M.reduct f) p q := by
  have body_eq : body M.interpretation.request (mapTable f p.table) =
      body (M.reduct f).interpretation.request p.table := by
    funext j
    induction j using Fin.cases <;> rfl
  change select (Silmaril.Elgot.iter (body M.interpretation.request (mapTable f p.table))) (p.select q) =
    select (Silmaril.Elgot.iter (body (M.reduct f).interpretation.request p.table)) (p.select q)
  rw [body_eq]
  rfl

theorem literal_models_iff_proof (s : LiteralSentence) :
    (∀ (M : Model) q, evaluate M s.left q ≤ evaluate M s.right q) ↔
      Ordered.ValidInBottomModels s.left.table s.right.table s.left.select s.right.select := by
  constructor
  · intro valid F monad lawful iteration elgot order bottom mono least request q
    let model : Model :=
      { carrier := F
        monad := monad
        lawful := lawful
        iteration := iteration
        elgot := elgot
        order := order
        bottom := bottom
        bind_mono := mono
        least_iteration := least
        interpretation := Interpretation.ofRequest request ⊥ ⊥ }
    exact valid model q
  · intro valid M
    exact valid M.carrier M.bind_mono M.least_iteration M.interpretation.request

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source.Institution.Unit
