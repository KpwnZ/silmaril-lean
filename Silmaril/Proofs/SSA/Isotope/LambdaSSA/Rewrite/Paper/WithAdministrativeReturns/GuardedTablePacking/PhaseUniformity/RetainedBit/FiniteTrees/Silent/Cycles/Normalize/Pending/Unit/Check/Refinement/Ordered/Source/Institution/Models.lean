module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Source.Institution.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Source.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Source.Institution.Syntax
import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Erasure.InstructionMap.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source.Institution

theorem reduct_id_proof (M : Model) : M.reduct id = M := by
  have map_eq : opcodeMap id = id := by funext op; cases op; rfl
  cases M with
  | @mk F monad lawful iteration elgot order bottom mono least I =>
    cases I
    simp only [Model.reduct, map_eq, Function.comp_id]

theorem reduct_comp_proof (f g : Bool → Bool) (M : Model) :
    M.reduct (g ∘ f) = (M.reduct g).reduct f := by
  have map_eq : opcodeMap (g ∘ f) = opcodeMap g ∘ opcodeMap f := by funext op; cases op; rfl
  cases M
  simp only [Model.reduct, map_eq, Function.comp_assoc]

theorem evaluate_map_proof (f : Bool → Bool) (M : Model) {K m : Nat}
    (t : Table K m) (i : Fin (K+1)) (q : Bool) :
    M.interpretation.evaluate ((mapTable f t).enter i) q =
      (M.reduct f).interpretation.evaluate (t.enter i) q := by
  rw [enter_map_proof, Interpretation.evaluate, Interpretation.evaluate, Semantics.Erasure.region_mapInstr]
  rfl

theorem satisfaction_proof (f : Bool → Bool) (M : Model) (s : Sentence) :
    Satisfies M (s.map f) ↔ Satisfies (M.reduct f) s := by
  unfold Satisfies Sentence.map Table.source
  exact forall_congr' fun q => by
    rw [show (mapTable f s.left).start = s.left.start from rfl,
      show (mapTable f s.right).start = s.right.start from rfl, evaluate_map_proof, evaluate_map_proof]
    rfl

theorem compiled_satisfaction_proof (M : Model) (s : Sentence) :
    CompiledSatisfies M s ↔ Satisfies M s := by
  unfold CompiledSatisfies Satisfies Table.source
  exact forall_congr' fun q => by
    rw [compile_evaluate M.interpretation s.left s.left.start q,
      compile_evaluate M.interpretation s.right s.right.start q]

theorem all_models_iff_proof (s : Sentence) :
    (∀ M, Satisfies M s) ↔ ValidInBottomModels s.left s.right := by
  constructor
  · intro valid F monad lawful iteration elgot order bottom mono least I q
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
        interpretation := I }
    exact valid model q
  · intro valid M
    exact valid M.carrier M.bind_mono M.least_iteration M.interpretation

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source.Institution
