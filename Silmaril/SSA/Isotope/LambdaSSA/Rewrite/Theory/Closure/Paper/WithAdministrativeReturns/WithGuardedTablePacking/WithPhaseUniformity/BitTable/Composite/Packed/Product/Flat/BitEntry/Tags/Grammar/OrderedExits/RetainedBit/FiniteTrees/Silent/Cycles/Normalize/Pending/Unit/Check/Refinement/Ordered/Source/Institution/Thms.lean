module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Source.Institution.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Source.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.InstructionMap.Thms
public import Silmaril.Semantics.NondeterministicTrace.Approximation.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Source.Institution.Syntax
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Source.Institution.Models

/-! # The retained-Bit refinement institution

The one-object signature category has all maps of the two opcodes.
The sentence translation changes only requests in the literal written CFGs.
Model reduct precomposes both primitive interpretations and retains the
order and iteration. Satisfaction commutes with these reducts in each
model. The source checker decides validity over the entire model room.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source.Institution

open CategoryTheory
open Silmaril.Logic.Institution (Room Inst)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open Paper.WithCaseBind.BitQuery.RequestTree (Word)

theorem enter_map (f : Bool → Bool) {K m : Nat} (t : Table K m) (i : Fin (K+1)) :
    (mapTable f t).enter i = (t.enter i).mapInstr (opcodeMap f) :=
  enter_map_proof f t i

theorem source_map (f : Bool → Bool) {K m : Nat} (t : Table K m) :
    (mapTable f t).source = t.source.mapInstr (opcodeMap f) :=
  enter_map f t t.start

@[simp] theorem Sentence.map_id (s : Sentence) : s.map id = s :=
  sentence_map_id_proof s

theorem Sentence.map_comp (f g : Bool → Bool) (s : Sentence) :
    s.map (g ∘ f) = (s.map f).map g :=
  sentence_map_comp_proof f g s

@[simp] theorem Model.reduct_id (M : Model) : M.reduct id = M := reduct_id_proof M

theorem Model.reduct_comp (f g : Bool → Bool) (M : Model) :
    M.reduct (g ∘ f) = (M.reduct g).reduct f :=
  reduct_comp_proof f g M

theorem evaluate_map (f : Bool → Bool) (M : Model) {K m : Nat}
    (t : Table K m) (i : Fin (K+1)) (q : Bool) :
    M.interpretation.evaluate ((mapTable f t).enter i) q =
      (M.reduct f).interpretation.evaluate (t.enter i) q :=
  evaluate_map_proof f M t i q

theorem satisfaction (f : Bool → Bool) (M : Model) (s : Sentence) :
    Satisfies M (s.map f) ↔ Satisfies (M.reduct f) s :=
  satisfaction_proof f M s

/-- The compiler preserves the exact satisfaction comparison in each model. -/
theorem compiled_satisfaction (M : Model) (s : Sentence) :
    CompiledSatisfies M s ↔ Satisfies M s :=
  compiled_satisfaction_proof M s

theorem check_eq_true_iff_valid (s : Sentence) : check s = true ↔ Valid s :=
  (sourceIncluded_eq_true_iff_valid s.left s.right).trans (all_models_iff_proof s).symm

/-- Validity after changing signature quantifies over all target reducts. -/
theorem valid_map_iff_reducts (f : Bool → Bool) (s : Sentence) :
    Valid (s.map f) ↔ ∀ M : Model, Satisfies (M.reduct f) s :=
  forall_congr' fun M => satisfaction f M s

theorem Valid.map {s : Sentence} (h : Valid s) (f : Bool → Bool) : Valid (s.map f) :=
  (valid_map_iff_reducts f s).2 fun M => h (M.reduct f)

theorem check_map {s : Sentence} (h : check s = true) (f : Bool → Bool) : check (s.map f) = true :=
  (check_eq_true_iff_valid _).2 (((check_eq_true_iff_valid s).1 h).map f)

/-- The existing tagged observer, with the same pointed iteration used in
the source checker theorem. -/
@[expose] noncomputable def taggedModel : Model where
  carrier := Trace
  monad := inferInstance
  lawful := inferInstance
  iteration := inferInstance
  elgot := inferInstance
  order := Tagged.outcomeOrder Word RequestTag
  bottom := Tagged.outcomeBot Word RequestTag
  bind_mono := Tagged.outcome_bind_monotone
  least_iteration := Tagged.outcome_bottom_iteration
  interpretation := tagged

theorem check_counterexample {s : Sentence} {w : Witness s.exits}
    (found : sourceCounterexample s.left s.right = some w) : ¬Satisfies taggedModel s :=
  fun sat => sourceCounterexample_tagged_not_le found (sat w.input)

@[expose] def corridor (f : Bool → Bool) : room ⟶ room where
  sen s := s.map f
  mod := reductFunctor f
  sat M s := satisfaction f M.as s

theorem reductFunctor_id : reductFunctor id = 𝟭 room.Mod :=
  CategoryTheory.Functor.ext fun (M : Discrete Model) => congrArg Discrete.mk M.as.reduct_id

theorem reductFunctor_comp (f g : Bool → Bool) :
    reductFunctor (g ∘ f) = reductFunctor g ⋙ reductFunctor f :=
  CategoryTheory.Functor.ext fun (M : Discrete Model) => congrArg Discrete.mk (M.as.reduct_comp f g)

/-- The institution uses the repository's rooms and corridors. -/
@[expose] def roomFunctor : Signature ⥤ Room.{0,1,1} where
  obj _ := room
  map f := corridor f
  map_id _ := Room.hom_ext (funext Sentence.map_id) reductFunctor_id
  map_comp f g := Room.hom_ext (funext (Sentence.map_comp f g)) (reductFunctor_comp f g)

@[expose] def institution : Inst.{0,0,0,1,1} := ⟨Signature, roomFunctor⟩

theorem check_eq_true_iff_entails (s : Sentence) : check s = true ↔ room.Entails ∅ s := by
  rw [check_eq_true_iff_valid]
  exact ⟨fun h M _ => h M.as, fun h M => h (.mk M) (by simp)⟩

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source.Institution
