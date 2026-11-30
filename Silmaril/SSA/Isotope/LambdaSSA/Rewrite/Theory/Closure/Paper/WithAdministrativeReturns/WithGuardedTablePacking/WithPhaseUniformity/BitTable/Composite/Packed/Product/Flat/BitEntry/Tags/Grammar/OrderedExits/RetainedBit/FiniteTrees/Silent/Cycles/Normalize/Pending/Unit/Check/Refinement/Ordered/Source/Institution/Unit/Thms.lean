module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Source.Institution.Unit.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Source.Institution.Unit.Evaluation

/-! # Unit-table satisfaction and opcode transport

The room remembers a pair of literal Unit presentations up to native replay.
Opcodes are relabelled on the literal rows. Reduct and satisfaction are the
existing pointed Kleisli operations of the source refinement institution.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source.Institution.Unit

open CategoryTheory
open Silmaril.Logic.Institution (Room Inst)

variable {m : Nat}

theorem evaluate_replay (M : Model) {p r : Outline.Compiled m} (replay : Replays p r) (q : Bool) :
    evaluate M p q = evaluate M r q :=
  evaluate_replay_proof M replay q

theorem evaluate_tagged (p : Outline.Compiled m) (q : Bool) :
    evaluate taggedModel p q = observe p.enter q :=
  evaluate_tagged_proof p q

theorem replay_of_tagged_eq {p r : Outline.Compiled m} (same : ∀ q, evaluate taggedModel p q = evaluate taggedModel r q) :
    Replays p r :=
  unit_observe_eq_iff_replay.1 fun q =>
    (evaluate_tagged p q).symm.trans ((same q).trans (evaluate_tagged r q))

theorem evaluate_map (f : Bool → Bool) (M : Model) (p : Outline.Compiled m) (q : Bool) :
    evaluate M (mapPresentation f p) q = evaluate (M.reduct f) p q :=
  evaluate_map_proof f M p q

theorem map_replay (f : Bool → Bool) {p r : Outline.Compiled m} (h : Replays p r) :
    Replays (mapPresentation f p) (mapPresentation f r) :=
  replay_of_tagged_eq fun q =>
    (evaluate_map f taggedModel p q).trans
      ((evaluate_replay (taggedModel.reduct f) h q).trans (evaluate_map f taggedModel r q).symm)

@[simp] theorem mapPresentation_id (p : Outline.Compiled m) : mapPresentation id p = p := by
  cases p with
  | mk n g a => cases g; rfl

theorem mapPresentation_comp (f g : Bool → Bool) (p : Outline.Compiled m) :
    mapPresentation (g ∘ f) p = mapPresentation g (mapPresentation f p) := rfl

@[expose] def mapClass (f : Bool → Bool) (p : Quotient (replaySetoid m)) : Quotient (replaySetoid m) :=
  Quotient.map (mapPresentation f) (fun _ _ h => map_replay f h) p

@[expose] def Sentence.map (s : Sentence) (f : Bool → Bool) : Sentence :=
  ⟨s.exits, mapClass f s.left, mapClass f s.right⟩

theorem LiteralSentence.map_toSentence (s : LiteralSentence) (f : Bool → Bool) :
    (s.map f).toSentence = s.toSentence.map f := rfl

@[simp] theorem Sentence.map_id (s : Sentence) : s.map id = s := by
  cases s with
  | mk m l r =>
    refine Quotient.inductionOn₂ l r ?_
    intro p q
    exact congrArg₂ (Sentence.mk m) (congrArg Quotient.mk'' (mapPresentation_id p))
      (congrArg Quotient.mk'' (mapPresentation_id q))

theorem Sentence.map_comp (f g : Bool → Bool) (s : Sentence) :
    s.map (g ∘ f) = (s.map f).map g := by
  cases s with
  | mk m l r =>
    refine Quotient.inductionOn₂ l r ?_
    intro p q
    rfl

@[expose] noncomputable def evaluateClass (M : Model) (p : Quotient (replaySetoid m)) (q : Bool) :
    M.carrier TwoExitPoll.Result :=
  Quotient.lift (fun k => evaluate M k q) (fun _ _ h => evaluate_replay M h q) p

@[expose] def Satisfies (M : Model) (s : Sentence) : Prop :=
  ∀ q, evaluateClass M s.left q ≤ evaluateClass M s.right q

@[expose] def Valid (s : Sentence) : Prop := ∀ M, Satisfies M s

/-- Every typed request interpretation extends to a compatible source
model, so the room's literal validity has exactly the #6500 quantifiers. -/
theorem literal_valid_iff (s : LiteralSentence) :
    Valid s.toSentence ↔ Ordered.ValidInBottomModels s.left.table s.right.table s.left.select s.right.select :=
  literal_models_iff_proof s

theorem LiteralSentence.check_iff_valid (s : LiteralSentence) :
    s.check = true ↔ Valid s.toSentence :=
  included_eq_true_iff_valid.trans (literal_valid_iff s).symm

theorem evaluateClass_map (M : Model) (f : Bool → Bool) (p : Quotient (replaySetoid m)) (q : Bool) :
    evaluateClass M (mapClass f p) q = evaluateClass (M.reduct f) p q :=
  Quotient.inductionOn p (fun k => evaluate_map f M k q)

theorem satisfaction (f : Bool → Bool) (M : Model) (s : Sentence) :
    Satisfies M (s.map f) ↔ Satisfies (M.reduct f) s := by
  unfold Satisfies
  exact forall_congr' fun q => by
    change (evaluateClass M (mapClass f s.left) q ≤ evaluateClass M (mapClass f s.right) q) ↔ _
    rw [evaluateClass_map, evaluateClass_map]
    rfl

@[expose] def room : Room.{0,1,1} where
  Sen := Sentence
  Mod := Cat.of (Discrete Model)
  Sat M s := Satisfies M.as s

@[expose] def corridor (f : Bool → Bool) : room ⟶ room where
  sen s := s.map f
  mod := Institution.reductFunctor f
  sat M s := satisfaction f M.as s

@[expose] def roomFunctor : Signature ⥤ Room.{0,1,1} where
  obj _ := room
  map f := corridor f
  map_id _ := Room.hom_ext (funext Sentence.map_id) Institution.reductFunctor_id
  map_comp f g := Room.hom_ext (funext (Sentence.map_comp f g)) (Institution.reductFunctor_comp f g)

@[expose] def institution : Inst.{0,0,0,1,1} := ⟨Signature, roomFunctor⟩

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source.Institution.Unit
