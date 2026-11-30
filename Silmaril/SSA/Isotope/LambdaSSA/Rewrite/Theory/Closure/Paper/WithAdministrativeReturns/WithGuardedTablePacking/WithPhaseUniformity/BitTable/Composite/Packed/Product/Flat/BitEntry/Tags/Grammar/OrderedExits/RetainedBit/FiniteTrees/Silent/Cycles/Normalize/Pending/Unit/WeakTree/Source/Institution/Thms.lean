module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.WeakTree.Source.Institution.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.WeakTree.Source.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Source.Institution.Thms
public import Silmaril.Logic.ITree.Institution.Trace.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.WeakTree.Source.Institution.Bridge

/-! # Institutional transport for retained-Bit handled traces

The target is the existing institution of weak-tree predicates. Each
written input yields one target sentence. Shared relational handlers
adapt at both actual entries. The target signature arrows support
opcode permutations and preserve the four typed replies.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree.Source.Handled

open CategoryTheory
open Silmaril.Elgot.ITree (TraceSignature TraceLE)
open Silmaril.Logic.ITree
open Check.Refinement.Ordered.Source.Institution (Sentence check)

universe w

theorem eventMap_injective (f : Bool → Bool) :
    Function.Injective (eventMap f).request ↔ Function.Injective f :=
  eventMap_injective_proof f

/-- A merging opcode map cannot be an arrow of this trace signature category. -/
theorem no_trace_arrow (f : Bool → Bool) (merges : ¬ Function.Injective f) :
    ¬ ∃ g : signature ⟶ signature, g.hom = eventMap f := by
  rintro ⟨g, eq⟩
  exact merges ((eventMap_injective f).1 (eq ▸ g.request_injective))

theorem opcodeMap_id : opcodeMap (Equiv.refl Bool) = 𝟙 signature :=
  opcodeMap_id_proof

theorem opcodeMap_comp (f g : Equiv.Perm Bool) :
    opcodeMap (g * f) = opcodeMap f ≫ opcodeMap g :=
  opcodeMap_comp_proof f g

/-- Include the opcode permutations in the original source signature category. -/
@[expose] def sourceSignatures :
    SingleObj (Equiv.Perm Bool) ⥤ Check.Refinement.Ordered.Source.Institution.Signature where
  obj _ := SingleObj.star _
  map f := (show Equiv.Perm Bool from f).toFun
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The permutation subcategory of the written source opcode maps. -/
@[expose] def signatureFunctor : SingleObj (Equiv.Perm Bool) ⥤ TraceSignature.{0} where
  obj _ := signature
  map f := opcodeMap f
  map_id _ := opcodeMap_id
  map_comp f g := opcodeMap_comp f g

theorem runAt_map (f : Bool → Bool) {K m : Nat} (t : Table K m) (i : Fin (K+1)) (q : Bool) :
    (eventMap f).tree id (runAt t i q) =
      runAt (Check.Refinement.Ordered.Source.Institution.mapTable f t) i q :=
  runAt_map_proof f t i q

/-- Strict sentence naturality acts on the original written programs. -/
theorem translate_map (f : Equiv.Perm Bool) (s : Sentence) (q : Bool) :
    translate (s.map f) q = (translate s q).translate (opcodeMap f) :=
  translate_map_proof f s q

/-- Pull back the handler's transition at the relabelled opcode while
retaining both the query and the actual typed reply. -/
theorem reduct_step (f : Equiv.Perm Bool) (M : Model.{0,w} signature.toSignature)
    (op query : Bool) (x y : M.State) (reply : Bool × Bool) :
    (M.reduct (opcodeMap f).hom).step ⟨Bool × Bool, .ask (op,query)⟩ x reply y ↔
      M.step ⟨Bool × Bool, .ask (f op,query)⟩ x reply y :=
  ⟨fun ⟨_, rfl, step⟩ => step, fun step => ⟨reply, rfl, step⟩⟩

/-- A shared handler's finite observations compare in the written and
translated sentences at the same starts and initial state. -/
theorem satisfaction (M : Model.{0,w} signature.toSignature) (s : Sentence) :
    Satisfies M s ↔ ∀ q, TraceInstitution.Sat M (translate s q) :=
  satisfies_translate_proof M s

theorem satisfaction_reduct (f : Equiv.Perm Bool) (M : Model.{0,w} signature.toSignature)
    (s : Sentence) : Satisfies M (s.map f) ↔ Satisfies (M.reduct (opcodeMap f).hom) s := by
  simp only [satisfaction, translate_map]
  exact forall_congr' fun q => TraceInstitution.satisfaction (opcodeMap f) M (translate s q)

/-- Validity over the existing small-state shared reply handlers, with the all-replies
model detecting any failure, is exactly the source checker. -/
theorem check_iff_valid (s : Sentence) :
    check s = true ↔ ∀ M : Model.{0,0} signature.toSignature, Satisfies M s := by
  have per_input q := TraceInstitution.valid_hasTrace_iff (S := signature)
    (runAt s.left s.left.start q) (runAt s.right s.right.start q)
  exact (sourceIncluded_iff_traceLE s.left s.right).trans
    ⟨fun h M => (satisfaction M s).2 (fun q => (per_input q).2 (h q) M),
      fun h q => (per_input q).1 fun M => (satisfaction M s).1 (h M) q⟩

theorem check_iff_translation_valid (s : Sentence) :
    check s = true ↔ ∀ M : Model.{0,0} signature.toSignature,
      ∀ q, TraceInstitution.Sat M (translate s q) :=
  (check_iff_valid s).trans (forall_congr' fun M => satisfaction M s)

/-- Global validity in the original refinement institution reflects through
the translated trace predicates over all small-state handlers. -/
theorem source_valid_iff_translation_valid (s : Sentence) :
    Check.Refinement.Ordered.Source.Institution.Valid s ↔
      ∀ M : Model.{0,0} signature.toSignature, ∀ q, TraceInstitution.Sat M (translate s q) :=
  (Check.Refinement.Ordered.Source.Institution.check_eq_true_iff_valid s).symm.trans
    (check_iff_translation_valid s)

theorem check_iff_allReplies (s : Sentence) :
    check s = true ↔ Satisfies (TraceInstitution.allRepliesModel signature) s :=
  (sourceIncluded_iff_traceLE s.left s.right).trans
    ((forall_congr' fun q =>
      (TraceInstitution.sat_allReplies_hasTrace_iff (S := signature)
        (runAt s.left s.left.start q) (runAt s.right s.right.start q)).symm).trans
      (satisfaction _ s).symm)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree.Source.Handled
