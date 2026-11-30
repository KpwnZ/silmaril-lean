module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.WeakTree.Source.Institution.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.WeakTree.Source.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Source.Institution.Thms
public import Silmaril.Logic.ITree.Institution.Trace.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Semantics.ITree.Signature.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree.Source.Handled

open CategoryTheory
open Silmaril.Elgot.ITree (HasTrace HandledTrace Request TraceSignature vis)
open Silmaril.Logic.ITree
open Check.Refinement.Ordered.Source (Interpretation)
open Check.Refinement.Ordered.Source.Institution (Sentence)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)
open Paper.WithCaseBind.BitQuery (queryBit)
open TwoExitPoll (Atoms encodeAnswer)

universe w

private def keyOf : Request Events → RequestTag
  | ⟨_, .ask key⟩ => key

theorem eventMap_injective_proof (f : Bool → Bool) :
    Function.Injective (eventMap f).request ↔ Function.Injective f := by
  constructor
  · intro incl op other eq
    have same : (eventMap f).request ⟨Bool × Bool, .ask (op,false)⟩ =
        (eventMap f).request ⟨Bool × Bool, .ask (other,false)⟩ :=
      congrArg (fun b => (⟨Bool × Bool, .ask (b,false)⟩ : Request Events)) eq
    exact congrArg (fun q => (keyOf q).1) (incl same)
  · intro inj
    rintro ⟨_, left⟩ ⟨_, right⟩ eq
    cases left with
    | ask lk =>
      cases right with
      | ask rk =>
        obtain ⟨op,q⟩ := lk
        obtain ⟨other,q'⟩ := rk
        have same : (f op,q) = (f other,q') := congrArg keyOf eq
        obtain ⟨op_eq,rfl⟩ := Prod.mk.inj same
        rw [inj op_eq]

private theorem opcode_hom_ext {f g : signature ⟶ signature} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  cases h
  rfl

theorem opcodeMap_id_proof : opcodeMap (Equiv.refl Bool) = 𝟙 signature := by
  apply opcode_hom_ext
  apply Silmaril.Elgot.ITree.Signature.Hom.ext
  rintro ⟨_, e⟩
  cases e with
  | ask key => cases key; rfl

theorem opcodeMap_comp_proof (f g : Equiv.Perm Bool) :
    opcodeMap (g * f) = opcodeMap f ≫ opcodeMap g := by
  apply opcode_hom_ext
  apply Silmaril.Elgot.ITree.Signature.Hom.ext
  rintro ⟨_, e⟩
  cases e with
  | ask key => cases key; rfl

private theorem map_request (f : Bool → Bool) (op : Bool) (q : value Bit) :
    (eventMap f).tree id (request op q) = request (f op) q := by
  unfold request
  refine ((eventMap f).tree_vis id _ _).trans ?_
  apply congrArg (vis (E := Events) (.ask (f op, queryBit q)))
  funext reply
  exact (eventMap f).tree_pure _

private theorem map_request_encoded (f : Bool → Bool) (op : Bool) (q : value Bit) :
    (eventMap f).tree id (request op q >>= pure ∘ encodeAnswer) =
      (request (f op) q >>= pure ∘ encodeAnswer) := by
  refine ((eventMap f).tree_bind (request op q) (pure ∘ encodeAnswer)).trans ?_
  exact congrArg₂ Bind.bind (map_request f op q)
    (funext fun a => (eventMap f).tree_pure (encodeAnswer a))

private theorem map_raw (f : Bool → Bool) (op : Instr) (x : Value (Sigma Atoms)) :
    (eventMap f).tree id (interpretation.raw op x) =
      interpretation.raw (Check.Refinement.Ordered.Source.Institution.opcodeMap f op) x := by
  cases op with
  | ask op =>
    cases x with
    | inl v =>
      cases v <;> first | exact (eventMap f).tree_diverge | exact map_request_encoded f op _
    | inr v =>
      cases v <;> first | exact (eventMap f).tree_diverge | exact map_request_encoded f op _
    | _ => exact (eventMap f).tree_diverge

/-- The underlying event translation works for all maps, including merges. -/
theorem runAt_map_proof (f : Bool → Bool) {K m : Nat} (t : Table K m) (i : Fin (K+1)) (q : Bool) :
    (eventMap f).tree id (runAt t i q) = runAt (Check.Refinement.Ordered.Source.Institution.mapTable f t) i q := by
  unfold runAt runLiteral
  rw [Check.Refinement.Ordered.Source.Institution.enter_map, Semantics.Interaction.region_mapInstr]
  exact (Semantics.Interaction.region_reindex (eventMap f) interpretation.raw _ (t.enter i)).trans
    (congrArg (fun raw => Semantics.Interaction.region raw _ (t.enter i))
      (funext fun op => funext fun x => map_raw f op x))

theorem translate_map_proof (f : Equiv.Perm Bool) (s : Sentence) (q : Bool) :
    translate (s.map f) q = (translate s q).translate (opcodeMap f) := by
  have mapped := congrArg₂ (TraceInstitution.Sentence.mk (S := signature) TwoExitPoll.Result)
    (runAt_map_proof f s.left s.left.start q).symm
    (congrArg HasTrace (runAt_map_proof f s.right s.right.start q).symm)
  exact mapped.trans (TraceInstitution.translate_hasTrace (opcodeMap f) _ _).symm

theorem satisfies_translate_proof (M : Model.{0,w} signature.toSignature) (s : Sentence) :
    Satisfies M s ↔ ∀ q, TraceInstitution.Sat M (translate s q) := by
  constructor
  · intro sat q x init p seen
    exact (sat q x init p seen).1
  · intro sat q x init p seen
    exact ⟨sat q x init p seen, seen.2⟩

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree.Source.Handled
