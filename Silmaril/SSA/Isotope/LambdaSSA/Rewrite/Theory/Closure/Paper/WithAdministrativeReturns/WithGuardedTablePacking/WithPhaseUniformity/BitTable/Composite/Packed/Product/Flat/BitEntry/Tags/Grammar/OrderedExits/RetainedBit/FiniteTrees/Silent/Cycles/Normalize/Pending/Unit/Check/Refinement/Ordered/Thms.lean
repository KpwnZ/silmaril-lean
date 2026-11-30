module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Simulation
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Validity

/-! # Ordered semantics of checked Unit-table simulations

The proof compares each finite bottom unfolding along the accepted
directed relation. At a left spin every unfolding is bottom. At a matched
request, monotone bind compares each decoded reply continuation. The
least-upper-bound law for the model's chosen iteration then compares
the denotations at both selectors.

The original tagged trace observer has monotone bind in outcome order
and its existing Elgot operator satisfies the same supremum law. This
gives reflection in the stated class of pointed ordered Kleisli models.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered

open scoped Silmaril.Elgot.OrderedKleisli
open Silmaril.Elgot (Iterate LawfulElgotMonad)
open Silmaril.Elgot.OrderedKleisli (BindMonotone BottomIteration)
open TwoExitPoll (Atoms encodeBit encodeAnswer)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit Answer bit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)

variable {N M m : Nat} {g : UnitTable N m} {h : UnitTable M m}
  {a : Bool → ResidualAction N m} {b : Bool → ResidualAction M m}

section
variable {F : Type → Type _} [Monad F] [LawfulMonad F]
  (request : Bool → value Bit → F (value Answer))

/-- Read back the model interpretation at the exact literal Unit region. -/
theorem denote_eq_erased [Iterate F] [LawfulElgotMonad F]
    (raw : Semantics.Erasure.Primitive F Instr (Sigma Atoms))
    (badTerm : F (Value (Sigma Atoms))) (badRegion : F TwoExitPoll.Result)
    (compat : ∀ op q, raw (.ask op) (encodeBit (bit q)) =
      request op (bit q) >>= pure ∘ encodeAnswer)
    (g : UnitTable N m) (a : Bool → ResidualAction N m) (q : Bool) :
    Semantics.Erasure.region badTerm badRegion raw
      (Semantics.extend (fun _ => .unit) (encodeBit (bit q))) (g.enter a) =
      denote request g (a q) :=
  selected_unit_eval_with request raw badTerm badRegion compat g.row a q

end

section
variable {F : Type → Type} [Monad F] [LawfulMonad F]
  (request : Bool → value Bit → F (value Answer))

variable [∀ X : Type, Preorder (F X)] [∀ X : Type, OrderBot (F X)]

theorem simulation_approx (mono : BindMonotone (m := F)) {R : Fin N → Fin M → Prop}
    (steps : ∀ i j, R i j → g.opcode i = h.opcode j ∧ g.query i = h.query j ∧
      ∀ tag pl, ActionRefines R (g.reply i tag pl) (h.reply j tag pl))
    (n : Nat) {x : ResidualAction N m} {y : ResidualAction M m} (related : ActionRefines R x y) :
    approx request g n x ≤ approx request h n y :=
  simulation_approx_proof request g h mono steps n related

theorem accepted_approx (mono : BindMonotone (m := F))
    (accepted : included g h a b = true) (n : Nat) (q : Bool) :
    approx request g n (a q) ≤ approx request h n (b q) := by
  obtain ⟨R,roots,steps⟩ := accepted_simulation accepted
  exact simulation_approx request mono steps n (roots q)

theorem simulation_limit [Iterate F] (mono : BindMonotone (m := F)) (least : BottomIteration (M := F))
    {R : Fin N → Fin M → Prop}
    (steps : ∀ i j, R i j → g.opcode i = h.opcode j ∧ g.query i = h.query j ∧
      ∀ tag pl, ActionRefines R (g.reply i tag pl) (h.reply j tag pl))
    {x : ResidualAction N m} {y : ResidualAction M m} (related : ActionRefines R x y) :
    denote request g x ≤ denote request h y :=
  simulation_limit_proof request g h mono least steps related

end

theorem denote_spin_eq_bot {F : Type → Type} [Monad F] [LawfulMonad F] [Iterate F]
    [∀ X : Type, PartialOrder (F X)] [∀ X : Type, OrderBot (F X)]
    (least : BottomIteration (M := F)) (request : Bool → value Bit → F (value Answer)) :
    denote request g (.jump 0) = ⊥ :=
  le_antisymm (spin_limit_le_bot_proof request g least) bot_le

theorem included_eq_true_iff_valid :
    included g h a b = true ↔ ValidInBottomModels g h a b :=
  ⟨accepted_valid_proof, valid_accepted_proof⟩

/-- Soundness in the existing pointwise order on Kleisli arrows. -/
theorem accepted_arrow_le {F : Type → Type} [Monad F] [LawfulMonad F]
    [Iterate F] [LawfulElgotMonad F]
    [∀ X : Type, PartialOrder (F X)] [∀ X : Type, OrderBot (F X)]
    (mono : BindMonotone (m := F)) (least : BottomIteration (M := F))
    (request : Bool → value Bit → F (value Answer)) (accepted : included g h a b = true) :
    denoteArrow request g a ≤ denoteArrow request h b :=
  (included_eq_true_iff_valid.1 accepted) F mono least request

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered
