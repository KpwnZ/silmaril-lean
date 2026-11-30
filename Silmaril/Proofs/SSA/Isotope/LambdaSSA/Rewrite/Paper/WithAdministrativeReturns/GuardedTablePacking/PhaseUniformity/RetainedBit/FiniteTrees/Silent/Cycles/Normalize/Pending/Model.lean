module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.OrderedReflection.PrefixModel
import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Erasure.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending

open Paper.WithCaseBind.BitQuery (signature)
open TwoExitPoll (Atoms)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics.Interaction.Typed (AtomValues typeModel)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics.Categorical
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics (InstructionModel)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical (typeJ)

local instance : AtomValues Empty := ⟨Atoms⟩
attribute [local instance] typeModel
attribute [local instance] instructions

theorem compatible_proof (f : signature.Instr) (x : value (instrSrc f)) :
    raw f (Isotope.Semantics.encodeValue Atoms _ x) =
      (InstructionModel.denote (τ := Ty Empty) (ε := Bool) (m := Trace) f x >>=
        fun y => pure (Isotope.Semantics.encodeValue Atoms _ y)) := by
  cases f
  rcases x with x | x <;> cases x <;> rfl

theorem coherent_proof :
    let _ := categoricalInstructions
    RegionTypingCoherent (Φ := signature.Instr) (typeJ (m := Trace)) types :=
  Semantics.Erasure.regionTypingCoherent (m := Trace) raw noOutcome noOutcome compatible_proof

theorem typed_eq_observe_proof {r : Region signature.Instr} {L : LCtx (Ty Empty)}
    (h : HasType [Bit] r L) (b : Bool) :
    observeTyped h b = observe r b :=
  Semantics.Erasure.denoteRegion_encoded raw noOutcome noOutcome compatible_proof h _ _
    (NTable.OrderedReflection.input_encodes b)

theorem observe_eq_of_valid_proof {r s : Region signature.Instr} {L : LCtx (Ty Empty)}
    {hr : HasType [Bit] r L} {hs : HasType [Bit] s L} (h : Valid hr hs) (b : Bool) :
    observe r b = observe s b :=
  NTable.OrderedReflection.erased_eq_of_valid_with h b instructions.denote raw noOutcome noOutcome compatible_proof

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending
