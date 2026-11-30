module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedReflection.Prefix.Defs

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.OrderedReflection

open Silmaril.Isotope.LambdaSSA
open _root_.Silmaril.Isotope.LambdaSSA.Semantics (Env extend)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics.Interaction.Typed (AtomValues typeModel EncodesEnv)
open Paper.WithCaseBind.BitQuery (signature Trace)
open BitLoop.Prefix (prefixModel)
open TwoExitPoll (Atoms failure encodeBit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit Answer bit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics (InstructionModel)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical (typeJ)

local instance atomValues : AtomValues Empty := ⟨Atoms⟩

local instance : LetIter.ProofRelevant.Semantics.TypeModel.{0, 0} (Ty Empty) :=
  typeModel (κ := Empty)

noncomputable local instance : InstructionModel signature.Instr (Ty Empty) Bool Trace where
  denote := prefixModel.eval
  denotePure f h := False.elim (by cases f; cases h)
  denote_pure f h _ := False.elim (by cases f; cases h)

local notation "J" => typeJ (m := Trace)
local notation "T" => Semantics.Categorical.ofMonadicTypeModel (τ := Ty Empty)

private theorem compatible (f : signature.Instr) (x : value (instrSrc f)) :
    rawWith true f (Isotope.Semantics.encodeValue Atoms _ x) =
      (prefixModel.eval f x >>= fun y => pure (Isotope.Semantics.encodeValue Atoms _ y)) := by
  cases f
  rcases x with x | x <;> cases x <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem prefix_eq_of_valid_proof {r s : Region signature.Instr} {L : LCtx (Ty Empty)}
    {hr : HasType [Bit] r L} {hs : HasType [Bit] s L} (h : Valid hr hs) (g : Bool) :
    prefixObserve r g = prefixObserve s g := by
  let typed := Semantics.Categorical.ofMonadicInstructionModel
    (τ := Ty Empty) (Φ := signature.Instr) (ε := Bool) (m := Trace)
  let coherent := Semantics.Erasure.regionTypingCoherent (m := Trace) (rawWith true) failure failure compatible
  let env : Env (Sigma Atoms) := extend (fun _ => .unit) (encodeBit (bit g))
  let input : Semantics.Monadic.Env [Bit] := (PUnit.unit, bit g)
  have encodes : EncodesEnv input env := by
    intro i A hi
    cases i with
    | zero => cases Option.some.inj hi; rfl
    | succ i => simp [At] at hi
  have den := h J T (fun _ _ => ⟨rfl, rfl⟩)
  rw [prefixObserve, prefixObserve, observeWith, observeWith, ← Semantics.Erasure.denoteRegion_encoded (rawWith true) failure failure compatible
    hr input env encodes, ← Semantics.Erasure.denoteRegion_encoded (rawWith true) failure failure compatible
    hs input env encodes, den]

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.OrderedReflection
