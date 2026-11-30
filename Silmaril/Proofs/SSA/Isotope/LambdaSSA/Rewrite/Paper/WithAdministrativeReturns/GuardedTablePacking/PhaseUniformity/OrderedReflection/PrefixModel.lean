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
open _root_.Silmaril.Isotope.LambdaSSA.Semantics.Erasure (Primitive region)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit Answer bit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics (InstructionModel)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical (typeJ)

local instance atomValues : AtomValues Empty := ⟨Atoms⟩

local instance : LetIter.ProofRelevant.Semantics.TypeModel.{0, 0} (Ty Empty) :=
  typeModel (κ := Empty)

local notation "J" => typeJ (m := Trace)
local notation "T" => Semantics.Categorical.ofMonadicTypeModel (τ := Ty Empty)

set_option backward.isDefEq.respectTransparency false in
theorem erased_eq_of_valid {r s : Region signature.Instr} {L : LCtx (Ty Empty)}
    {hr : HasType [Bit] r L} {hs : HasType [Bit] s L} (h : Valid hr hs) (g : Bool)
    (run : (f : signature.Instr) → value (instrSrc f) → Trace (value (instrTrg f)))
    (raw : Primitive Trace signature.Instr (Sigma Atoms))
    (compatible : ∀ f x, raw f (Isotope.Semantics.encodeValue Atoms _ x) =
      (run f x >>= fun y => pure (Isotope.Semantics.encodeValue Atoms _ y))) :
    region TwoExitPoll.failure TwoExitPoll.failure raw (extend (fun _ => .unit) (encodeBit (bit g))) r =
      region TwoExitPoll.failure TwoExitPoll.failure raw (extend (fun _ => .unit) (encodeBit (bit g))) s := by
  let _ : InstructionModel signature.Instr (Ty Empty) Bool Trace :=
    { denote := run
      denotePure := fun f h => False.elim (by cases f; cases h)
      denote_pure := fun f h _ => False.elim (by cases f; cases h) }
  let typed := Semantics.Categorical.ofMonadicInstructionModel
    (τ := Ty Empty) (Φ := signature.Instr) (ε := Bool) (m := Trace)
  let coherent := Semantics.Erasure.regionTypingCoherent (m := Trace) raw failure failure compatible
  let env : Env (Sigma Atoms) := extend (fun _ => .unit) (encodeBit (bit g))
  let input : Semantics.Monadic.Env [Bit] := (PUnit.unit, bit g)
  have encodes : EncodesEnv input env := by
    intro i A hi
    cases i with
    | zero => cases Option.some.inj hi; rfl
    | succ i => simp [At] at hi
  have den := h J T (fun _ _ => ⟨rfl, rfl⟩)
  rw [← Semantics.Erasure.denoteRegion_encoded raw failure failure compatible hr input env encodes,
    ← Semantics.Erasure.denoteRegion_encoded raw failure failure compatible hs input env encodes, den]

theorem prefix_eq_of_valid_proof {r s : Region signature.Instr} {L : LCtx (Ty Empty)}
    {hr : HasType [Bit] r L} {hs : HasType [Bit] s L} (h : Valid hr hs) (g : Bool) :
    prefixObserve r g = prefixObserve s g := by
  apply erased_eq_of_valid h g prefixModel.eval (rawWith true)
  intro f x
  cases f
  rcases x with x | x <;> cases x <;> rfl

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.OrderedReflection
