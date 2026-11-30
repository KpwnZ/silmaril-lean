module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Defs

/-! # Ordered interpretation of written retained-Bit CFGs -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source

open Silmaril.Elgot (Iterate LawfulElgotMonad)
open Silmaril.Elgot.OrderedKleisli (BindMonotone BottomIteration)
open TwoExitPoll (Atoms encodeBit encodeAnswer)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit Answer bit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics (extend)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics.Erasure (Primitive region)

variable {F : Type → Type _} [Monad F]

/-- A typed request and an erased interpretation using the same result
at each of its two possible well-typed constructor arguments. -/
structure Interpretation (F : Type → Type _) [Monad F] where
  request : Bool → value Bit → F (value Answer)
  raw : Primitive F Instr (Sigma Atoms)
  badTerm : F (Value (Sigma Atoms))
  badRegion : F TwoExitPoll.Result
  compatible : ∀ opcode b, raw (.ask opcode) (encodeBit (bit b)) =
    request opcode (bit b) >>= pure ∘ encodeAnswer

/-- Every typed request admits exact erasure with any chosen fallback
computations for ill-typed syntax. -/
def Interpretation.ofRequest (request : Bool → value Bit → F (value Answer))
    (badTerm : F (Value (Sigma Atoms))) (badRegion : F TwoExitPoll.Result) : Interpretation F where
  request := request
  raw
    | .ask opcode, .inl .unit => request opcode (bit false) >>= pure ∘ encodeAnswer
    | .ask opcode, .inr .unit => request opcode (bit true) >>= pure ∘ encodeAnswer
    | _, _ => badTerm
  badTerm := badTerm
  badRegion := badRegion
  compatible _ b := by cases b <;> rfl

/-- The literal evaluator records the original positional outward tag and
payload, using the actual public constructor as input. -/
noncomputable def Interpretation.evaluate [Iterate F] (I : Interpretation F)
    (r : Region Instr) (q : Bool) : F TwoExitPoll.Result :=
  region I.badTerm I.badRegion I.raw (extend (fun _ => .unit) (encodeBit (bit q))) r

/-- The tagged interpretation is the one already used by the checker. -/
def tagged : Interpretation Trace :=
  Interpretation.ofRequest Pending.request noOutcome noOutcome

variable {K L m : Nat}

/-- Source validity in the pointed ordered Kleisli class with exact
primitive erasure. Replay uses the canonical shared-tensor interpretation. -/
def ValidInBottomModels (t : Table K m) (u : Table L m) : Prop :=
  ∀ (F : Type → Type _) [Monad F] [LawfulMonad F] [Iterate F] [LawfulElgotMonad F]
    [∀ X : Type, PartialOrder (F X)] [∀ X : Type, OrderBot (F X)],
    BindMonotone (m := F) → BottomIteration (M := F) →
    ∀ (I : Interpretation F) q, I.evaluate t.source q ≤ I.evaluate u.source q

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source
