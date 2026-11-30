module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.WeakTree.Source.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Source.Institution.Defs
public import Silmaril.Logic.ITree.Institution.Trace.Defs

/-! # Written retained-Bit programs as handled weak-trace sentences -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree.Source.Handled

open CategoryTheory
open Silmaril.Elgot.ITree (HasTrace HandledTrace TraceSignature Request)
open Silmaril.Logic.ITree
open Check.Refinement.Ordered.Source.Institution (Sentence)

/-- Both opcodes have the same two query values and four typed replies. -/
def signature : TraceSignature.{0} :=
  ⟨⟨Events⟩⟩

/-- The underlying event map may identify opcodes. Replies are unchanged. -/
def eventMap (f : Bool → Bool) : signature.toSignature ⟶ signature.toSignature where
  request
    | ⟨_, .ask (op,q)⟩ => ⟨_, .ask (f op,q)⟩
  reply
    | ⟨_, .ask _⟩ => id

/-- The existing handled-trace signature category admits opcode permutations. -/
def opcodeMap (f : Equiv.Perm Bool) : signature ⟶ signature where
  hom := eventMap f
  request_injective := by
    have inverse : Function.LeftInverse (eventMap f.symm).request (eventMap f).request := by
      rintro ⟨_, e⟩
      cases e with
      | ask key =>
        obtain ⟨op,q⟩ := key
        exact congrArg (fun b => (⟨Bool × Bool, .ask (b,q)⟩ : Request Events))
          (f.symm_apply_apply op)
    exact inverse.injective
  reply_bijective := by
    rintro ⟨_, e⟩
    cases e
    exact Function.bijective_id

/-- For one actual public input, compare the two original runs in the
existing language of arbitrary finite trace predicates. -/
noncomputable def translate (s : Sentence) (q : Bool) : TraceInstitution.Sentence.{0,0} signature :=
  ⟨TwoExitPoll.Result, runAt s.left s.left.start q,
    HasTrace (runAt s.right s.right.start q)⟩

universe w

/-- Handler refinement shares the same handler and initial state on the two
written runs and tests both public input constructors. -/
def Satisfies (M : Model.{0,w} signature.toSignature) (s : Sentence) : Prop :=
  ∀ q x, M.initial x → ∀ p,
    HandledTrace M.step x (runAt s.left s.left.start q) p →
      HandledTrace M.step x (runAt s.right s.right.start q) p

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree.Source.Handled
