module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Defs
public import Silmaril.Semantics.Elgot.Approximation.Defs
public import Silmaril.Semantics.Categories.Duoidal.Bridges.Kleisli.Defs

/-! # Parameterized semantics of normalized Unit tables -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered

open CategoryTheory
open Silmaril.Elgot (Iterate LawfulElgotMonad iter)
open Silmaril.Elgot.OrderedKleisli (bottomApprox BindMonotone BottomIteration)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit Answer)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)

variable {N M m : Nat}

section
variable {F : Type → Type _} [Monad F]

/-- The single-step dispatcher of the literal Unit table. -/
noncomputable def body (request : Bool → value Bit → F (value Answer)) (g : UnitTable N m) :
    Fin (N+1) → F (TwoExitPoll.Result ⊕ Fin (N+1)) :=
  planStepWith request ∘ g.row

/-- Ordered outward results are returned immediately; local actions use
the specified meaning of their target position. -/
def select (rows : Fin (N+1) → F TwoExitPoll.Result) (a : ResidualAction N m) : F TwoExitPoll.Result :=
  Sum.elim pure rows (actionResult a)

/-- Interpret an original selector with the model's actual iteration. -/
noncomputable def denote [Iterate F] (request : Bool → value Bit → F (value Answer))
    (g : UnitTable N m) (a : ResidualAction N m) : F TwoExitPoll.Result :=
  select (iter (body request g)) a

end

variable {F : Type → Type} [Monad F]

noncomputable def approx [∀ X : Type, LE (F X)] [∀ X : Type, OrderBot (F X)]
    (request : Bool → value Bit → F (value Answer)) (g : UnitTable N m) (n : Nat)
    (a : ResidualAction N m) : F TwoExitPoll.Result :=
  select (bottomApprox (body request g) n) a

/-- The public Bit selectors as a single arrow in the existing Kleisli category. -/
noncomputable def denoteArrow [LawfulMonad F] [Iterate F]
    (request : Bool → value Bit → F (value Answer)) (g : UnitTable N m)
    (a : Bool → ResidualAction N m) :
    (Kleisli.Adjunction.toKleisli (ofTypeMonad F)).obj Bool ⟶
      (Kleisli.Adjunction.toKleisli (ofTypeMonad F)).obj TwoExitPoll.Result :=
  ⟨TypeCat.ofHom (fun q => denote (F := F) request g (a q))⟩

/-- Validity for the pointed ordered Kleisli interpretations of the Unit
grammar whose chosen iteration is given by finite bottom unfoldings. -/
def ValidInBottomModels (g : UnitTable N m) (h : UnitTable M m)
    (a : Bool → ResidualAction N m) (b : Bool → ResidualAction M m) : Prop :=
  ∀ (F : Type → Type) [Monad F] [LawfulMonad F] [Iterate F] [LawfulElgotMonad F]
    [∀ X : Type, PartialOrder (F X)] [∀ X : Type, OrderBot (F X)],
    BindMonotone (m := F) → BottomIteration (M := F) →
    ∀ (request : Bool → value Bit → F (value Answer)) q,
      denote request g (a q) ≤ denote request h (b q)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered
