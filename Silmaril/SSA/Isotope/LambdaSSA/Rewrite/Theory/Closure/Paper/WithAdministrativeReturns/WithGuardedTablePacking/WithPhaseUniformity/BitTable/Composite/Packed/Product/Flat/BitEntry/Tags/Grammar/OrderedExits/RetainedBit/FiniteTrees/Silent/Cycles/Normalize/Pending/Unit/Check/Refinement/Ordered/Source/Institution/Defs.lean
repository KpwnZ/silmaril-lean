module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Source.Defs
public import Silmaril.Logic.Institution.Morphism
public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.SingleObj

/-! # Refinement sentences for the written retained-Bit CFGs -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source.Institution

open CategoryTheory
open Silmaril.Elgot (Iterate LawfulElgotMonad)
open Silmaril.Elgot.OrderedKleisli (BindMonotone BottomIteration)

/-- One signature with two possible opcodes, and all maps of those opcodes.
Queries, replies, and the positional Bit interface are fixed. -/
abbrev Signature := SingleObj (Function.End Bool)

def opcodeMap (f : Bool → Bool) : Instr → Instr
  | .ask op => .ask (f op)

/-- Change only primitive opcodes, preserving the typed history functions
and every terminal transfer. -/
def mapProgram {K m : Nat} (f : Bool → Bool) : {n : Nat} → Program K m n → Program K m n
  | _, .stop action => .stop action
  | _, .ask op query left right => .ask (f op) query (mapProgram f left) (mapProgram f right)

def mapTable {K m : Nat} (f : Bool → Bool) (t : Table K m) : Table K m :=
  ⟨t.start, fun j => mapProgram f (t.program j)⟩

/-- A directed comparison between two raw written tables at a single
ordered Bit exit interface. Both tables retain their actual start. -/
structure Sentence where
  exits : Nat
  leftHeaders : Nat
  rightHeaders : Nat
  left : Table leftHeaders exits
  right : Table rightHeaders exits

def Sentence.map (s : Sentence) (f : Bool → Bool) : Sentence :=
  ⟨s.exits, s.leftHeaders, s.rightHeaders, mapTable f s.left, mapTable f s.right⟩

/-- Exactly the pointed ordered Kleisli data and compatible evaluator used
in the source refinement theorem. Model morphisms in the room are discrete. -/
structure Model where
  carrier : Type → Type
  [monad : Monad carrier]
  [lawful : LawfulMonad carrier]
  [iteration : Iterate carrier]
  [elgot : LawfulElgotMonad carrier]
  [order : ∀ X : Type, PartialOrder (carrier X)]
  [bottom : ∀ X : Type, OrderBot (carrier X)]
  bind_mono : BindMonotone (m := carrier)
  least_iteration : BottomIteration (M := carrier)
  interpretation : Interpretation carrier

attribute [instance] Model.monad Model.lawful Model.iteration Model.elgot Model.order Model.bottom

/-- Restrict a model by precomposing both primitive interpretations.
All order, iteration, and failure data are retained. -/
def Model.reduct (M : Model) (f : Bool → Bool) : Model :=
  { M with
    interpretation := {
      request := M.interpretation.request ∘ f
      raw := M.interpretation.raw ∘ opcodeMap f
      badTerm := M.interpretation.badTerm
      badRegion := M.interpretation.badRegion
      compatible := fun op q => M.interpretation.compatible (f op) q } }

def Satisfies (M : Model) (s : Sentence) : Prop :=
  ∀ q, M.interpretation.evaluate s.left.source q ≤ M.interpretation.evaluate s.right.source q

def Valid (s : Sentence) : Prop := ∀ M, Satisfies M s

def room : Silmaril.Logic.Institution.Room.{0, 1, 1} where
  Sen := Sentence
  Mod := Cat.of (Discrete Model)
  Sat M s := Satisfies M.as s

def reductFunctor (f : Bool → Bool) : room.Mod ⥤ room.Mod :=
  Discrete.functor (fun M => Discrete.mk (M.reduct f))

def check (s : Sentence) : Bool := sourceIncluded s.left s.right

/-- The fixed-model comparison on the actual compact outputs of the
source compiler. -/
def CompiledSatisfies (M : Model) (s : Sentence) : Prop :=
  let l := Outline.compile s.left s.left.start
  let r := Outline.compile s.right s.right.start
  ∀ q, denote M.interpretation.request l.table (l.select q) ≤
    denote M.interpretation.request r.table (r.select q)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source.Institution
