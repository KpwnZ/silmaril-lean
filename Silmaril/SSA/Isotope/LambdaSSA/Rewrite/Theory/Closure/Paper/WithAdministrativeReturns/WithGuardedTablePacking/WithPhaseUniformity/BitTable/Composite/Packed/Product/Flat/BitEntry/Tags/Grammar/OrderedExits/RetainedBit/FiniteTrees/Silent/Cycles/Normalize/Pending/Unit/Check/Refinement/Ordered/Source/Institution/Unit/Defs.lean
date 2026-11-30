module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Source.Institution.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Outline.Thms

/-! # Literal normalized Unit-table refinement sentences -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source.Institution.Unit

open OrderedExits (Bits)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {N m : Nat}

/-- Every literal Unit table may be used, including tables with positions
not produced by source compilation. Both selectors are supplied literally. -/
structure LiteralSentence where
  exits : Nat
  left : Outline.Compiled exits
  right : Outline.Compiled exits

/-- Opcode relabelling leaves all row numbers, return tags, and selectors fixed. -/
def mapTable (f : Bool → Bool) (g : UnitTable N m) : UnitTable N m :=
  ⟨f ∘ g.opcode, g.query, g.reply⟩

def mapPresentation (f : Bool → Bool) (p : Outline.Compiled m) : Outline.Compiled m :=
  ⟨p.count, mapTable f p.table, p.select⟩

def LiteralSentence.map (s : LiteralSentence) (f : Bool → Bool) : LiteralSentence :=
  ⟨s.exits, mapPresentation f s.left, mapPresentation f s.right⟩

def LiteralSentence.check (s : LiteralSentence) : Bool :=
  included s.left.table s.right.table s.left.select s.right.select

/-- Native replay at the exact literal endpoints with one shared ordered interface. -/
abbrev Replays (p r : Outline.Compiled m) : Prop :=
  WithPhaseUniformity.Eqv false [Bit] p.enter r.enter (Bits m)

def replaySetoid (m : Nat) : Setoid (Outline.Compiled m) where
  r := Replays
  iseqv := ⟨fun p => Paper.Extension.Eqv.refl (p.table.enter_typed p.select).hasType,
    fun h => h.symm, fun h k => h.trans k⟩

/-- Only presentation choices identified by native replay are quotiented. -/
structure Sentence where
  exits : Nat
  left : Quotient (replaySetoid exits)
  right : Quotient (replaySetoid exits)

def LiteralSentence.toSentence (s : LiteralSentence) : Sentence :=
  ⟨s.exits, Quotient.mk _ s.left, Quotient.mk _ s.right⟩

/-- The Unit meaning of the two actual public inputs in one pointed model. -/
noncomputable def evaluate (M : Model) (p : Outline.Compiled m) (q : Bool) : M.carrier TwoExitPoll.Result :=
  denote M.interpretation.request p.table (p.select q)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source.Institution.Unit
