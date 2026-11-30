module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Defs

/-! # Pending requests with their operands -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending

open Silmaril.Elgot (iter)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open Paper.WithCaseBind.BitQuery (signature queryBit)
open Paper.WithCaseBind.BitQuery.RequestTree (Word event)
open TwoExitPoll (Atoms Result encodeBit encodeAnswer)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit Answer bit answer)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics (extend)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics.Erasure (Primitive region)

abbrev RequestTag := Bool × Bool
abbrev Trace := Tagged Word RequestTag

/-- The four usual exchanges, plus a stopped branch tagged with the
actual opcode and query. The stopped branch consumes no exchange. -/
def request (opcode : Bool) (q : value Bit) : Trace (value Answer) :=
  Tagged.withIncomplete (opcode, queryBit q) {1} (Tagged.ofOutcomes
    (Set.range fun reply : Bool × Bool =>
      (.ok (answer reply.1 reply.2), FreeMonoid.of (event opcode (queryBit q) reply))))

def noOutcome {A : Type} : Trace A := Tagged.ofOutcomes ∅

def raw : Primitive Trace signature.Instr (Sigma Atoms)
  | .ask opcode, .inl .unit => request opcode (bit false) >>= pure ∘ encodeAnswer
  | .ask opcode, .inr .unit => request opcode (bit true) >>= pure ∘ encodeAnswer
  | _, _ => noOutcome

/-- Evaluate the literal written region. Success returns the actual
outward position and its encoded payload. -/
noncomputable def observe (r : Region signature.Instr) (b : Bool) : Trace Result :=
  region noOutcome noOutcome raw (extend (fun _ => .unit) (encodeBit (bit b))) r

open _root_.Silmaril.Isotope.LambdaSSA.Semantics.Categorical
open _root_.Silmaril.Isotope.LambdaSSA.Semantics.Interaction.Typed
  (AtomValues typeModel encodeLabel)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics.Monadic (LabelValue)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics (InstructionModel)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical (typeJ)

local instance : AtomValues Empty := ⟨Atoms⟩
attribute [local instance] typeModel

@[instance_reducible] def instructions : InstructionModel signature.Instr (Ty Empty) Bool Trace where
  denote
    | .ask opcode => request opcode
  denotePure f h := False.elim (by cases f; cases h)
  denote_pure f h _ := False.elim (by cases f; cases h)

noncomputable abbrev categoricalInstructions :=
  let _ := instructions
  ofMonadicInstructionModel (τ := Ty Empty) (Φ := signature.Instr) (ε := Bool) (m := Trace)

noncomputable abbrev types := ofMonadicTypeModel (τ := Ty Empty)

/-- Evaluate the actual typed categorical arrow, encoding its ordered
exit only after the arrow returns. -/
noncomputable def observeTyped {r : Region signature.Instr} {L : LCtx (Ty Empty)}
    (h : HasType [Bit] r L) (b : Bool) : Trace Result :=
  let _ := categoricalInstructions
  (show Trace (labelObj types L) from
    (denoteRegion (typeJ (m := Trace)) types h).of
      (Semantics.Agreement.envToCategorical (Γ := [Bit]) (PUnit.unit, bit b))) >>=
      fun x => pure (encodeLabel L ((LabelValue.categoricalEquiv L).symm x))

variable {N m : Nat}

noncomputable def action (rows : Fin (N+1) → Plan N m) (a : ResidualAction N m) : Trace Result :=
  Sum.elim pure (iter (planStepWith request ∘ rows)) (actionResult a)

noncomputable def plan (rows : Fin (N+1) → Plan N m) (p : Plan N m) : Trace Result :=
  planStepWith request p >>= Sum.elim pure (iter (planStepWith request ∘ rows))

/-- One reply selects the exact subtree, using both reply fields. -/
def arm (tag payload : Bool) (a b c d : Plan N m) : Plan N m :=
  if tag then (if payload then d else c) else if payload then b else a

/-- A finite path to a pending request can pass through literal local
transfers and completed exchanges, without requiring a return. -/
inductive ReachesPending (rows : Fin (N+1) → Plan N m) : Plan N m → Word → RequestTag → Prop
  | here (op q a b c d) : ReachesPending rows (.ask op q a b c d) 1 (op,q)
  | exchange {op q tag payload a b c d w pending} :
      ReachesPending rows (arm tag payload a b c d) w pending →
      ReachesPending rows (.ask op q a b c d) (FreeMonoid.of (event op q (tag,payload)) * w) pending
  | jump {j b w pending} :
      ReachesPending rows (rows j) w pending → ReachesPending rows (.stop (.jump j b)) w pending

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending
