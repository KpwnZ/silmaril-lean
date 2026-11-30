module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Source.Defs
public import Silmaril.Semantics.ITree.Trace.Defs
public import Silmaril.Semantics.ITree.Trace.Finite.Defs

/-! # Weak trees for the normalized retained-Bit Unit dispatcher -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree

open Silmaril.Elgot.ITree (HasTrace vis diverge)
open Paper.WithCaseBind.BitQuery (Event queryBit)
open Paper.WithCaseBind.BitQuery.RequestTree (Word event)
open TwoExitPoll (Result encodeBit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit Answer bit answer)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)

/-- A request exposes its opcode and evaluated Bit. The environment has
exactly the four combinations of reply tag and payload. -/
abbrev Events := Silmaril.Elgot.ITree.Finite.Event RequestTag (fun _ => Bool × Bool)

def request (op : Bool) (q : value Bit) : Silmaril.Elgot.ITree.Tree Events (value Answer) :=
  vis (.ask (op, queryBit q)) (fun reply => pure (answer reply.1 reply.2))

/-- Use the existing exact primitive erasure. Values outside the Bit type
diverge silently, as in the weak-tree region runner. -/
def interpretation : Check.Refinement.Ordered.Source.Interpretation (Silmaril.Elgot.ITree.Tree Events) :=
  .ofRequest request diverge diverge

variable {N m : Nat}

/-- Run the literal Unit dispatcher in the existing weak Elgot iterator. -/
noncomputable def run (g : UnitTable N m) (a : ResidualAction N m) : Silmaril.Elgot.ITree.Tree Events Result :=
  Check.Refinement.Ordered.denote request g a

/-- Run the written LambdaSSA region with the actual public constructor. -/
noncomputable def runLiteral (r : Region Instr) (q : Bool) : Silmaril.Elgot.ITree.Tree Events Result :=
  Semantics.Interaction.region interpretation.raw
    (Semantics.extend (fun _ => .unit) (encodeBit (bit q))) r

/-- Run the same literal Unit region at an actual public Bit input. -/
noncomputable def runRegion (g : UnitTable N m) (a : Bool → ResidualAction N m) (q : Bool) :
    Silmaril.Elgot.ITree.Tree Events Result :=
  runLiteral (g.enter a) q

abbrev FiniteTrace := Silmaril.Elgot.ITree.Trace Events Result

variable {A : Type}

/-- The tagged observer ends at a pending request or at an exact positional
return with its encoded Bit payload. -/
def endpoint : Except RequestTag A → Silmaril.Elgot.ITree.Trace Events A
  | .error key => .request (.ask key)
  | .ok r => .result r

def prepend (e : Event) (p : Silmaril.Elgot.ITree.Trace Events A) : Silmaril.Elgot.ITree.Trace Events A :=
  .exchange (.ask (e.label, e.query)) (e.right, e.payload) p

/-- Translate only completed exchanges into the trace prefix. The pending
request, if any, consumes no reply. -/
def trace (w : Word) (r : Except RequestTag A) : Silmaril.Elgot.ITree.Trace Events A :=
  w.toList.foldr prepend (endpoint r)

/-- A weak trace ending just after an exchange requires only that its final
request was visible, since the supplied reply has no further obligation. -/
def observation : Silmaril.Elgot.ITree.Trace Events A → Option (Except RequestTag A × Word)
  | .prefix => none
  | .result r => some (.ok r, 1)
  | .request (.ask key) => some (.error key, 1)
  | .exchange (.ask (op, q)) reply next =>
    match observation next with
    | none => some (.error (op, q), 1)
    | some (r, w) => some (r, FreeMonoid.of (event op q reply) * w)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree
