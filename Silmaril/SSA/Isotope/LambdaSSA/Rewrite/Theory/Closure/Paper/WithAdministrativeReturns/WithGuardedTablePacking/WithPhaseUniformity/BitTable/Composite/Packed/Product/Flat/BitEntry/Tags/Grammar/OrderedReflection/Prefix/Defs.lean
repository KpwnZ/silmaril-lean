module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedReflection.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.BitLoop.Prefix.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.Defs

/-! # Original ordered evaluation with pending-request observations -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.OrderedReflection

open Paper.WithCaseBind.BitQuery (signature Trace request)
open TwoExitPoll (Atoms Result encodeBit encodeAnswer failure)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)
open BitLoop.Prefix (prefixRequest)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics (extend)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics.Erasure (Primitive region)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit Answer bit)

/-- Use the original request interpretation, optionally retaining the
existing prefix model's observation of a pending request. -/
def requestWith : Bool → Bool → value Bit → Trace (value Answer)
  | false => request
  | true => prefixRequest

def rawWith (prefixes : Bool) : Primitive Trace signature.Instr (Sigma Atoms)
  | .ask label, .inl .unit => requestWith prefixes label (bit false) >>= pure ∘ encodeAnswer
  | .ask label, .inr .unit => requestWith prefixes label (bit true) >>= pure ∘ encodeAnswer
  | _, _ => failure

/-- The literal erased evaluator, with the selected request interpretation. -/
noncomputable def observeWith (prefixes : Bool) (r : Region signature.Instr) (g : Bool) : Trace Result :=
  region failure failure (rawWith prefixes) (extend (fun _ => .unit) (encodeBit (bit g))) r

/-- The prefix model observes pending request labels and completed
exchanges, as well as complete results at the original numbered exits. -/
noncomputable def prefixObserve (r : Region signature.Instr) (g : Bool) : Trace Result :=
  observeWith true r g

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.OrderedReflection
