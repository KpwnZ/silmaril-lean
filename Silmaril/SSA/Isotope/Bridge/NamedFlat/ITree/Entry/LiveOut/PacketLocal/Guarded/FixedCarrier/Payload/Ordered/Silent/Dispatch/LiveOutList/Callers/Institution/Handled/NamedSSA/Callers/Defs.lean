module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Handled.NamedSSA.Defs

/-! # Whole-input comparison of independently admitted lexical SSA -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

open Silmaril.SSA.LambdaRTL (CFG)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands
  (ConfigurationEnumeration ReplyEnumeration)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Payload (Exits)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch (CodedEntry)
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Tag)
open Silmaril.Logic.Institution.Observational (Sentence)
open Identity (layout)
open Recognize (Bit requestTypes)

attribute [local instance] requestTypes

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{0, 0} κ}
  {slots : List Bool} {seed : V} {names : Fin ((layout slots).length + 2) ≃ K}
  {source target : CFG V K P.Instr} {literals : P.Instr → Option Bool} {k : Nat}

/-- The existing decorated packed sentence for the independently checked SSA pair. -/
def lexicalRefinementSentence
    (lower : LexicalChecked (P := P) (seed := seed) (names := names) source literals k)
    (upper : LexicalChecked (P := P) (seed := seed) (names := names) target literals k)
    (selected selected' : Tag → Bool) :
    Sentence (CodedEntry P.Instr Bit (Exits (resultType k))) :=
  .le (lower.profile.codedEntry selected) (upper.profile.codedEntry selected')

variable [DecidableEq P.Instr]

/-- The existing pairwise product and seed gate, applied to both admitted
lexical profiles. Missing admission or an invalid seed yields unknown. -/
def compareLexicalCallers?
    (left : Option (LexicalChecked (P := P) (seed := seed) (names := names) source literals k))
    (right : Option (LexicalChecked (P := P) (seed := seed) (names := names) target literals k))
    (configs : ConfigurationEnumeration (layout slots)) (replies : ReplyEnumeration (Recognize.signature P.Instr))
    (stores stores' : CallerStores V) (selected selected' : Tag → Bool) : Option Bool :=
  compareMachineCallers? seed (left.map fun ck => ck.profile.machine)
    (right.map fun ck => ck.profile.machine) configs replies stores stores' selected selected'

/-- The maximum of the shared product's two caller cutoffs. -/
def lexicalCallersCutoff
    (lower : LexicalChecked (P := P) (seed := seed) (names := names) source literals k)
    (upper : LexicalChecked (P := P) (seed := seed) (names := names) target literals k)
    (configs : ConfigurationEnumeration (layout slots)) (replies : ReplyEnumeration (Recognize.signature P.Instr))
    (selected selected' : Tag → Bool) : Nat :=
  machineCallersCutoff lower.profile.machine upper.profile.machine configs replies selected selected'

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
