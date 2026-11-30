module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Handled.NamedSSA.Defs

/-! # Shared handled endpoints for admitted named RTL and lexical SSA -/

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
open Recognize (Bit requestTypes)
open Identity (layout)

attribute [local instance] requestTypes

universe v

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{0, 0} κ}
  {slots : List Bool} {seed : V} {names : Fin ((layout slots).length + 2) ≃ K}

/-- Both admissions have the same caller, numbered labels, and packet
layout. RTL projects the supplied register list. SSA writes a tuple
of the same arity in its exit packet. -/
inductive HandledEndpoint (registers : List V) (literals : P.Instr → Option Bool)
  | rtl {source : CFG V K P.Instr}
      (ck : Checked (P := P) (seed := seed) (names := names) registers source literals)
  | ssa {source : CFG V K P.Instr}
      (ck : LexicalChecked (P := P) (seed := seed) (names := names) source literals registers.length)

variable {registers : List V} {literals : P.Instr → Option Bool}

def HandledEndpoint.profile :
    HandledEndpoint (P := P) (seed := seed) (names := names) registers literals →
      Profile slots literals registers.length
  | .rtl ck => ck.profile
  | .ssa ck => ck.profile

/-- Use the original mutable RTL observer or the independently admitted
lexical observer at the supplied store and selected exits. -/
noncomputable def HandledEndpoint.observe {σ : Type v}
    (endpoint : HandledEndpoint (P := P) (seed := seed) (names := names) registers literals)
    (input : V → Value Runtime) (handler : Syntax.StatePrimitives P.Instr σ)
    (s : σ) (selected : Tag → Bool) :=
  match endpoint with
  | .rtl (source := source) _ => observeHandled source names registers input literals handler s selected
  | .ssa ck => ck.observe input handler s selected

/-- The existing directed packed sentence at the two installed profiles. -/
def handledRefinementSentence
    (left right : HandledEndpoint (P := P) (seed := seed) (names := names) registers literals)
    (selected selected' : Tag → Bool) :
    Sentence (CodedEntry P.Instr Bit (Exits (resultType registers.length))) :=
  .le (left.profile.codedEntry selected) (right.profile.codedEntry selected')

variable [DecidableEq P.Instr]

/-- Compare in the supplied order through the shared all-caller seed gate
and product checker. Either endpoint can be RTL or SSA. -/
def compareHandledCallers?
    (left right : Option (HandledEndpoint (P := P) (seed := seed) (names := names) registers literals))
    (configs : ConfigurationEnumeration (layout slots)) (replies : ReplyEnumeration (Recognize.signature P.Instr))
    (stores stores' : CallerStores V) (selected selected' : Tag → Bool) : Option Bool :=
  compareMachineCallers? seed (left.map fun ck => ck.profile.machine)
    (right.map fun ck => ck.profile.machine) configs replies stores stores' selected selected'

def handledCallersCutoff
    (left right : HandledEndpoint (P := P) (seed := seed) (names := names) registers literals)
    (configs : ConfigurationEnumeration (layout slots)) (replies : ReplyEnumeration (Recognize.signature P.Instr))
    (selected selected' : Tag → Bool) : Nat :=
  machineCallersCutoff left.profile.machine right.profile.machine configs replies selected selected'

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
