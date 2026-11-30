module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Handled.Mixed.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Handled.NamedSSA.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Handled.Mixed

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

open LambdaSSA.Semantics.Interaction.Typed.Ordered
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands
  (ConfigurationEnumeration ReplyEnumeration)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch (CodedModel)
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Tag)
open Identity (layout)
open Recognize (Bit requestTypes encodeValue)
open Syntax (Payload Primitives)

attribute [local instance] requestTypes

universe v

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{0, 0} κ}
  {slots : List Bool} {seed : V} {names : Fin ((layout slots).length + 2) ≃ K}
  {registers : List V} {literals : P.Instr → Option Bool}
  (endpoint left right : HandledEndpoint (P := P) (seed := seed) (names := names) registers literals)
  (configs : ConfigurationEnumeration (layout slots))
  (stores stores' : CallerStores V) (selected selected' : Tag → Bool)

include configs in
/-- Each tagged admission preserves the original handled observation at
its installed packed entry under the agreeing seed. -/
theorem HandledEndpoint.observe_codedEntry (M : CodedModel.{0,v} P.Instr Bit) (input : V → Value Runtime)
    (agrees : input seed = encodeValue ULift.up M.caller.val) (s : M.store) :
    let entry := endpoint.profile.codedEntry selected
    endpoint.observe input M.handler s selected =
      LambdaSSA.UB.Overlay.denote entry.region (M.atEntry entry) s :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Mixed.observes
    endpoint configs selected M input agrees s

local notation "sentence" => handledRefinementSentence left right selected selected'

include configs in
/-- The same packed sentence compares the original handled endpoints in
the chosen direction at every state of the model. -/
theorem handledRefinementSentence_sat_iff (M : CodedModel.{0,v} P.Instr Bit)
    (agrees : stores M.caller seed = encodeValue ULift.up M.caller.val)
    (agrees' : stores' M.caller seed = encodeValue ULift.up M.caller.val) :
    M.Sat sentence ↔ ∀ s : M.store,
      left.observe (stores M.caller) M.handler s selected ≤ right.observe (stores' M.caller) M.handler s selected' :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Mixed.sat_iff
    left right configs stores stores' selected selected' M agrees agrees'

variable [DecidableEq P.Instr] (replies : ReplyEnumeration (Recognize.signature P.Instr))

local notation "answer" => compareHandledCallers? (some left) (some right)
  configs replies stores stores' selected selected'
local notation "cutoff" => handledCallersCutoff left right configs replies selected selected'

/-- Both admissions are present, so unknown is precisely a failed seed binding. -/
theorem compareHandledCallers_none_iff :
    answer = none ↔ ¬ (∀ caller : Payload Bit,
      stores caller seed = encodeValue ULift.up caller.val ∧ stores' caller seed = encodeValue ULift.up caller.val) :=
  compareMachineCallers_none_iff seed left.profile.machine right.profile.machine
    configs replies stores stores' selected selected'

/-- Acceptance orders the actual handled endpoints at both caller Bits
for the supported typed deterministic model and each initial state. -/
theorem compareHandledCallers_acceptance_sound (yes : answer = some true)
    (M : CodedModel.{0,v} P.Instr Bit) (s : M.store) :
    left.observe (stores M.caller) M.handler s selected ≤ right.observe (stores' M.caller) M.handler s selected' :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Mixed.accepts
    left right configs stores stores' selected selected' replies yes M s

/-- Rejection produces a typed countermodel on the existing common cutoff.
The same caller, handler and initial state separate the actual handled endpoints. -/
theorem compareHandledCallers_rejection_witness (no : answer = some false) :
    ∃ (caller : Payload Bit) (handler : Primitives P.Instr cutoff) (s : Fin cutoff),
      let M : CodedModel P.Instr Bit := ⟨Fin cutoff, caller, handler⟩
      ¬ M.Sat sentence ∧
        ¬ left.observe (stores caller) handler s selected ≤ right.observe (stores' caller) handler s selected' :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Mixed.rejects
    left right configs stores stores' selected selected' replies no

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
