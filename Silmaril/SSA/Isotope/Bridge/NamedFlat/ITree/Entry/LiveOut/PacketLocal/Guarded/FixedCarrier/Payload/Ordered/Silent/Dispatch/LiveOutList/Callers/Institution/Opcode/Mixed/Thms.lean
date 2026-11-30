module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Opcode.Mixed.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Opcode.Composition.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Handled.Mixed.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Opcode.Mixed

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

open Silmaril.SSA.LambdaRTL (CFG)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands (ConfigurationEnumeration ReplyEnumeration)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch (CodedModel)
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Tag)
open Recognize (Bit requestTypes encodeValue)
open Identity (layout)
open Syntax (Payload Primitives)

attribute [local instance] requestTypes

universe v

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K] {P : FlatInstitution.Signature.{0, 0} κ} {Ψ : Type}
  {slots : List Bool} {seed : V} {names : Fin ((layout slots).length + 2) ≃ K}
  {registers : List V} {lit : P.Instr → Option Bool}

/-- The literal renamed SSA has pointwise agreement with the original
handwritten runner under the typed handler reduct. -/
theorem LexicalChecked.observe_renameOpcode {source : CFG V K P.Instr} {k : Nat}
    (ck : LexicalChecked (P := P) (seed := seed) (names := names) source lit k) (e : P.Instr ≃ Ψ)
    (configs : ConfigurationEnumeration (layout slots)) (selected : Tag → Bool)
    (M : CodedModel.{0,v} Ψ Bit) (input : V → Value Runtime)
    (agrees : input seed = encodeValue ULift.up M.caller.val) (s : M.store) :
    (ck.renameOpcode e).observe input M.handler s selected =
      ck.observe input (reduct e M).handler s selected := by
  rw [(ck.renameOpcode e).observe_codedEntry configs M input agrees s selected,
    ck.observe_codedEntry configs (reduct e M) input agrees s selected]
  exact ck.profile.observe_codedEntry_renameOpcode e configs selected M s

variable
  (endpoint left right : HandledEndpoint (P := P) (seed := seed) (names := names) registers lit)
  (e : P.Instr ≃ Ψ) (configs : ConfigurationEnumeration (layout slots))
  (stores stores' : CallerStores V) (selected selected' : Tag → Bool)

/-- The derived admissions present the existing corridor's translated
sentence in the supplied refinement order. -/
theorem OpcodeSentence.ofHandled_renameOpcode :
    ofHandled (left.renameOpcode e) (right.renameOpcode e) selected selected' =
      (ofHandled left right selected selected').renameOpcode e :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode.Mixed.sentence_rename
    left right e selected selected'

include configs in
/-- Exact observation transport applies to either kind of admission at
the agreeing seed, preserving the full decorated behaviour. -/
theorem HandledEndpoint.observe_renameOpcode (M : CodedModel.{0,v} Ψ Bit) (input : V → Value Runtime)
    (agrees : input seed = encodeValue ULift.up M.caller.val) (s : M.store) :
    (endpoint.renameOpcode e).observe input M.handler s selected =
      endpoint.observe input (reduct e M).handler s selected :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode.Mixed.observes
    endpoint e configs selected M input agrees s

include configs in
/-- The existing opcode corridor compares the two derived endpoints in
either mixed orientation, with each endpoint keeping its exit selection. -/
theorem handledRefinementSentence_renameOpcode_sat_iff (M : CodedModel.{0,v} Ψ Bit) :
    M.Sat (handledRefinementSentence (left.renameOpcode e) (right.renameOpcode e) selected selected') ↔
      (reduct e M).Sat (handledRefinementSentence left right selected selected') :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode.Mixed.sat_rename
    left right e configs selected selected' M

include configs in
/-- At the agreeing seed bindings, the translated sentence is the order
of the original handled runners under the reduct. -/
theorem handledRefinementSentence_renameOpcode_sat_iff_handled (M : CodedModel.{0,v} Ψ Bit)
    (agrees : stores M.caller seed = encodeValue ULift.up M.caller.val)
    (agrees' : stores' M.caller seed = encodeValue ULift.up M.caller.val) :
    M.Sat (handledRefinementSentence (left.renameOpcode e) (right.renameOpcode e) selected selected') ↔
      ∀ s : M.store, left.observe (stores M.caller) (reduct e M).handler s selected ≤
        right.observe (stores' M.caller) (reduct e M).handler s selected' :=
  (handledRefinementSentence_renameOpcode_sat_iff left right e configs selected selected' M).trans
    (handledRefinementSentence_sat_iff left right configs stores stores' selected selected' (reduct e M) agrees agrees')

variable [DecidableEq P.Instr] (replies : ReplyEnumeration (Recognize.signature P.Instr))

local notation "cutoff" => handledCallersCutoff left right configs replies selected selected'

/-- The inverse handler rebind keeps the original cutoff, caller and
initial state, and separates the actual renamed handled endpoints. -/
theorem compareHandledCallers_renameOpcode_countermodel
    (bad : compareHandledCallers? (some left) (some right) configs replies stores stores' selected selected' = some false) :
    ∃ (caller : Payload Bit) (handler : Primitives P.Instr cutoff) (s : Fin cutoff),
      let M := reduct e.symm (CodedModel.mk (Fin cutoff) caller handler)
      ¬ M.Sat (handledRefinementSentence (left.renameOpcode e) (right.renameOpcode e) selected selected') ∧
        ¬ (left.renameOpcode e).observe (stores caller) M.handler s selected ≤
          (right.renameOpcode e).observe (stores' caller) M.handler s selected' :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode.Mixed.countermodel
    left right e configs stores stores' selected selected' replies bad

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
