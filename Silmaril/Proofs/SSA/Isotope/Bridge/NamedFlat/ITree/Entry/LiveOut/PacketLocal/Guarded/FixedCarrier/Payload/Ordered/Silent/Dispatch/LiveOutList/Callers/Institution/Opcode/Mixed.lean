module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Opcode.Mixed.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Opcode.Composition.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Handled.Mixed.Thms

public section

namespace Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode.Mixed

open Silmaril.SSA.LambdaRTL (CFG)
open Silmaril.Isotope
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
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
  (endpoint left right : HandledEndpoint (P := P) (seed := seed) (names := names) registers lit)
  (e : P.Instr ≃ Ψ) (configs : ConfigurationEnumeration (layout slots))
  (stores stores' : CallerStores V) (selected selected' : Tag → Bool)

theorem profile_rename :
    (endpoint.renameOpcode e).profile = endpoint.profile.renameOpcode e := by
  cases endpoint <;> rfl

theorem sentence_rename :
    OpcodeSentence.ofHandled (left.renameOpcode e) (right.renameOpcode e) selected selected' =
      (OpcodeSentence.ofHandled left right selected selected').renameOpcode e := by
  simp only [OpcodeSentence.ofHandled, OpcodeSentence.renameOpcode, profile_rename]
  rfl

include configs in
theorem sat_rename (M : CodedModel.{0,v} Ψ Bit) :
    M.Sat (handledRefinementSentence (left.renameOpcode e) (right.renameOpcode e) selected selected') ↔
      (reduct e M).Sat (handledRefinementSentence left right selected selected') := by
  change M.Sat (OpcodeSentence.ofHandled (left.renameOpcode e) (right.renameOpcode e) selected selected').coded ↔ _
  rw [sentence_rename]
  exact (OpcodeSentence.ofHandled left right selected selected').sat_renameOpcode configs e M

include configs in
theorem observes (M : CodedModel.{0,v} Ψ Bit) (input : V → Value Runtime)
    (agrees : input seed = encodeValue ULift.up M.caller.val) (s : M.store) :
    (endpoint.renameOpcode e).observe input M.handler s selected =
      endpoint.observe input (reduct e M).handler s selected := by
  rw [(endpoint.renameOpcode e).observe_codedEntry configs selected M input agrees s,
    endpoint.observe_codedEntry configs selected (reduct e M) input agrees s, profile_rename]
  exact endpoint.profile.observe_codedEntry_renameOpcode e configs selected M s

variable [DecidableEq P.Instr] (replies : ReplyEnumeration (Recognize.signature P.Instr))

local notation "cutoff" => handledCallersCutoff left right configs replies selected selected'

theorem countermodel
    (bad : compareHandledCallers? (some left) (some right) configs replies stores stores' selected selected' = some false) :
    ∃ (caller : Payload Bit) (handler : Primitives P.Instr cutoff) (s : Fin cutoff),
      let M := reduct e.symm (CodedModel.mk (Fin cutoff) caller handler)
      ¬ M.Sat (handledRefinementSentence (left.renameOpcode e) (right.renameOpcode e) selected selected') ∧
        ¬ (left.renameOpcode e).observe (stores caller) M.handler s selected ≤
          (right.renameOpcode e).observe (stores' caller) M.handler s selected' := by
  obtain ⟨caller, handler, s, refutes, separates⟩ := compareHandledCallers_rejection_witness left right
    configs stores stores' selected selected' replies bad
  obtain ⟨agrees, agrees'⟩ := compareMachineCallers_seeds seed left.profile.machine right.profile.machine
    configs replies stores stores' selected selected' bad caller
  let original : CodedModel P.Instr Bit := ⟨Fin cutoff, caller, handler⟩
  let renamed := reduct e.symm original
  refine ⟨caller, handler, s, ?_, ?_⟩
  · intro sat
    have old := (sat_rename left right e configs selected selected' renamed).mp sat
    rw [show reduct e renamed = original from reduct_inverse e original] at old
    exact refutes old
  · have handlerBack : (reduct e renamed).handler = handler := by
      funext f arg state
      change handler (e.symm (e f)) arg state = handler f arg state
      rw [e.symm_apply_apply]
    have lhs := observes left e configs selected renamed (stores caller) agrees s
    have rhs := observes right e configs selected' renamed (stores' caller) agrees' s
    rw [handlerBack] at lhs rhs
    exact fun compared => separates (Eq.mp (congrArg₂ (fun a b => a ≤ b) lhs rhs) compared)

end Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode.Mixed
