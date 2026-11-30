module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Handled.Mixed.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Handled.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Handled.NamedSSA.Thms

public section

namespace Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Mixed

open Silmaril.Isotope
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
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
theorem observes (M : CodedModel.{0,v} P.Instr Bit) (input : V → Value Runtime)
    (agrees : input seed = encodeValue ULift.up M.caller.val) (s : M.store) :
    let entry := endpoint.profile.codedEntry selected
    endpoint.observe input M.handler s selected =
      LambdaSSA.UB.Overlay.denote entry.region (M.atEntry entry) s := by
  cases endpoint with
  | rtl ck => exact ck.observeHandled_codedEntry configs selected M input agrees s
  | ssa ck => exact ck.observe_codedEntry configs M input agrees s selected

include configs in
private theorem observes_machine (M : CodedModel.{0,v} P.Instr Bit) (input : V → Value Runtime)
    (agrees : input seed = encodeValue ULift.up M.caller.val) (s : M.store) :
    endpoint.observe input M.handler s selected =
      endpoint.profile.machine.observeAt configs M.caller ⟨0, M.caller⟩ M.handler s selected :=
  (observes endpoint configs selected M input agrees s).trans
    (endpoint.profile.observe_codedEntry configs selected M s)

local notation "sentence" => handledRefinementSentence left right selected selected'

include configs in
theorem sat_iff (M : CodedModel.{0,v} P.Instr Bit)
    (agrees : stores M.caller seed = encodeValue ULift.up M.caller.val)
    (agrees' : stores' M.caller seed = encodeValue ULift.up M.caller.val) :
    M.Sat sentence ↔ ∀ s : M.store,
      left.observe (stores M.caller) M.handler s selected ≤ right.observe (stores' M.caller) M.handler s selected' := by
  unfold handledRefinementSentence
  rw [CodedModel.sat_le_iff]
  exact forall_congr' fun s => by
    simp only [observes left configs selected M _ agrees s, observes right configs selected' M _ agrees' s]
    rfl

variable [DecidableEq P.Instr] (replies : ReplyEnumeration (Recognize.signature P.Instr))

local notation "answer" => compareHandledCallers? (some left) (some right)
  configs replies stores stores' selected selected'
local notation "cutoff" => handledCallersCutoff left right configs replies selected selected'

theorem accepts (yes : answer = some true) (M : CodedModel.{0,v} P.Instr Bit) (s : M.store) :
    left.observe (stores M.caller) M.handler s selected ≤ right.observe (stores' M.caller) M.handler s selected' := by
  obtain ⟨agrees, agrees'⟩ := compareMachineCallers_seeds seed left.profile.machine right.profile.machine
    configs replies stores stores' selected selected' yes M.caller
  rw [observes_machine left configs selected M _ agrees s, observes_machine right configs selected' M _ agrees' s]
  exact compareMachineCallers_acceptance_sound seed left.profile.machine right.profile.machine configs replies
    stores stores' selected selected' yes M.caller M.handler s

theorem rejects (no : answer = some false) :
    ∃ (caller : Payload Bit) (handler : Primitives P.Instr cutoff) (s : Fin cutoff),
      let M : CodedModel P.Instr Bit := ⟨Fin cutoff, caller, handler⟩
      ¬ M.Sat sentence ∧
        ¬ left.observe (stores caller) handler s selected ≤ right.observe (stores' caller) handler s selected' := by
  obtain ⟨caller, handler, s, _, bad⟩ := compareMachineCallers_rejection_witness seed left.profile.machine
    right.profile.machine configs replies stores stores' selected selected' no
  obtain ⟨agrees, agrees'⟩ := compareMachineCallers_seeds seed left.profile.machine right.profile.machine
    configs replies stores stores' selected selected' no caller
  let M : CodedModel P.Instr Bit := ⟨Fin cutoff, caller, handler⟩
  have separates : ¬ left.observe (stores caller) handler s selected ≤
      right.observe (stores' caller) handler s selected' := by
    intro compared
    exact bad (Eq.mp (congrArg₂ (fun a b => a ≤ b)
      (observes_machine left configs selected M _ agrees s)
      (observes_machine right configs selected' M _ agrees' s)) compared)
  exact ⟨caller, handler, s,
    fun sat => separates ((sat_iff left right configs stores stores' selected selected' M agrees agrees').mp sat s),
    separates⟩

end Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Mixed
