module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Handled.NamedSSA.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Thms
import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.State.Handled.Thms

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

open Silmaril.SSA.LambdaRTL (CFG)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands
  (ConfigurationEnumeration ReplyEnumeration)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch (CodedModel)
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Tag)
open Identity (layout)
open Recognize (Bit requestTypes encodeValue)
open Syntax (Payload StatePrimitives Primitives)

attribute [local instance] requestTypes

universe v

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{0, 0} κ}
  {slots : List Bool} {seed : V} {names : Fin ((layout slots).length + 2) ≃ K}
  {source target : CFG V K P.Instr} {literals : P.Instr → Option Bool} {k : Nat}
  (ck : LexicalChecked (P := P) (seed := seed) (names := names) source literals k)
  (other : LexicalChecked (P := P) (seed := seed) (names := names) target literals k)
  (configs : ConfigurationEnumeration (layout slots))

/-- The exact readback relates the literal named SSA to the same
packet dispatcher at the agreeing entry binding. -/
theorem LexicalChecked.observe_machine (caller : Payload Bit) (input : V → Value Runtime)
    (agrees : input seed = encodeValue ULift.up caller.val) {σ : Type v}
    (handler : StatePrimitives P.Instr σ) (s : σ) (selected : Tag → Bool) :
    ck.observe input handler s selected = ck.profile.machine.observeAt configs caller ⟨0, caller⟩ handler s selected := by
  rw [LexicalChecked.observe, ck.source_eq, Handled.observe_feedback,
    PacketDispatch.lexical_tree_of_readback ck.profile.machine _ ck.readback input caller configs agrees
      (ck.profile.rowReplay (P := P) caller names)]
  rfl

include configs in
/-- The original lexical runner and the installed decorated packed entry
have equal observations, including stateful faults and selected UB. -/
theorem LexicalChecked.observe_codedEntry (M : CodedModel.{0,v} P.Instr Bit) (input : V → Value Runtime)
    (agrees : input seed = encodeValue ULift.up M.caller.val) (s : M.store) (selected : Tag → Bool) :
    ck.observe input M.handler s selected =
      LambdaSSA.UB.Overlay.denote (ck.profile.codedEntry selected).region (M.atEntry (ck.profile.codedEntry selected)) s :=
  (ck.observe_machine configs M.caller input agrees M.handler s selected).trans
    (ck.profile.observe_codedEntry configs selected M s).symm

variable [DecidableEq P.Instr] (caller : Payload Bit) (replies : ReplyEnumeration (Recognize.signature P.Instr))
  (input input' : V → Value Runtime) (selected selected' : Tag → Bool)

local notation "verdict" => ck.profile.machine.checkProduct configs caller other.profile.machine replies selected selected'
local notation "cutoff" => ck.profile.machine.productCutoff configs caller other.profile.machine replies selected selected'

/-- A positive result of the shared product checker gives refinement of the
two lexical runners at the checked caller and any shared interpreter state. -/
theorem LexicalChecked.acceptance_sound
    (agrees : input seed = encodeValue ULift.up caller.val)
    (agrees' : input' seed = encodeValue ULift.up caller.val) (yes : verdict = true)
    {σ : Type v} (handler : StatePrimitives P.Instr σ) (s : σ) :
    ck.observe input handler s selected ≤ other.observe input' handler s selected' := by
  rw [ck.observe_machine configs caller input agrees, other.observe_machine configs caller input' agrees']
  exact ck.profile.machine.acceptance_sound configs caller other.profile.machine replies selected selected' yes handler s

/-- A negative result separates the actual lexical runners at the same
caller with a typed handler and initial state on the existing cutoff. -/
theorem LexicalChecked.rejection_witness
    (agrees : input seed = encodeValue ULift.up caller.val)
    (agrees' : input' seed = encodeValue ULift.up caller.val) (no : verdict = false) :
    ∃ (handler : Primitives P.Instr cutoff) (s : Fin cutoff),
      ¬ ck.observe input handler s selected ≤ other.observe input' handler s selected' := by
  simpa only [LexicalChecked.observe_machine _ configs caller _ agrees,
    LexicalChecked.observe_machine _ configs caller _ agrees'] using
    ck.profile.machine.rejection_witness configs caller other.profile.machine replies selected selected' no

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
