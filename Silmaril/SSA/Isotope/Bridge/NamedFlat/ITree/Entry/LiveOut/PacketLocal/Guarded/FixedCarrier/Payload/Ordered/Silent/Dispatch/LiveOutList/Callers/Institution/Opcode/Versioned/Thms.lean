module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Opcode.Composition.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Handled.Versioned.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Opcode.Versioned

/-! # Opcode corridors at the actual versioned SSA observations -/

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
open Syntax (Payload Primitives StatePrimitives)

attribute [local instance] requestTypes

universe v

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{0,0} κ} {Ψ Ω : Type}
  {slots : List Bool} {seed : V} {names : Fin ((layout slots).length + 2) ≃ K}
  {registers : List V} {source target : CFG V K P.Instr} {lit : P.Instr → Option Bool}
  (l : Checked (P := P) (seed := seed) (names := names) registers source lit)
  (r : Checked (P := P) (seed := seed) (names := names) registers target lit)
  (e : P.Instr ≃ Ψ) (configs : ConfigurationEnumeration (layout slots)) (sel sel' : Tag → Bool)

include configs in
/-- The actual generated SSA for the literal RTL rename has the original
decorated observation in the transported handler, at the agreeing seed. -/
theorem Checked.observeVersioned_compileRenameOpcode (M : CodedModel.{0,v} Ψ Bit)
    (input : V × Nat → Value Runtime)
    (seedValue : input (seed, 0) = encodeValue ULift.up M.caller.val) (s : M.store) :
    (l.compileRenameOpcode e).val.observeVersioned input M.handler s sel =
      l.observeVersioned input (reduct e M).handler s sel :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode.Versioned.observes
    l e configs sel M input seedValue s

/-- Identity compilation preserves the observed SSA tree at any input. -/
theorem Checked.observeVersioned_compileRenameOpcode_id {σ : Type v}
    (input : V × Nat → Value Runtime) (handler : StatePrimitives P.Instr σ) (s : σ) :
    (l.compileRenameOpcode (Equiv.refl P.Instr)).val.observeVersioned input handler s sel =
      l.observeVersioned input handler s sel := by
  unfold Checked.observeVersioned
  rw [l.compileRenameOpcode_versioned_id]
  rfl

/-- Sequential compilation and composite compilation give the same handled
observation, using the literal equality of the generated SSA tables. -/
theorem Checked.observeVersioned_compileRenameOpcode_comp (f : Ψ ≃ Ω) {σ : Type v}
    (input : V × Nat → Value Runtime) (handler : StatePrimitives Ω σ) (s : σ) :
    ((l.compileRenameOpcode e).val.compileRenameOpcode f).val.observeVersioned input handler s sel =
      (l.compileRenameOpcode (e.trans f)).val.observeVersioned input handler s sel := by
  unfold Checked.observeVersioned
  rw [l.compileRenameOpcode_versioned_comp e f]
  rfl

variable (input input' : Payload Bit → V × Nat → Value Runtime)

local notation "renamed" =>
  refinementSentence (Subtype.val (Checked.compileRenameOpcode l e))
    (Subtype.val (Checked.compileRenameOpcode r e)) sel sel'

include configs in
/-- At each state, both generated SSA endpoints implement the opcode
corridor's refinement comparison under the handler reduct. -/
theorem compareVersioned_compileRenameOpcode_iff (M : CodedModel.{0,v} Ψ Bit)
    (seedValue : input M.caller (seed, 0) = encodeValue ULift.up M.caller.val)
    (seedValue' : input' M.caller (seed, 0) = encodeValue ULift.up M.caller.val) (s : M.store) :
    ((l.compileRenameOpcode e).val.observeVersioned (input M.caller) M.handler s sel ≤
      (r.compileRenameOpcode e).val.observeVersioned (input' M.caller) M.handler s sel') ↔
    (l.observeVersioned (input M.caller) (reduct e M).handler s sel ≤
      r.observeVersioned (input' M.caller) (reduct e M).handler s sel') := by
  rw [l.observeVersioned_compileRenameOpcode e configs sel M _ seedValue s,
      r.observeVersioned_compileRenameOpcode e configs sel' M _ seedValue' s]

include configs in
/-- Satisfaction in the renamed room is exactly the original generated
SSA comparison at every state of the existing handler reduct. -/
theorem refinementSentence_compileRenameOpcode_sat_iff_versioned (M : CodedModel.{0,v} Ψ Bit)
    (seedValue : input M.caller (seed, 0) = encodeValue ULift.up M.caller.val)
    (seedValue' : input' M.caller (seed, 0) = encodeValue ULift.up M.caller.val) :
    M.Sat renamed ↔ ∀ s : M.store,
      l.observeVersioned (input M.caller) (reduct e M).handler s sel ≤
        r.observeVersioned (input' M.caller) (reduct e M).handler s sel' :=
  (refinementSentence_compileRenameOpcode_sat_iff l r sel sel' e configs M).trans
    (refinementSentence_sat_iff_versioned l r configs input input' sel sel' (reduct e M) seedValue seedValue')

variable [DecidableEq P.Instr] (replies : ReplyEnumeration (Recognize.signature P.Instr))

local notation "stores" => (fun c r => input c (r, 0))
local notation "stores'" => (fun c r => input' c (r, 0))
local notation "cutoff" => callersCutoff l r configs replies sel sel'

/-- Keep the original caller and cutoff state, and rebind its separating
handler by the inverse bijection to refute the actual renamed SSA pair. -/
theorem compareCallers_compileRenameOpcode_versioned_countermodel
    (bad : compareCallers? (some l) (some r) configs replies stores stores' sel sel' = some false) :
    ∃ (c : Payload Bit) (handler : Primitives P.Instr cutoff) (s : Fin cutoff),
      let M := reduct e.symm (CodedModel.mk (Fin cutoff) c handler)
      ¬ M.Sat renamed ∧
        ¬ (l.compileRenameOpcode e).val.observeVersioned (input c) M.handler s sel ≤
          (r.compileRenameOpcode e).val.observeVersioned (input' c) M.handler s sel' :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode.Versioned.countermodel
    l r e configs sel sel' replies input input' bad

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
