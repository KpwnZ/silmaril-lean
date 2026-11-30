module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Opcode.Composition.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Handled.Versioned.Thms

public section

namespace Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode.Versioned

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

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{0,0} κ} {Ψ : Type}
  {slots : List Bool} {seed : V} {names : Fin ((layout slots).length + 2) ≃ K}
  {registers : List V} {source target : CFG V K P.Instr} {lit : P.Instr → Option Bool}
  (l : Checked (P := P) (seed := seed) (names := names) registers source lit)
  (r : Checked (P := P) (seed := seed) (names := names) registers target lit)
  (e : P.Instr ≃ Ψ) (configs : ConfigurationEnumeration (layout slots)) (sel sel' : Tag → Bool)

include configs in
theorem observes (M : CodedModel.{0,v} Ψ Bit) (input : V × Nat → Value Runtime)
    (seedValue : input (seed, 0) = encodeValue ULift.up M.caller.val) (s : M.store) :
    (l.compileRenameOpcode e).val.observeVersioned input M.handler s sel =
      l.observeVersioned input (reduct e M).handler s sel := by
  rw [(l.compileRenameOpcode e).val.observeVersioned_codedEntry configs sel M input seedValue s,
    l.observeVersioned_codedEntry configs sel (reduct e M) input seedValue s]
  exact observe_codedEntry_rebindOpcode (Q := renameSignature P e) e configs l
    (l.compileRenameOpcode e) sel M s

variable [DecidableEq P.Instr] (replies : ReplyEnumeration (Recognize.signature P.Instr))
  (input input' : Payload Bit → V × Nat → Value Runtime)

local notation "stores" => (fun c r => input c (r, 0))
local notation "stores'" => (fun c r => input' c (r, 0))
local notation "cutoff" => callersCutoff l r configs replies sel sel'
local notation "renamed" =>
  refinementSentence (Subtype.val (Checked.compileRenameOpcode l e))
    (Subtype.val (Checked.compileRenameOpcode r e)) sel sel'

theorem countermodel
    (bad : compareCallers? (some l) (some r) configs replies stores stores' sel sel' = some false) :
    ∃ (c : Payload Bit) (handler : Primitives P.Instr cutoff) (s : Fin cutoff),
      let M := reduct e.symm (CodedModel.mk (Fin cutoff) c handler)
      ¬ M.Sat renamed ∧
        ¬ (l.compileRenameOpcode e).val.observeVersioned (input c) M.handler s sel ≤
          (r.compileRenameOpcode e).val.observeVersioned (input' c) M.handler s sel' := by
  obtain ⟨c, handler, s, refutes, separates⟩ :=
    compareCallers_versioned_countermodel l r configs input input' sel sel' replies bad
  have seeds : ∀ c, input c (seed, 0) = encodeValue ULift.up c.val ∧
      input' c (seed, 0) = encodeValue ULift.up c.val := by
    classical
    by_contra h
    have unknown := (compareCallers_none_iff l r configs replies stores stores' sel sel').mpr h
    rw [bad] at unknown
    cases unknown
  let original : CodedModel P.Instr Bit := ⟨Fin cutoff, c, handler⟩
  let renamedModel := reduct e.symm original
  have back : reduct e renamedModel = original := reduct_inverse e original
  refine ⟨c, handler, s, ?_, ?_⟩
  · intro sat
    have old := (refinementSentence_compileRenameOpcode_sat_iff l r sel sel' e configs renamedModel).mp sat
    rw [back] at old
    exact refutes old
  · change ¬ (l.compileRenameOpcode e).val.observeVersioned (input c) renamedModel.handler s sel ≤
        (r.compileRenameOpcode e).val.observeVersioned (input' c) renamedModel.handler s sel'
    rw [observes l e configs sel renamedModel (input c) (seeds c).1 s,
      observes r e configs sel' renamedModel (input' c) (seeds c).2 s]
    have handlerBack : (reduct e renamedModel).handler = handler := by
      funext f arg state
      change handler (e.symm (e f)) arg state = handler f arg state
      rw [e.symm_apply_apply]
    rw [handlerBack]
    exact separates

end Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode.Versioned
