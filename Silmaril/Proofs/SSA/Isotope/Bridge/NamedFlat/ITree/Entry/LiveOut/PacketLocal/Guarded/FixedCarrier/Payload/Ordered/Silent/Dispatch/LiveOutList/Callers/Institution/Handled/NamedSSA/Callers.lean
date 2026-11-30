module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Handled.NamedSSA.Callers.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Handled.NamedSSA.Thms

public section

namespace Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Lexical

open Silmaril.Isotope
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
open Silmaril.SSA.LambdaRTL (CFG)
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
  {source target : CFG V K P.Instr} {literals : P.Instr → Option Bool} {k : Nat}
  (lower : LexicalChecked (P := P) (seed := seed) (names := names) source literals k)
  (upper : LexicalChecked (P := P) (seed := seed) (names := names) target literals k)
  (configs : ConfigurationEnumeration (layout slots))
  (stores stores' : CallerStores V) (selected selected' : Tag → Bool)

local notation "sentence" => lexicalRefinementSentence lower upper selected selected'
include configs in
theorem sat_iff (M : CodedModel.{0,v} P.Instr Bit)
    (agrees : stores M.caller seed = encodeValue ULift.up M.caller.val)
    (agrees' : stores' M.caller seed = encodeValue ULift.up M.caller.val) :
    M.Sat sentence ↔ ∀ s : M.store,
      lower.observe (stores M.caller) M.handler s selected ≤
        upper.observe (stores' M.caller) M.handler s selected' := by
  unfold lexicalRefinementSentence
  rw [CodedModel.sat_le_iff]
  exact forall_congr' fun s => by
    rw [lower.observe_codedEntry configs M _ agrees s selected,
      upper.observe_codedEntry configs M _ agrees' s selected']
    rfl

variable [DecidableEq P.Instr] (replies : ReplyEnumeration (Recognize.signature P.Instr))

local notation "answer" => compareLexicalCallers? (some lower) (some upper)
  configs replies stores stores' selected selected'
local notation "cutoff" => lexicalCallersCutoff lower upper configs replies selected selected'

theorem rejects (no : answer = some false) :
    ∃ (caller : Payload Bit) (handler : Primitives P.Instr cutoff) (s : Fin cutoff),
      let M : CodedModel P.Instr Bit := ⟨Fin cutoff, caller, handler⟩
      lower.profile.machine.checkProduct configs caller upper.profile.machine replies selected selected' = false ∧
        ¬ M.Sat sentence ∧
        ¬ lower.observe (stores caller) handler s selected ≤ upper.observe (stores' caller) handler s selected' := by
  obtain ⟨caller, handler, s, failed, bad⟩ := compareMachineCallers_rejection_witness
    seed lower.profile.machine upper.profile.machine configs replies stores stores' selected selected' no
  obtain ⟨left, right⟩ := compareMachineCallers_seeds
    seed lower.profile.machine upper.profile.machine configs replies stores stores' selected selected' no caller
  have separates : ¬ lower.observe (stores caller) handler s selected ≤
      upper.observe (stores' caller) handler s selected' := by
    intro compared
    apply bad
    rw [← lower.observe_machine configs caller _ left handler s selected,
      ← upper.observe_machine configs caller _ right handler s selected']
    exact compared
  let M : CodedModel P.Instr Bit := ⟨Fin cutoff, caller, handler⟩
  exact ⟨caller, handler, s, failed,
    fun sat => separates ((sat_iff lower upper configs stores stores' selected selected' M left right).mp sat s),
    separates⟩

theorem cutoff_iff :
    answer = some true ↔
      (∀ caller : Payload Bit,
      stores caller seed = encodeValue ULift.up caller.val ∧ stores' caller seed = encodeValue ULift.up caller.val) ∧ ∀ (caller : Payload Bit) (handler : Primitives P.Instr cutoff),
      (CodedModel.mk (Fin cutoff) caller handler).Sat sentence := by
  constructor
  · intro yes
    have seeds := compareMachineCallers_seeds
      seed lower.profile.machine upper.profile.machine configs replies stores stores' selected selected' yes
    refine ⟨seeds, fun caller handler => ?_⟩
    obtain ⟨left, right⟩ := seeds caller
    let M : CodedModel P.Instr Bit := ⟨Fin cutoff, caller, handler⟩
    apply (sat_iff lower upper configs stores stores' selected selected' M left right).mpr
    intro s
    rw [lower.observe_machine configs caller _ left handler s selected,
      upper.observe_machine configs caller _ right handler s selected']
    exact compareMachineCallers_acceptance_sound seed lower.profile.machine upper.profile.machine
      configs replies stores stores' selected selected' yes caller handler s
  · rintro ⟨seeds, all⟩
    cases h : answer with
    | none =>
      exact ((compareMachineCallers_none_iff seed lower.profile.machine upper.profile.machine
        configs replies stores stores' selected selected').mp h seeds).elim
    | some b =>
      cases b with
      | true => rfl
      | false =>
        obtain ⟨caller, handler, _, _, refutes, _⟩ := rejects lower upper configs stores stores'
          selected selected' replies h
        exact (refutes (all caller handler)).elim

end Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Lexical
