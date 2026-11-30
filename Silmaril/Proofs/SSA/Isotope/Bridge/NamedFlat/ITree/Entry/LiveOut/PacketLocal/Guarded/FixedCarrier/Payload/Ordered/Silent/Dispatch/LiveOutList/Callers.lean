module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Defs

public section

namespace Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

open Silmaril.Isotope
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch
open Silmaril.SSA.LambdaRTL (CFG)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands
  (ConfigurationEnumeration ReplyEnumeration)
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Tag)
open Recognize (Bit numberedInterface requestTypes encodeValue)
open Identity (layout)
open LiveBit (rawWithLiterals)
open Syntax (Payload StatePrimitives Primitives)

attribute [local instance] requestTypes

universe v

private theorem caller_cases (caller : Payload Bit) : ∃ b, caller = callerBit b := by
  obtain ⟨value, typed⟩ := caller
  cases typed with
  | inl h => cases h; exact ⟨false, rfl⟩
  | inr h => cases h; exact ⟨true, rfl⟩

theorem seeds_match_iff {V : Type 1} (seed : V) (stores : CallerStores V) :
    seedsMatch seed stores = true ↔ ∀ caller, stores caller seed = encodeValue ULift.up caller.val := by
  simp only [seedsMatch, Bool.and_eq_true, Silent.matchesCaller_iff]
  constructor
  · intro both caller
    obtain ⟨b, rfl⟩ := caller_cases caller
    cases b
    · exact both.1
    · exact both.2
  · exact fun all => ⟨all _, all _⟩

section Machine

variable {Φ : Type} {V : Type 1} {slots : List Bool} {A : Syntax.Ty} [DecidableEq Φ]
  (seed : V) (lower upper : Machine Φ slots A)
  (configs : ConfigurationEnumeration (layout slots)) (replies : ReplyEnumeration (Recognize.signature Φ))
  (stores stores' : CallerStores V) (selected selected' : Tag → Bool)

local notation "answer" =>
  compareMachineCallers? seed (some lower) (some upper) configs replies stores stores' selected selected'
local notation "cutoff" => machineCallersCutoff lower upper configs replies selected selected'
local notation "checkAt" => fun caller => lower.checkProduct configs caller upper replies selected selected'

private theorem gate_iff :
    (seedsMatch seed stores && seedsMatch seed stores') = true ↔
      ∀ caller : Payload Bit,
        stores caller seed = encodeValue ULift.up caller.val ∧ stores' caller seed = encodeValue ULift.up caller.val := by
  rw [Bool.and_eq_true, seeds_match_iff, seeds_match_iff]
  exact forall_and.symm

theorem machine_none_iff :
    answer = none ↔ ¬ (∀ caller : Payload Bit,
      stores caller seed = encodeValue ULift.up caller.val ∧ stores' caller seed = encodeValue ULift.up caller.val) := by
  simp only [compareMachineCallers?]
  split
  · rename_i gate
    simp [(gate_iff seed stores stores').mp gate]
  · rename_i gate
    exact ⟨fun _ all => gate ((gate_iff seed stores stores').mpr all), fun _ => rfl⟩

theorem machine_seeds {b : Bool} (known : answer = some b) :
    ∀ caller : Payload Bit,
      stores caller seed = encodeValue ULift.up caller.val ∧ stores' caller seed = encodeValue ULift.up caller.val := by
  simp only [compareMachineCallers?] at known
  split at known
  · rename_i gate
    exact (gate_iff seed stores stores').mp gate
  · cases known

theorem machine_accepts {σ : Type v} (yes : answer = some true)
    (caller : Payload Bit) (prim : StatePrimitives Φ σ) (s : σ) :
    lower.observeAt configs caller ⟨0, caller⟩ prim s selected ≤
      upper.observeAt configs caller ⟨0, caller⟩ prim s selected' := by
  simp only [compareMachineCallers?] at yes
  split at yes
  · have accepted : checkAt caller = true := by
      obtain ⟨zero, one⟩ := Bool.and_eq_true_iff.mp (Option.some.inj yes)
      obtain ⟨b, rfl⟩ := caller_cases caller
      cases b
      · exact zero
      · exact one
    exact lower.acceptance_sound configs caller upper replies selected selected' accepted prim s
  · cases yes

theorem machine_rejects (no : answer = some false) :
    ∃ (caller : Payload Bit) (prim : Primitives Φ cutoff) (s : Fin cutoff),
      checkAt caller = false ∧
      ¬ lower.observeAt configs caller ⟨0, caller⟩ prim s selected ≤
        upper.observeAt configs caller ⟨0, caller⟩ prim s selected' := by
  simp only [compareMachineCallers?] at no
  split at no
  · obtain ⟨b, failed⟩ : ∃ b, checkAt (callerBit b) = false := by
      rcases Bool.and_eq_false_iff.mp (Option.some.inj no) with bad | bad
      · exact ⟨false, bad⟩
      · exact ⟨true, bad⟩
    let caller := callerBit b
    have bound : lower.productCutoff configs caller upper replies selected selected' ≤ cutoff := by
      cases b
      · exact le_max_left _ _
      · exact le_max_right _ _
    obtain ⟨prim, s, bad⟩ := lower.rejection_witness_of_le configs caller upper
      replies selected selected' bound failed
    exact ⟨caller, prim, s, failed, bad⟩
  · cases no

end Machine

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{0, 0} κ} [DecidableEq P.Instr]
  {slots : List Bool} {seed : V} {names : Fin ((layout slots).length + 2) ≃ K}
  {registers : List V} {source target : CFG V K P.Instr} {literals : P.Instr → Option Bool}
  (lower : LiveOutList.Checked (P := P) (seed := seed) (names := names) registers source literals)
  (upper : LiveOutList.Checked (P := P) (seed := seed) (names := names) registers target literals)
  (configs : ConfigurationEnumeration (layout slots)) (replies : ReplyEnumeration (Recognize.signature P.Instr))
  (stores stores' : CallerStores V) (selected selected' : Tag → Bool)

local notation "verdict" =>
  compareCallers? (some lower) (some upper) configs replies stores stores' selected selected'
local notation "cutoff" => callersCutoff lower upper configs replies selected selected'

theorem none_iff :
    verdict = none ↔ ¬ (∀ caller : Payload Bit,
      stores caller seed = encodeValue ULift.up caller.val ∧ stores' caller seed = encodeValue ULift.up caller.val) :=
  machine_none_iff seed lower.profile.machine upper.profile.machine configs replies stores stores' selected selected'

theorem accepts {σ : Type v} (yes : verdict = some true)
    (caller : Payload Bit) (prim : StatePrimitives P.Instr σ) (s : σ) :
    observeNamed source names registers (stores caller) literals prim s selected ≤
      observeNamed target names registers (stores' caller) literals prim s selected' := by
  obtain ⟨left, right⟩ := machine_seeds seed lower.profile.machine upper.profile.machine
    configs replies stores stores' selected selected' yes caller
  rw [lower.observe_normalized configs caller (stores caller) left,
    upper.observe_normalized configs caller (stores' caller) right]
  exact machine_accepts seed lower.profile.machine upper.profile.machine configs replies stores stores'
    selected selected' yes caller prim s

theorem rejects (no : verdict = some false) :
    ∃ (caller : Payload Bit) (prim : Primitives P.Instr cutoff) (s : Fin cutoff),
      LiveOutList.compare? (some lower) (some upper) configs replies caller (stores caller) (stores' caller) selected selected' = some false ∧
      ¬ observeNamed source names registers (stores caller) literals prim s selected ≤
        observeNamed target names registers (stores' caller) literals prim s selected' := by
  obtain ⟨caller, prim, s, failed, bad⟩ := machine_rejects seed lower.profile.machine upper.profile.machine
    configs replies stores stores' selected selected' no
  obtain ⟨left, right⟩ := machine_seeds seed lower.profile.machine upper.profile.machine
    configs replies stores stores' selected selected' no caller
  refine ⟨caller, prim, s, ?_, ?_⟩
  · simp only [LiveOutList.compare?, (Silent.matchesCaller_iff _ _).mpr left,
      (Silent.matchesCaller_iff _ _).mpr right, Bool.and_self, ↓reduceIte]
    exact congrArg some failed
  · intro compared
    apply bad
    rw [← lower.observe_normalized configs caller (stores caller) left prim s selected,
      ← upper.observe_normalized configs caller (stores' caller) right prim s selected']
    exact compared

end Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
