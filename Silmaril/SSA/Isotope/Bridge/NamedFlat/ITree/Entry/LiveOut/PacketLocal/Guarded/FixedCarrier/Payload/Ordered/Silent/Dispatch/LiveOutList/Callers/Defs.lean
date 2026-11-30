module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Thms

/-! # Compare an admitted named dispatcher at both caller Bits -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

open Silmaril.SSA.LambdaRTL (CFG)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands
  (ConfigurationEnumeration ReplyEnumeration)
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Tag)
open Recognize (Bit numberedInterface requestTypes encodeValue)
open Identity (layout)
open PacketDispatch (Machine)
open LiveBit (rawWithLiterals)
open Syntax (Payload StatePrimitives Primitives)

attribute [local instance] requestTypes

/-- The two inhabitants of the caller type, in left-to-right sum order. -/
def callerBit : Bool → Payload Bit
  | false => ⟨.inl .unit, .inl .unit⟩
  | true => ⟨.inr .unit, .inr .unit⟩

/-- Each caller supplies a store at the original named entry. -/
abbrev CallerStores (V : Type 1) := Payload Bit → V → Value Runtime

def seedsMatch {V : Type 1} (seed : V) (stores : CallerStores V) : Bool :=
  Silent.matchesCaller (callerBit false) (stores (callerBit false) seed) &&
    Silent.matchesCaller (callerBit true) (stores (callerBit true) seed)

section Machine

variable {Φ : Type} {V : Type 1} {slots : List Bool} {A : Syntax.Ty} [DecidableEq Φ]

/-- The shared whole-input cutoff is the maximum of the two caller cutoffs. -/
def machineCallersCutoff (lower upper : Machine Φ slots A)
    (configs : ConfigurationEnumeration (layout slots)) (replies : ReplyEnumeration (Recognize.signature Φ))
    (selected selected' : Tag → Bool) : Nat :=
  max (lower.productCutoff configs (callerBit false) upper replies selected selected')
    (lower.productCutoff configs (callerBit true) upper replies selected selected')

/-- Use the same seed gate and caller products for every exact admission
that provides the common packet dispatcher. -/
def compareMachineCallers? (seed : V) (left right : Option (Machine Φ slots A))
    (configs : ConfigurationEnumeration (layout slots)) (replies : ReplyEnumeration (Recognize.signature Φ))
    (stores stores' : CallerStores V) (selected selected' : Tag → Bool) : Option Bool :=
  match left, right with
  | some lower, some upper =>
    if seedsMatch seed stores && seedsMatch seed stores' then
      some (lower.checkProduct configs (callerBit false) upper replies selected selected' &&
        lower.checkProduct configs (callerBit true) upper replies selected selected')
    else none
  | _, _ => none

end Machine

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{0, 0} κ} [DecidableEq P.Instr]
  {slots : List Bool} {seed : V} {names : Fin ((layout slots).length + 2) ≃ K}
  {registers : List V} {source target : CFG V K P.Instr} {literals : P.Instr → Option Bool}

section Checked

variable (lower : Checked (P := P) (seed := seed) (names := names) registers source literals)
  (upper : Checked (P := P) (seed := seed) (names := names) registers target literals)
  (configs : ConfigurationEnumeration (layout slots)) (replies : ReplyEnumeration (Recognize.signature P.Instr))
  (selected selected' : Tag → Bool)

/-- The largest of the two existing reachable-pair cutoffs suffices. -/
def callersCutoff : Nat :=
  machineCallersCutoff lower.profile.machine upper.profile.machine configs replies selected selected'

end Checked

/-- Check both typed callers after the exact admissions and all four seed
bindings have been checked. A failed admission or binding gives unknown. -/
def compareCallers?
    (left : Option (Checked (P := P) (seed := seed) (names := names) registers source literals))
    (right : Option (Checked (P := P) (seed := seed) (names := names) registers target literals))
    (configs : ConfigurationEnumeration (layout slots)) (replies : ReplyEnumeration (Recognize.signature P.Instr))
    (stores stores' : CallerStores V) (selected selected' : Tag → Bool) : Option Bool :=
  compareMachineCallers? seed (left.map fun ck => ck.profile.machine)
    (right.map fun ck => ck.profile.machine) configs replies stores stores' selected selected'

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
