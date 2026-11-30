module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Handled.NamedSSA.Callers.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Handled.NamedSSA.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Handled.NamedSSA.Callers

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
/-- With the two admitted seed bindings, the packed sentence compares the
actual handled lexical endpoints at every state of this model. -/
theorem lexicalRefinementSentence_sat_iff (M : CodedModel.{0,v} P.Instr Bit)
    (agrees : stores M.caller seed = encodeValue ULift.up M.caller.val)
    (agrees' : stores' M.caller seed = encodeValue ULift.up M.caller.val) :
    M.Sat sentence ↔ ∀ s : M.store,
      lower.observe (stores M.caller) M.handler s selected ≤
        upper.observe (stores' M.caller) M.handler s selected' :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Lexical.sat_iff
    lower upper configs stores stores' selected selected' M agrees agrees'

variable [DecidableEq P.Instr] (replies : ReplyEnumeration (Recognize.signature P.Instr))

local notation "answer" => compareLexicalCallers? (some lower) (some upper)
  configs replies stores stores' selected selected'
local notation "cutoff" => lexicalCallersCutoff lower upper configs replies selected selected'
/-- With both admissions supplied, unknown is exactly failure of one of
the caller seed checks. -/
theorem compareLexicalCallers_none_iff : answer = none ↔ ¬ (∀ caller : Payload Bit,
      stores caller seed = encodeValue ULift.up caller.val ∧ stores' caller seed = encodeValue ULift.up caller.val) :=
  compareMachineCallers_none_iff seed lower.profile.machine upper.profile.machine
    configs replies stores stores' selected selected'

/-- Known rejection gives an actual caller and a deterministic handler
and initial state on the shared cutoff. This model falsifies the packed
sentence and separates the original handled SSA runners. -/
theorem compareLexicalCallers_rejection_witness (no : answer = some false) :
    ∃ (caller : Payload Bit) (handler : Primitives P.Instr cutoff) (s : Fin cutoff),
      let M : CodedModel P.Instr Bit := ⟨Fin cutoff, caller, handler⟩
      lower.profile.machine.checkProduct configs caller upper.profile.machine replies selected selected' = false ∧
        ¬ M.Sat sentence ∧
        ¬ lower.observe (stores caller) handler s selected ≤ upper.observe (stores' caller) handler s selected' :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Lexical.rejects
    lower upper configs stores stores' selected selected' replies no

/-- Acceptance characterizes valid seed bindings and satisfaction at both
typed caller Bits with every supported handler on the existing finite
cutoff. The coded model checks every initial state of that cutoff. -/
theorem compareLexicalCallers_cutoff_satisfies_iff :
    answer = some true ↔
      (∀ caller : Payload Bit,
      stores caller seed = encodeValue ULift.up caller.val ∧ stores' caller seed = encodeValue ULift.up caller.val) ∧ ∀ (caller : Payload Bit) (handler : Primitives P.Instr cutoff),
      (CodedModel.mk (Fin cutoff) caller handler).Sat sentence :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Lexical.cutoff_iff
    lower upper configs stores stores' selected selected' replies

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
