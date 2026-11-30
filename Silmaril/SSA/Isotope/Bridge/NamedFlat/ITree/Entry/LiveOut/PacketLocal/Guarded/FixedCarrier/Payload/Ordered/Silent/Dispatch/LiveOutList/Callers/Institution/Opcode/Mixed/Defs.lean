module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Opcode.Composition.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Handled.Mixed.Defs

/-! # Literal opcode translation of independent lexical admissions -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

open Silmaril.SSA.LambdaRTL (CFG)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Tag)
open Recognize (numberedInterface LexicalNumberedReadback)
open Identity (layout)

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{0, 0} κ} {Ψ : Type}
  {slots : List Bool} {seed : V} {names : Fin ((layout slots).length + 2) ≃ K}
  {source : CFG V K P.Instr} {lit : P.Instr → Option Bool} {k : Nat} {registers : List V}

/-- Transport the typed lexical admission, numbered elaboration and exact
row reconstruction of the literal SSA source. This uses only its original
lexical certificate. -/
def LexicalChecked.renameOpcode
    (ck : LexicalChecked (P := P) (seed := seed) (names := names) source lit k) (e : P.Instr ≃ Ψ) :
    LexicalChecked (P := renameSignature P e) (seed := seed) (names := names) (source.mapOp e) (lit ∘ e.symm) k :=
  let admitted := ck.admitted.map (renameSignatureHom P e)
  let profile := ck.profile.renameOpcode e
  have count : (source.mapOp e).blocks.length = (layout slots).length := by
    simpa only [CFG.mapOp, List.length_map] using ck.readback.count
  let readback : LexicalNumberedReadback (P := renameSignature P e) (seed := seed) (names := names)
      (source.mapOp e) profile.expected :=
    ⟨count, by
      change elaborateAt (source.mapOp e) (numberedInterface (κ := κ) seed names).exits
        (fun _ => seed) _ count = _
      rw [elaborateAt_mapOp e _ _ _ _ ck.readback.count count, ck.readback.accepted]
      exact congrArg some (ck.profile.expected_renameOpcode e).symm,
      fun i => (labelIndex_mapOp e source _ (names i)).trans (ck.readback.numbered i)⟩
  ⟨admitted, congrArg (CFG.mapOp e) ck.source_eq, profile, readback⟩

/-- Translate either admission at the same numbered packet interface. -/
def HandledEndpoint.renameOpcode
    (endpoint : HandledEndpoint (P := P) (seed := seed) (names := names) registers lit) (e : P.Instr ≃ Ψ) :
    HandledEndpoint (P := renameSignature P e) (seed := seed) (names := names) registers (lit ∘ e.symm) :=
  match endpoint with
  | .rtl ck => .rtl (ck.compileRenameOpcode e).val
  | .ssa ck => .ssa (ck.renameOpcode e)

def OpcodeSentence.ofHandled
    (left right : HandledEndpoint (P := P) (seed := seed) (names := names) registers lit)
    (selected selected' : Tag → Bool) : OpcodeSentence P.Instr slots registers.length :=
  ⟨lit, left.profile, right.profile, selected, selected'⟩

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
