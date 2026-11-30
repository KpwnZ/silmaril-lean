module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Handled.Defs

/-! # Independent admission of lexical SSA in the ordered Bit profile -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

open Silmaril.SSA.LambdaRTL (CFG)
open LambdaSSA (FiniteCFG)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Tag)
open Identity (layout)
open Recognize (numberedInterface requestTypes LexicalNumberedReadback)

attribute [local instance] requestTypes

universe v

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{0, 0} κ}
  {slots : List Bool} {seed : V} {names : Fin ((layout slots).length + 2) ≃ K}
  {k : Nat} {literals : P.Instr → Option Bool}

/-- Both ordered exits carry the original unit payload and the same number
of explicit Bit fields. Field order is written in each exit packet. -/
def lexicalInterface {d : Nat} (seed : V) (names : Fin (d + 2) ≃ K) (k : Nat) : Interface κ V K :=
  { numberedInterface seed names with
    external := fun _ => .product .unit ((List.replicate k (.coprod .unit .unit)).foldr .product .unit) }

/-- Exact typed SSA admission and readback of the supplied lexical table. -/
structure LexicalChecked (source : CFG V K P.Instr) (literals : P.Instr → Option Bool) (k : Nat) where
  admitted : Entry.SSA P (lexicalInterface seed names k)
  source_eq : admitted.source = source
  profile : Profile slots literals k
  readback : LexicalNumberedReadback (P := P) (seed := seed) (names := names) source profile.expected

/-- Admit a literal lexical table at the shared argument-plus-unit profile,
then reconstruct its exact numbered dispatcher, including its written outputs. -/
def admitLexical? [DecidableEq κ] [DecidableEq P.Instr]
    (source : CFG V K P.Instr) (literals : P.Instr → Option Bool) (k : Nat) :
    Option (LexicalChecked (P := P) (seed := seed) (names := names) source literals k) :=
  if count : source.blocks.length = (layout slots).length then
    let R i := .product (Identity.argumentType (Fin.cast count i)) .unit
    match h : Entry.SSA.admit (I := lexicalInterface seed names k) source R with
    | none => none
    | some a =>
      have same : a.source = source := by
        unfold Entry.SSA.admit at h
        split at h
        · cases h
        · split at h
          · cases h
            rfl
          · cases h
      let found := Recognize.checkLexicalNumberedReadback (P := P) (seed := seed) (names := names)
        a.source a.count a.table.code a.accepted (readProfile literals k) Profile.expected
      found.map fun ⟨p, readback⟩ => ⟨a, same, p, same ▸ readback⟩
  else none

/-- Run the independently supplied named SSA and handle the actual visible
requests. The decoder observes the written exit packet in order. -/
noncomputable def LexicalChecked.observe {σ : Type v} {source : CFG V K P.Instr}
    (ck : LexicalChecked (P := P) (seed := seed) (names := names) source literals k) (input : V → Value Runtime)
    (handler : Syntax.StatePrimitives P.Instr σ) (s : σ) (selected : Tag → Bool) :=
  let A := resultType k
  let tree := CFG.Cyclic.runSSA (treeModel (LiveBit.rawWithLiterals literals)) ck.admitted.source input >>= fun out =>
    pure (FiniteCFG.packedTreeOutput (treeExitNumber (numberedInterface (κ := κ) seed names).exits out))
  Handled.observe handler (constructorDecoder A) tree s selected A

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
