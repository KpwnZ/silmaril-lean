module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Heap.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.Shared.UniqueRef
open Iris Iris.BI Iris.Std Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private theorem shift_shift (l : Location) (a b : Int) :
    (l.shift a).shift b = l.shift (a + b) := by
  cases l
  simp [Location.shift, Int.add_assoc]

private theorem mapstoVec_append (l : Location) (q : Qp) (vs ws : List Value) :
    mapstoVec (GF := GF) l q (vs ++ ws) ⊣⊢
      mapstoVec l q vs ∗ mapstoVec (l.shift vs.length) q ws := by
  induction vs generalizing l with
  | nil =>
    simp only [List.nil_append, List.length_nil, Int.ofNat_zero, mapstoVec]
    have zero : l.shift 0 = l := by cases l; simp [Location.shift]
    rw [zero]
    exact ⟨by iintro H; iframe H, by iintro ⟨_, H⟩; iexact H⟩
  | cons v vs ih =>
    have step : (l.shift 1).shift vs.length = l.shift (v :: vs).length := by
      rw [shift_shift]
      congr 1
      simp [Int.add_comm]
    simp only [List.cons_append, mapstoVec]
    rw [(ih (l.shift 1)).to_eq, step]
    exact sep_assoc.symm

theorem sumHeader_fractional (l : Location) (i size maxSize : Nat) :
    Fractional (sumHeader (GF := GF) l i size maxSize) where
  fractional q r := by
    simp only [sumHeader]
    constructor
    · iintro ⟨Htag, %pad, %len, Hpad⟩
      icases (Fractional.fractional (Φ := fun p => mapsto (GF := GF) l p (.lit (.int i))) q r).mp $$
        Htag with ⟨Htag1, Htag2⟩
      have halves := (mapstoVec_fractional (GF := GF) (l.shift (1 + (size : Int))) pad).fractional q r
      icases halves.mp $$ Hpad with ⟨Hpad1, Hpad2⟩
      isplitl [Htag1 Hpad1]
      · iframe Htag1
        iexists pad
        iframe Hpad1 %len
      · iframe Htag2
        iexists pad
        iframe Hpad2 %len
    · iintro ⟨⟨Htag1, %pad1, %len1, Hpad1⟩, ⟨Htag2, %pad2, %len2, Hpad2⟩⟩
      have lengths : pad1.length = pad2.length := by omega
      isplitl [Htag1 Htag2]
      · iapply (Fractional.fractional (Φ := fun p => mapsto (GF := GF) l p (.lit (.int i))) q r).mpr
        iframe Htag1 Htag2
      icases (mapstoVec_op (GF := GF) (l.shift (1 + (size : Int))) q r lengths).mp $$
        [$Hpad1 $Hpad2] with ⟨_, Hpad⟩
      iexists pad1
      iframe Hpad %len1

theorem sum_ownership_has_size (types : List (PackedType GF)) :
    OwnershipHasSize (sumOwnership types) (1 + sumPayloadSize types) := by
  intro tid vs
  iunfold sumOwnership
  iintro ⟨%i, H⟩
  cases lookup : types[i]? with
  | none =>
    isimp only [lookup] at H
    iexfalso
    iexact H
  | some ty =>
    isimp only [lookup] at H
    icases H with ⟨%_payload, %_padding, _, %len, _⟩
    ipureintro
    exact len

private def splitPayload (types : List (PackedType GF)) (tid : NaInvPoolName)
    (l : Location) (i : Nat) : IProp GF :=
  match types[i]? with
  | none => iprop(False)
  | some ty => iprop(sumHeader l i ty.size (sumPayloadSize types) 1 ∗
      ownedCells (l.shift 1) ty.own tid)

private theorem split_sum_mt (types : List (PackedType GF)) (tid : NaInvPoolName) (l : Location) :
    ownedCells l (sumOwnership types) tid ⊣⊢ ∃ i : Nat, splitPayload types tid l i := by
  constructor
  · iunfold ownedCells, sumOwnership
    iintro ⟨%vs, Hcells, %i, H⟩
    cases lookup : types[i]? with
    | none =>
      isimp only [lookup] at H
      iexfalso
      iexact H
    | some ty =>
      isimp only [lookup] at H
      icases H with ⟨%payload, %padding, %shape, %len, Hown⟩
      have sized : ty.own tid payload ⊢ ⌜payload.length = ty.size⌝ := ty.property.2.1 tid payload
      ihave %size := sized $$ Hown
      subst vs
      isimp only [List.cons_append, mapstoVec] at Hcells
      icases Hcells with ⟨Htag, Hcells⟩
      icases (mapstoVec_append (l.shift 1) 1 payload padding).mp $$ Hcells with ⟨Hpayload, Hpad⟩
      isimp only [shift_shift, size] at Hpad
      iexists i
      isimp only [splitPayload, lookup, sumHeader, ownedCells]
      isplitl [Htag Hpad]
      · iframe Htag
        iexists padding
        iframe Hpad
        ipureintro
        simp only [List.length_cons, List.length_append] at len
        omega
      · iexists payload
        iframe Hpayload Hown
  · iintro ⟨%i, H⟩
    cases lookup : types[i]? with
    | none =>
      isimp only [splitPayload, lookup] at H
      iexfalso
      iexact H
    | some ty =>
      isimp only [splitPayload, lookup, sumHeader, ownedCells] at H
      icases H with ⟨⟨Htag, %padding, %paddingSize, Hpad⟩, ⟨%payload, Hpayload, Hown⟩⟩
      have sized : ty.own tid payload ⊢ ⌜payload.length = ty.size⌝ := ty.property.2.1 tid payload
      ihave %size := sized $$ Hown
      have address : l.shift (1 + (ty.size : Int)) = (l.shift 1).shift payload.length := by
        rw [shift_shift, size]
      isimp only [address] at Hpad
      iunfold ownedCells
      iexists (.lit (.int i) :: payload ++ padding)
      isplitl [Htag Hpad Hpayload]
      · isimp only [List.cons_append, mapstoVec]
        iframe Htag
        iapply (mapstoVec_append (l.shift 1) 1 payload padding).mpr
        iframe Hpayload Hpad
      · iunfold sumOwnership
        iexists i
        isimp only [lookup]
        iexists payload, padding
        iframe Hown
        isplitl []
        · ipureintro
          rfl
        · ipureintro
          simp only [List.length_cons, List.length_append]
          omega

theorem sum_shared_persistent (types : List (PackedType GF)) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) : Persistent (sumShared types κ tid l) := by
  unfold sumShared
  have all (i : Nat) : Persistent (match types[i]? with
    | none => iprop(False)
    | some ty => iprop(fracturedBorrow κ (sumHeader l i ty.size (sumPayloadSize types)) ∗
        ty.shared κ tid (l.shift 1))) := by
    cases types[i]? with
    | none => infer_instance
    | some ty =>
      letI : Persistent (ty.shared κ tid (l.shift 1)) := ty.property.1 κ tid (l.shift 1)
      infer_instance
  exact exists_persistent _ (h := all)

theorem sum_share (types : List (PackedType GF)) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) (q : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (ownedCells l (sumOwnership types) tid) -∗
      lft_tok G.atomicName q κ ={E}=∗ sumShared types κ tid l ∗ lft_tok G.atomicName q κ := by
  iintro #HLft Hbor Htok
  ihave #Hctx := HLft
  iunfold lftCtx at Hctx
  ihave Hsplit := bor_iff κ (ownedCells l (sumOwnership types) tid)
    iprop(∃ i, splitPayload types tid l i) $$ [] Hbor
  · inext
    iintro !>
    isplit
    · iintro H
      iapply (split_sum_mt types tid l).mp $$ H
    · iintro H
      iapply (split_sum_mt types tid l).mpr $$ H
  imod bor_exists G.atomicName G.intersectionName κ (splitPayload types tid l) E hE $$
    Hctx Hsplit with ⟨%i, Hbor⟩
  cases lookup : types[i]? with
  | none =>
    isimp only [splitPayload, lookup] at Hbor
    imod bor_persistent_tok G.atomicName G.intersectionName κ iprop(False) q E hE $$
      Hctx Hbor Htok with ⟨Hbad, _⟩
    imod Hbad with ⟨⟩
  | some ty =>
    isimp only [splitPayload, lookup] at Hbor
    imod bor_sep G.atomicName G.intersectionName κ
      (sumHeader l i ty.size (sumPayloadSize types) 1) (ownedCells (l.shift 1) ty.own tid) E hE $$
      Hctx Hbor with ⟨Hheader, Hpayload⟩
    have share : ⊢ lftCtx -∗
        bor G.atomicName G.intersectionName κ (ownedCells (l.shift 1) ty.own tid) -∗
        lft_tok G.atomicName q κ ={E}=∗ ty.shared κ tid (l.shift 1) ∗ lft_tok G.atomicName q κ :=
      ty.toPointee.share κ tid (l.shift 1) q E hE
    imod share $$ HLft Hpayload Htok with ⟨Hshared, Htok⟩
    imod bor_fracture_tok κ (sumHeader l i ty.size (sumPayloadSize types)) q E hE $$
      HLft Hheader Htok with ⟨Hheader, Htok⟩
    imodintro
    iframe Htok
    iunfold sumShared
    iexists i
    isimp only [lookup]
    iframe Hheader Hshared

theorem sum_shared_shorten (types : List (PackedType GF)) (κ κ' : Lft) (tid : NaInvPoolName)
    (l : Location) :
    ⊢ lft_incl G.atomicName κ' κ -∗ sumShared types κ tid l -∗ sumShared types κ' tid l := by
  iunfold sumShared
  iintro #Hincl ⟨%i, H⟩
  cases lookup : types[i]? with
  | none =>
    isimp only [lookup] at H
    iexfalso
    iexact H
  | some ty =>
    isimp only [lookup] at H
    icases H with ⟨Hheader, Hshared⟩
    iexists i
    isimp only [lookup]
    isplitl [Hheader]
    · iapply frac_bor_shorten κ' κ (sumHeader l i ty.size (sumPayloadSize types)) $$ Hincl Hheader
    · have shorten : ⊢ lft_incl G.atomicName κ' κ -∗
          ty.shared κ tid (l.shift 1) -∗ ty.shared κ' tid (l.shift 1) :=
        ty.toPointee.shorten κ κ' tid (l.shift 1)
      iapply shorten $$ Hincl Hshared

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed
