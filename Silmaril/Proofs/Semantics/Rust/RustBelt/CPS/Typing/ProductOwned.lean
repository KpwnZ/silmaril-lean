module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Owned.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.Borrow
open Iris Iris.BI Iris.Std
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem product_offset_eval (p : Expr) (l : Location) (off : Nat)
    (eval : evalPath p = some (.lit (.loc l))) :
    evalPath (productOffsetPath p off) = some (.lit (.loc (l.shift off))) := by
  simp [productOffsetPath, evalPath, eval]

private theorem offset_zero (l : Location) : l.shift 0 = l := by
  cases l
  simp [Location.shift]

private theorem offset_add (l : Location) (off width : Nat) :
    (l.shift off).shift width = l.shift (off + width : Nat) := by
  cases l
  simp [Location.shift, Int.add_assoc]

theorem hasty_ptr_offsets_offset (tid : NaInvPoolName) (p : Expr) (l : Location)
    (off₁ off₂ : Nat) (ptr : PackedType GF → Ownership GF) (types : List (PackedType GF))
    (eval : evalPath p = some (.lit (.loc l))) :
    typeCtx tid (hastyPtrOffsets (productOffsetPath p off₁) ptr types off₂) ⊣⊢
      typeCtx tid (hastyPtrOffsets p ptr types (off₁ + off₂)) := by
  induction types generalizing off₂ with
  | nil => exact .rfl
  | cons head types ih =>
    have fromShift := product_offset_eval (productOffsetPath p off₁) (l.shift off₁) off₂ (product_offset_eval p l off₁ eval)
    rw [offset_add] at fromShift
    have a := tctx_hasty_val' tid (productOffsetPath (productOffsetPath p off₁) off₂)
      (.lit (.loc (l.shift (off₁ + off₂ : Nat)))) (ptr head) fromShift
    have b := tctx_hasty_val' tid (productOffsetPath p (off₁ + off₂))
      (.lit (.loc (l.shift (off₁ + off₂ : Nat)))) (ptr head) (product_offset_eval p l (off₁ + off₂) eval)
    simp only [hastyPtrOffsets, typeCtx, Nat.add_assoc]
    exact sep_congr (a.trans b.symm) (ih (off₂ + head.size))

theorem product_base_of_offset {p : Expr} {off : Nat} {l' : Location}
    (eval : evalPath (productOffsetPath p off) = some (.lit (.loc l'))) :
    ∃ l : Location, evalPath p = some (.lit (.loc l)) ∧ l.shift off = l' := by
  unfold productOffsetPath at eval
  simp only [evalPath] at eval
  cases find : evalPath p with
  | none => simp [find] at eval
  | some v =>
    cases v with
    | recursive => simp [find] at eval
    | lit lit =>
      cases lit with
      | loc l => exact ⟨l, rfl, by simpa [find] using eval⟩
      | _ => simp [find] at eval

private theorem owned_entry_location (tid : NaInvPoolName) (p : Expr) (n : Nat) (ty : PackedType GF) :
    typeCtxEntry tid (.hasty p (ownProductPointer n ty)) ⊢
      ∃ l : Location, ⌜evalPath p = some (.lit (.loc l))⌝ ∗
        ownProductPointer n ty tid [.lit (.loc l)] := by
  iunfold typeCtxEntry
  iintro ⟨%v, %eval, Hown⟩
  by_cases good : ∃ l : Location, v = .lit (.loc l)
  · obtain ⟨l, rfl⟩ := good
    iexists l
    iframe %eval Hown
  · have invalid : ownProductPointer n ty tid [v] = iprop(False) := by
      cases v with
      | recursive => rfl
      | lit lit =>
        cases lit with
        | loc l => exact (good ⟨l, rfl⟩).elim
        | _ => rfl
    isimp only [invalid] at Hown
    iexfalso
    iexact Hown

theorem owned_prod2_at (n : Nat) (left right : PackedType GF) (tid : NaInvPoolName) (l : Location) :
    ownProductPointer n (packedProduct2 left right) tid [.lit (.loc l)] ⊣⊢
      ownProductPointer n left tid [.lit (.loc l)] ∗
        ownProductPointer n right tid [.lit (.loc (l.shift left.size))] := by
  have cells : ownedCells l (product2Ownership left right) tid ⊣⊢
      ownedCells l left.own tid ∗ ownedCells (l.shift left.size) right.own tid :=
    split_prod_mt left right tid 1 l
  have free := freeable_sz_split (GF := GF) n left.size right.size l
  exact (sep_congr (later_congr cells) (later_congr free)).trans
    ((sep_congr later_sep later_sep).trans sep_sep_sep_comm)

private theorem owned_unit_at (n : Nat) (tid : NaInvPoolName) (l : Location) :
    ⊢ ownProductPointer n (packedUnit (GF := GF)) tid [.lit (.loc l)] := by
  change ⊢ ▷ ownedCells l unitOwnership tid ∗ ▷ freeableSize n 0 l
  iunfold freeableSize
  isplitl []
  · inext
    iunfold ownedCells
    iexists ([] : List Value)
    isimp only [mapstoVec, unitOwnership]
    itrivial
  · inext
    itrivial

theorem owned_product_at_offset (tid : NaInvPoolName) (p : Expr) (l : Location)
    (eval : evalPath p = some (.lit (.loc l))) (n : Nat) (types : List (PackedType GF)) (off : Nat) :
    ownProductPointer n (packedProduct types) tid [.lit (.loc (l.shift off))] ⊣⊢
      typeCtx tid (hastyPtrOffsets p (ownProductPointer n) types off) := by
  induction types generalizing off with
  | nil =>
    change ownProductPointer n packedUnit tid [.lit (.loc (l.shift off))] ⊣⊢ True
    exact ⟨by iintro _; itrivial, by iintro _; iapply owned_unit_at n tid (l.shift off)⟩
  | cons head types ih =>
    have split := owned_prod2_at n head (packedProduct types) tid (l.shift off)
    rw [offset_add] at split
    exact split.trans (sep_congr
      (tctx_hasty_val' tid (productOffsetPath p off) (.lit (.loc (l.shift off)))
        (ownProductPointer n head) (product_offset_eval p l off eval)).symm
      (ih (off + head.size)))

private theorem pair_context (tid : NaInvPoolName) (p : Expr) (l : Location)
    (eval : evalPath p = some (.lit (.loc l))) (n : Nat) (left right : PackedType GF) :
    typeCtx tid [.hasty p (ownProductPointer n (packedProduct2 left right))] ⊣⊢
      typeCtx tid [.hasty p (ownProductPointer n left),
        .hasty (productOffsetPath p left.size) (ownProductPointer n right)] := by
  let whole := tctx_hasty_val' tid p (.lit (.loc l)) (ownProductPointer n (packedProduct2 left right)) eval
  let first := tctx_hasty_val' tid p (.lit (.loc l)) (ownProductPointer n left) eval
  let second := tctx_hasty_val' tid (productOffsetPath p left.size)
    (.lit (.loc (l.shift left.size))) (ownProductPointer n right) (product_offset_eval p l left.size eval)
  simp only [typeCtx]
  exact (sep_true.trans whole).trans
    ((owned_prod2_at n left right tid l).trans (sep_congr first.symm (second.symm.trans sep_true.symm)))

theorem tctx_split_own_prod2 (E : ExternalCtx) (L : LocalCtx) (p : Expr) (n : Nat)
    (left right : PackedType GF) :
    TypeCtxIncl E L [.hasty p (ownProductPointer n (packedProduct2 left right))]
      [.hasty p (ownProductPointer n left), .hasty (productOffsetPath p left.size) (ownProductPointer n right)] := by
  intro tid q
  isimp only [typeCtx]
  iintro _ _ HL ⟨Hptr, _⟩
  icases owned_entry_location tid p n (packedProduct2 left right) $$ Hptr with ⟨%l, %eval, Hptr⟩
  imodintro
  iframe HL
  have convert := (pair_context tid p l eval n left right).mp
  simp only [typeCtx] at convert
  iapply convert
  isplitl [Hptr]
  · iapply (tctx_hasty_val' tid p (.lit (.loc l)) _ eval).mpr $$ Hptr
  · itrivial

theorem tctx_merge_own_prod2 (E : ExternalCtx) (L : LocalCtx) (p : Expr) (n : Nat)
    (left right : PackedType GF) :
    TypeCtxIncl E L
      [.hasty p (ownProductPointer n left), .hasty (productOffsetPath p left.size) (ownProductPointer n right)]
      [.hasty p (ownProductPointer n (packedProduct2 left right))] := by
  intro tid q
  isimp only [typeCtx]
  iintro _ _ HL ⟨Hptr, Hright⟩
  icases owned_entry_location tid p n left $$ Hptr with ⟨%l, %eval, Hptr⟩
  imodintro
  iframe HL
  have convert := (pair_context tid p l eval n left right).mpr
  simp only [typeCtx] at convert
  iapply convert
  iframe Hright
  iapply (tctx_hasty_val' tid p (.lit (.loc l)) _ eval).mpr $$ Hptr

theorem tctx_split_own_prod (E : ExternalCtx) (L : LocalCtx) (p : Expr) (n : Nat)
    (types : List (PackedType GF)) :
    TypeCtxIncl E L [.hasty p (ownProductPointer n (packedProduct types))]
      (hastyPtrOffsets p (ownProductPointer n) types 0) := by
  intro tid q
  isimp only [typeCtx]
  iintro _ _ HL ⟨Hptr, _⟩
  icases owned_entry_location tid p n (packedProduct types) $$ Hptr with ⟨%l, %eval, Hptr⟩
  imodintro
  iframe HL
  have parts := (owned_product_at_offset tid p l eval n types 0).mp
  rw [Int.ofNat_zero, offset_zero] at parts
  iapply parts $$ Hptr

theorem tctx_merge_own_prod (E : ExternalCtx) (L : LocalCtx) (p : Expr) (n : Nat)
    (types : List (PackedType GF)) (nonempty : types ≠ []) :
    TypeCtxIncl E L (hastyPtrOffsets p (ownProductPointer n) types 0)
      [.hasty p (ownProductPointer n (packedProduct types))] := by
  cases types with
  | nil => exact (nonempty rfl).elim
  | cons head types =>
    intro tid q
    isimp only [hastyPtrOffsets, typeCtx]
    iintro _ _ HL ⟨Hptr, Htail⟩
    icases owned_entry_location tid (productOffsetPath p 0) n head $$ Hptr with ⟨%l', %found, Hptr⟩
    obtain ⟨l, eval, addr⟩ := product_base_of_offset found
    rw [Int.ofNat_zero, offset_zero] at addr
    subst l'
    imodintro
    iframe HL
    isplitl [Hptr Htail]
    · iapply (tctx_hasty_val' tid p (.lit (.loc l)) _ eval).mpr
      have parts := (owned_product_at_offset tid p l eval n (head :: types) 0).mpr
      rw [Int.ofNat_zero, offset_zero] at parts
      iapply parts
      isimp only [hastyPtrOffsets, typeCtx]
      iframe Htail
      iapply (tctx_hasty_val' tid (productOffsetPath p 0) (.lit (.loc l)) _ found).mpr $$ Hptr
    · itrivial

theorem tctx_merge_own_prod_nil (E : ExternalCtx) (L : LocalCtx) (p : Expr) (n : Nat)
    (l : Location) (eval : evalPath p = some (.lit (.loc l))) :
    TypeCtxIncl (GF := GF) E L [] [.hasty p (ownProductPointer n (packedProduct []))] := by
  intro tid q
  isimp only [typeCtx]
  iintro _ _ HL _
  imodintro
  iframe HL
  isplitl []
  · iapply (tctx_hasty_val' tid p (.lit (.loc l)) _ eval).mpr
    exact owned_unit_at n tid l
  · itrivial

theorem tctx_extract_product_components (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (ptr : PackedType GF → Ownership GF) (types : List (PackedType GF)) (off : Nat)
    (T rest : TypeCtx GF) (extract : ExtractProductComponents E L p ptr types off T rest) :
    TypeCtxExtractCtx E L (hastyPtrOffsets p ptr types off) T rest := by
  induction types generalizing off T with
  | nil =>
    change T = rest at extract
    subst T
    exact tctx_extract_ctx_nil E L rest
  | cons head types ih =>
    obtain ⟨middle, take, tail⟩ := extract
    exact tctx_extract_ctx_hasty E L (productOffsetPath p off) (ptr head) take
      (ih (off + head.size) middle tail)

theorem tctx_extract_split_own_prod (E : ExternalCtx) (L : LocalCtx) (p p' : Expr) (n : Nat)
    (types : List (PackedType GF)) (own : Ownership GF) (T rest : TypeCtx GF)
    (take : TypeCtxExtractHasty E L p' own (hastyPtrOffsets p (ownProductPointer n) types 0) rest) :
    TypeCtxExtractHasty E L p' own (.hasty p (ownProductPointer n (packedProduct types)) :: T) (rest ++ T) :=
  tctx_incl_frame_r E L T (tctx_incl_trans E L (tctx_split_own_prod E L p n types) take)

theorem tctx_extract_merge_own_prod (E : ExternalCtx) (L : LocalCtx) (p : Expr) (n : Nat)
    (types : List (PackedType GF)) (T rest : TypeCtx GF) (nonempty : types ≠ [])
    (extract : ExtractProductComponents E L p (ownProductPointer n) types 0 T rest) :
    TypeCtxExtractHasty E L p (ownProductPointer n (packedProduct types)) T rest := by
  let parts := hastyPtrOffsets p (ownProductPointer n) types 0
  let whole : TypeCtxEntry GF := .hasty p (ownProductPointer n (packedProduct types))
  have take : TypeCtxIncl E L T (parts ++ rest) :=
    tctx_extract_product_components E L p (ownProductPointer n) types 0 T rest extract
  have merge : TypeCtxIncl E L (parts ++ rest) ([whole] ++ rest) :=
    tctx_incl_frame_r E L rest (tctx_merge_own_prod E L p n types nonempty)
  exact tctx_incl_trans E L take merge

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
