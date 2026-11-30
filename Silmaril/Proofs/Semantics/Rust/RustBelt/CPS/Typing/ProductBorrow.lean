module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Borrow.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.Shared CPS.Typing.Shared.UniqueRef
open Iris Iris.BI Iris.Std Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private structure ProductReference (GF : BundledGFunctors) [TypeG GF] where
  own : PackedType GF → Ownership GF
  location : ∀ ty tid v, own ty tid [v] ⊢ ⌜∃ l : Location, v = .lit (.loc l)⌝
  split : ∀ left right tid l,
    ⊢ lftCtx -∗ own (packedProduct2 left right) tid [.lit (.loc l)] ={⊤}=∗
      own left tid [.lit (.loc l)] ∗ own right tid [.lit (.loc (l.shift left.size))]
  merge : ∀ left right tid l,
    ⊢ lftCtx -∗ own left tid [.lit (.loc l)] -∗
      own right tid [.lit (.loc (l.shift left.size))] ={⊤}=∗
        own (packedProduct2 left right) tid [.lit (.loc l)]
  unit : ∀ ty tid l,
    ⊢ own ty tid [.lit (.loc l)] ={⊤}=∗ own (packedProduct2 ty packedUnit) tid [.lit (.loc l)]

omit G in
private theorem location_from_shape (own : Ownership GF) (tid : NaInvPoolName) (v : Value)
    (invalid : (¬ ∃ l : Location, v = .lit (.loc l)) → own tid [v] = iprop(False)) :
    own tid [v] ⊢ ⌜∃ l : Location, v = .lit (.loc l)⌝ := by
  by_cases good : ∃ l : Location, v = .lit (.loc l)
  · exact pure_intro good
  · rw [invalid good]
    exact false_elim

private theorem unit_cells (tid : NaInvPoolName) (l : Location) :
    ⊢ copyCellsAt (packedUnit (GF := GF)).own l 1 tid := by
  change ⊢ copyCellsAt unitOwnership l 1 tid
  iunfold copyCellsAt
  iexists ([] : List Value)
  isimp only [mapstoVec, unitOwnership]
  itrivial

private theorem product_unit_cells (ty : PackedType GF) (tid : NaInvPoolName) (l : Location) :
    ownedCells l ty.own tid ⊣⊢ ownedCells l (product2Ownership ty packedUnit) tid := by
  have split : ownedCells l (product2Ownership ty packedUnit) tid ⊣⊢
      ownedCells l ty.own tid ∗ copyCellsAt (packedUnit (GF := GF)).own (l.shift ty.size) 1 tid :=
    split_prod_mt ty packedUnit tid 1 l
  refine .trans ⟨?_, ?_⟩ split.symm
  · iintro H
    iframe H
    iapply unit_cells tid (l.shift ty.size)
  · iintro ⟨H, _⟩
    iexact H

private noncomputable def uniqueRules (κ : Lft) : ProductReference GF where
  own := uniqueProductPointer κ
  location := by
    intro ty tid v
    apply location_from_shape
    intro invalid
    cases v with
    | recursive => rfl
    | lit lit =>
      cases lit with
      | loc l => exact (invalid ⟨l, rfl⟩).elim
      | _ => rfl
  split left right tid l := bor_product2_split left right κ tid l ⊤ CoPset.subseteq_top
  merge left right tid l := bor_product2_merge left right κ tid l ⊤ CoPset.subseteq_top
  unit := by
    intro ty tid l
    let P := ownedCells l ty.own tid
    let Q := ownedCells l (product2Ownership ty packedUnit) tid
    change ⊢ bor G.atomicName G.intersectionName κ P ={⊤}=∗ bor G.atomicName G.intersectionName κ Q
    have fold := product_unit_cells ty tid l
    iintro H
    imodintro
    iapply bor_iff κ P Q $$ [] H
    inext
    iintro !>
    isplit
    · iintro HP
      iapply fold.mp $$ HP
    · iintro HQ
      iapply fold.mpr $$ HQ

private noncomputable def sharedRules (κ : Lft) : ProductReference GF where
  own := sharedProductPointer κ
  location := by
    intro ty tid v
    apply location_from_shape
    intro invalid
    cases v with
    | recursive => rfl
    | lit lit =>
      cases lit with
      | loc l => exact (invalid ⟨l, rfl⟩).elim
      | _ => rfl
  split := by
    intro left right tid l
    change ⊢ lftCtx -∗ product2Shared left right κ tid l ={⊤}=∗
      left.shared κ tid l ∗ right.shared κ tid (l.shift left.size)
    iintro _ H
    imodintro
    iunfold product2Shared at H
    iexact H
  merge := by
    intro left right tid l
    change ⊢ lftCtx -∗ left.shared κ tid l -∗ right.shared κ tid (l.shift left.size) ={⊤}=∗
      product2Shared left right κ tid l
    iintro _ Hleft Hright
    imodintro
    iunfold product2Shared
    iframe Hleft Hright
  unit := by
    intro ty tid l
    change ⊢ ty.shared κ tid l ={⊤}=∗ product2Shared ty packedUnit κ tid l
    have shape : product2Shared ty packedUnit κ tid l = iprop(ty.shared κ tid l ∗ True) := rfl
    rw [shape]
    iintro H
    imodintro
    iframe H

private theorem ref_entry (R : ProductReference GF) (tid : NaInvPoolName) (p : Expr)
    (ty : PackedType GF) :
    typeCtxEntry tid (.hasty p (R.own ty)) ⊢
      ∃ l : Location, ⌜evalPath p = some (.lit (.loc l))⌝ ∗ R.own ty tid [.lit (.loc l)] := by
  iunfold typeCtxEntry
  iintro ⟨%v, %eval, Hown⟩
  ihave %location := R.location ty tid v $$ Hown
  obtain ⟨l, rfl⟩ := location
  iexists l
  iframe %eval Hown

private theorem split_pair (R : ProductReference GF) (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (left right : PackedType GF) :
    TypeCtxIncl E L [.hasty p (R.own (packedProduct2 left right))]
      [.hasty p (R.own left), .hasty (productOffsetPath p left.size) (R.own right)] := by
  intro tid q
  isimp only [typeCtx]
  iintro #HLft _ HL ⟨Hwhole, _⟩
  icases ref_entry R tid p (packedProduct2 left right) $$ Hwhole with ⟨%l, %eval, Hwhole⟩
  imod R.split left right tid l $$ HLft Hwhole with ⟨Hleft, Hright⟩
  imodintro
  iframe HL
  isplitl [Hleft]
  · iapply (tctx_hasty_val' tid p (.lit (.loc l)) (R.own left) eval).mpr $$ Hleft
  isplitl [Hright]
  · iapply (tctx_hasty_val' tid (productOffsetPath p left.size) (.lit (.loc (l.shift left.size)))
      (R.own right) (product_offset_eval p l left.size eval)).mpr $$ Hright
  · itrivial

private theorem merge_pair (R : ProductReference GF) (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (left right : PackedType GF) :
    TypeCtxIncl E L [.hasty p (R.own left), .hasty (productOffsetPath p left.size) (R.own right)]
      [.hasty p (R.own (packedProduct2 left right))] := by
  intro tid q
  isimp only [typeCtx]
  iintro #HLft _ HL ⟨Hleft, Hright, _⟩
  icases ref_entry R tid p left $$ Hleft with ⟨%l, %eval, Hleft⟩
  ihave Hright := (tctx_hasty_val' tid (productOffsetPath p left.size) (.lit (.loc (l.shift left.size)))
    (R.own right) (product_offset_eval p l left.size eval)).mp $$ Hright
  imod R.merge left right tid l $$ HLft Hleft Hright with Hwhole
  imodintro
  iframe HL
  isplitl [Hwhole]
  · iapply (tctx_hasty_val' tid p (.lit (.loc l)) _ eval).mpr $$ Hwhole
  · itrivial

private theorem shift_zero (l : Location) : l.shift (0 : Nat) = l := by
  cases l
  simp [Location.shift]

private theorem shift_add (l : Location) (a b : Nat) :
    (l.shift a).shift b = l.shift (a + b : Nat) := by
  cases l
  simp [Location.shift, Int.add_assoc]

private theorem split_fields (R : ProductReference GF) (p : Expr) (l : Location)
    (eval : evalPath p = some (.lit (.loc l))) (tid : NaInvPoolName)
    (types : List (PackedType GF)) (off : Nat) :
    ⊢ lftCtx -∗ R.own (packedProduct types) tid [.lit (.loc (l.shift off))] ={⊤}=∗
      typeCtx tid (hastyPtrOffsets p R.own types off) := by
  induction types generalizing off with
  | nil =>
    iintro _ _
    imodintro
    isimp only [hastyPtrOffsets, typeCtx]
    itrivial
  | cons head tail ih =>
    iintro #HLft Hwhole
    have fold : packedProduct (head :: tail) = packedProduct2 head (packedProduct tail) := rfl
    isimp only [fold] at Hwhole
    imod R.split head (packedProduct tail) tid (l.shift off) $$ HLft Hwhole with ⟨Hhead, Htail⟩
    isimp only [shift_add] at Htail
    imod ih (off + head.size) $$ HLft Htail with Htail
    imodintro
    isimp only [hastyPtrOffsets, typeCtx]
    iframe Htail
    iapply (tctx_hasty_val' tid (productOffsetPath p off) (.lit (.loc (l.shift off)))
      (R.own head) (product_offset_eval p l off eval)).mpr $$ Hhead

private theorem merge_fields (R : ProductReference GF) (p : Expr) (l : Location)
    (eval : evalPath p = some (.lit (.loc l))) (tid : NaInvPoolName)
    (types : List (PackedType GF)) (nonempty : types ≠ []) (off : Nat) :
    ⊢ lftCtx -∗ typeCtx tid (hastyPtrOffsets p R.own types off) ={⊤}=∗
      R.own (packedProduct types) tid [.lit (.loc (l.shift off))] := by
  induction types generalizing off with
  | nil => exact (nonempty rfl).elim
  | cons head tail ih =>
    iintro #HLft Hparts
    isimp only [hastyPtrOffsets, typeCtx] at Hparts
    icases Hparts with ⟨Hhead, Htail⟩
    ihave Hhead := (tctx_hasty_val' tid (productOffsetPath p off) (.lit (.loc (l.shift off)))
      (R.own head) (product_offset_eval p l off eval)).mp $$ Hhead
    cases tail with
    | nil =>
      have fold : packedProduct [head] = packedProduct2 head packedUnit := rfl
      isimp only [fold]
      iapply R.unit head tid (l.shift off) $$ Hhead
    | cons next tail =>
      imod ih (by simp) (off + head.size) $$ HLft Htail with Htail
      have fold : packedProduct (head :: next :: tail) =
          packedProduct2 head (packedProduct (next :: tail)) := rfl
      isimp only [fold]
      have place := shift_add l off head.size
      isimp only [← place] at Htail
      iapply R.merge head (packedProduct (next :: tail)) tid (l.shift off) $$ HLft Hhead Htail

private theorem split_list (R : ProductReference GF) (E : ExternalCtx) (L : LocalCtx)
    (p : Expr) (types : List (PackedType GF)) :
    TypeCtxIncl E L [.hasty p (R.own (packedProduct types))] (hastyPtrOffsets p R.own types 0) := by
  intro tid q
  isimp only [typeCtx]
  iintro #HLft _ HL ⟨Hwhole, _⟩
  icases ref_entry R tid p (packedProduct types) $$ Hwhole with ⟨%l, %eval, Hwhole⟩
  have run := split_fields R p l eval tid types 0
  rw [shift_zero] at run
  imod run $$ HLft Hwhole with Hparts
  imodintro
  iframe HL Hparts

private theorem merge_list (R : ProductReference GF) (E : ExternalCtx) (L : LocalCtx)
    (p : Expr) (types : List (PackedType GF)) (nonempty : types ≠ []) :
    TypeCtxIncl E L (hastyPtrOffsets p R.own types 0) [.hasty p (R.own (packedProduct types))] := by
  cases types with
  | nil => exact (nonempty rfl).elim
  | cons head tail =>
    intro tid q
    isimp only [hastyPtrOffsets, typeCtx]
    iintro #HLft _ HL ⟨Hhead, Htail⟩
    icases ref_entry R tid (productOffsetPath p 0) head $$ Hhead with ⟨%l', %found, Hhead⟩
    obtain ⟨l, eval, place⟩ := product_base_of_offset found
    rw [shift_zero] at place
    subst l'
    have run := merge_fields R p l eval tid (head :: tail) (by simp) 0
    rw [shift_zero] at run
    simp only [hastyPtrOffsets, typeCtx] at run
    imod run $$ HLft [Hhead Htail] with Hwhole
    · iframe Htail
      iapply (tctx_hasty_val' tid (productOffsetPath p 0) (.lit (.loc l)) _ found).mpr $$ Hhead
    imodintro
    iframe HL
    isplitl [Hwhole]
    · iapply (tctx_hasty_val' tid p (.lit (.loc l)) _ eval).mpr $$ Hwhole
    · itrivial

private theorem extract_merge (R : ProductReference GF) (E : ExternalCtx) (L : LocalCtx)
    (p : Expr) (types : List (PackedType GF)) (T rest : TypeCtx GF) (nonempty : types ≠ [])
    (extract : ExtractProductComponents E L p R.own types 0 T rest) :
    TypeCtxExtractHasty E L p (R.own (packedProduct types)) T rest := by
  let parts := hastyPtrOffsets p R.own types 0
  let whole : TypeCtxEntry GF := .hasty p (R.own (packedProduct types))
  have take : TypeCtxIncl E L T (parts ++ rest) :=
    tctx_extract_product_components E L p R.own types 0 T rest extract
  have combine : TypeCtxIncl E L (parts ++ rest) ([whole] ++ rest) :=
    tctx_incl_frame_r E L rest (merge_list R E L p types nonempty)
  exact tctx_incl_trans E L take combine

theorem tctx_split_uniq_prod2 (E : ExternalCtx) (L : LocalCtx) (p : Expr) (κ : Lft)
    (left right : PackedType GF) :
    TypeCtxIncl E L [.hasty p (uniqueProductPointer κ (packedProduct2 left right))]
      [.hasty p (uniqueProductPointer κ left),
        .hasty (productOffsetPath p left.size) (uniqueProductPointer κ right)] :=
  split_pair (uniqueRules κ) E L p left right

theorem tctx_merge_uniq_prod2 (E : ExternalCtx) (L : LocalCtx) (p : Expr) (κ : Lft)
    (left right : PackedType GF) :
    TypeCtxIncl E L
      [.hasty p (uniqueProductPointer κ left),
        .hasty (productOffsetPath p left.size) (uniqueProductPointer κ right)]
      [.hasty p (uniqueProductPointer κ (packedProduct2 left right))] :=
  merge_pair (uniqueRules κ) E L p left right

theorem tctx_split_uniq_prod (E : ExternalCtx) (L : LocalCtx) (p : Expr) (κ : Lft)
    (types : List (PackedType GF)) :
    TypeCtxIncl E L [.hasty p (uniqueProductPointer κ (packedProduct types))]
      (hastyPtrOffsets p (uniqueProductPointer κ) types 0) :=
  split_list (uniqueRules κ) E L p types

theorem tctx_merge_uniq_prod (E : ExternalCtx) (L : LocalCtx) (p : Expr) (κ : Lft)
    (types : List (PackedType GF)) (nonempty : types ≠ []) :
    TypeCtxIncl E L (hastyPtrOffsets p (uniqueProductPointer κ) types 0)
      [.hasty p (uniqueProductPointer κ (packedProduct types))] :=
  merge_list (uniqueRules κ) E L p types nonempty

theorem tctx_extract_split_uniq_prod (E : ExternalCtx) (L : LocalCtx) (p p' : Expr) (κ : Lft)
    (types : List (PackedType GF)) (own : Ownership GF) (T rest : TypeCtx GF)
    (take : TypeCtxExtractHasty E L p' own (hastyPtrOffsets p (uniqueProductPointer κ) types 0) rest) :
    TypeCtxExtractHasty E L p' own (.hasty p (uniqueProductPointer κ (packedProduct types)) :: T) (rest ++ T) :=
  tctx_incl_frame_r E L T (tctx_incl_trans E L (tctx_split_uniq_prod E L p κ types) take)

theorem tctx_extract_merge_uniq_prod (E : ExternalCtx) (L : LocalCtx) (p : Expr) (κ : Lft)
    (types : List (PackedType GF)) (T rest : TypeCtx GF) (nonempty : types ≠ [])
    (extract : ExtractProductComponents E L p (uniqueProductPointer κ) types 0 T rest) :
    TypeCtxExtractHasty E L p (uniqueProductPointer κ (packedProduct types)) T rest :=
  extract_merge (uniqueRules κ) E L p types T rest nonempty extract

theorem tctx_split_shr_prod2 (E : ExternalCtx) (L : LocalCtx) (p : Expr) (κ : Lft)
    (left right : PackedType GF) :
    TypeCtxIncl E L [.hasty p (sharedProductPointer κ (packedProduct2 left right))]
      [.hasty p (sharedProductPointer κ left),
        .hasty (productOffsetPath p left.size) (sharedProductPointer κ right)] :=
  split_pair (sharedRules κ) E L p left right

theorem tctx_merge_shr_prod2 (E : ExternalCtx) (L : LocalCtx) (p : Expr) (κ : Lft)
    (left right : PackedType GF) :
    TypeCtxIncl E L
      [.hasty p (sharedProductPointer κ left),
        .hasty (productOffsetPath p left.size) (sharedProductPointer κ right)]
      [.hasty p (sharedProductPointer κ (packedProduct2 left right))] :=
  merge_pair (sharedRules κ) E L p left right

theorem tctx_split_shr_prod (E : ExternalCtx) (L : LocalCtx) (p : Expr) (κ : Lft)
    (types : List (PackedType GF)) :
    TypeCtxIncl E L [.hasty p (sharedProductPointer κ (packedProduct types))]
      (hastyPtrOffsets p (sharedProductPointer κ) types 0) :=
  split_list (sharedRules κ) E L p types

theorem tctx_merge_shr_prod (E : ExternalCtx) (L : LocalCtx) (p : Expr) (κ : Lft)
    (types : List (PackedType GF)) (nonempty : types ≠ []) :
    TypeCtxIncl E L (hastyPtrOffsets p (sharedProductPointer κ) types 0)
      [.hasty p (sharedProductPointer κ (packedProduct types))] :=
  merge_list (sharedRules κ) E L p types nonempty

theorem tctx_extract_split_shr_prod (E : ExternalCtx) (L : LocalCtx) (p p' : Expr) (κ : Lft)
    (types : List (PackedType GF)) (own : Ownership GF) (T rest : TypeCtx GF)
    (take : TypeCtxExtractHasty E L p' own (hastyPtrOffsets p (sharedProductPointer κ) types 0) rest) :
    TypeCtxExtractHasty E L p' own (.hasty p (sharedProductPointer κ (packedProduct types)) :: T)
      (.hasty p (sharedProductPointer κ (packedProduct types)) :: T) := by
  let ptr := sharedProductPointer (GF := GF) κ
  let product := packedProduct types
  let keep : TypeCtxEntry GF := .hasty p (ptr product)
  let out : TypeCtxEntry GF := .hasty p' own
  have copy : OwnershipCopy (ptr product) := by
    intro tid vs
    change Persistent (shrOwnership (product.shared κ) tid vs)
    unfold shrOwnership
    split
    · exact product.property.1 _ _ _
    · infer_instance
  have drop : TypeCtxIncl E L (out :: rest) [out] := by
    intro tid q
    simp only [typeCtx]
    iintro _ _ HL ⟨Hout, _⟩
    imodintro
    iframe HL Hout
  have extractOne : TypeCtxIncl E L [keep] [out] :=
    tctx_incl_trans E L (tctx_split_shr_prod E L p κ types) (tctx_incl_trans E L take drop)
  have retained : TypeCtxIncl E L [keep] [out, keep] :=
    tctx_incl_trans E L (copy_tctx_incl E L p (ptr product) copy) (tctx_incl_frame_r E L [keep] extractOne)
  exact tctx_incl_frame_r E L T retained

theorem tctx_extract_merge_shr_prod (E : ExternalCtx) (L : LocalCtx) (p : Expr) (κ : Lft)
    (types : List (PackedType GF)) (T rest : TypeCtx GF) (nonempty : types ≠ [])
    (extract : ExtractProductComponents E L p (sharedProductPointer κ) types 0 T rest) :
    TypeCtxExtractHasty E L p (sharedProductPointer κ (packedProduct types)) T rest :=
  extract_merge (sharedRules κ) E L p types T rest nonempty extract

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
