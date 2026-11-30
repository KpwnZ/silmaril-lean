module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Thms

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed
open Iris Iris.BI Iris.Std Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem incl_fields (source target : PackedType GF) :
    type_incl source target =
      iprop(⌜source.size = target.size⌝ ∗
        (□ ∀ (tid : NaInvPoolName) (vs : List Value), source.own tid vs -∗ target.own tid vs) ∗
        (□ ∀ (κ : Lft) (tid : NaInvPoolName) (l : Location), source.shared κ tid l -∗ target.shared κ tid l)) :=
  rfl

theorem product2_type_incl (a b c d : PackedType GF) :
    ⊢ type_incl a b -∗ type_incl c d -∗ type_incl (packedProduct2 a c) (packedProduct2 b d) := by
  rw [incl_fields a b, incl_fields c d, incl_fields (packedProduct2 a c) (packedProduct2 b d)]
  iintro ⟨%headSize, #Hhead, #HheadShared⟩ ⟨%tailSize, #Htail, #HtailShared⟩
  isplitl []
  · ipureintro
    change a.size + c.size = b.size + d.size
    rw [headSize, tailSize]
  isplitl []
  · have src : (packedProduct2 a c).own = product2Ownership a c := rfl
    have tgt : (packedProduct2 b d).own = product2Ownership b d := rfl
    isimp only [src, tgt, product2Ownership]
    iintro !> %tid %vs ⟨%xs, %ys, %shape, Hxs, Hys⟩
    iexists xs, ys
    iframe %shape
    isplitl [Hxs]
    · iapply Hhead $$ %tid %xs Hxs
    · iapply Htail $$ %tid %ys Hys
  · have src : (packedProduct2 a c).shared = product2Shared a c := rfl
    have tgt : (packedProduct2 b d).shared = product2Shared b d := rfl
    isimp only [src, tgt, product2Shared, ← headSize]
    iintro !> %κ %tid %l ⟨Hxs, Hys⟩
    isplitl [Hxs]
    · iapply HheadShared $$ %κ %tid %l Hxs
    · iapply HtailShared $$ %κ %tid %(l.shift a.size) Hys

theorem product2_mono (E : ExternalCtx) (L : LocalCtx) (a b c d : PackedType GF)
    (head : subtype E L a b) (tail : subtype E L c d) :
    subtype E L (packedProduct2 a c) (packedProduct2 b d) := by
  intro q
  iintro HL
  icases persistent_entails_right (wand_entails (head q)) $$ HL with ⟨#Hhead, HL⟩
  ihave #Htail := tail q $$ HL
  iintro !> #HE
  ihave Hhead := Hhead $$ HE
  ihave Htail := Htail $$ HE
  iapply product2_type_incl a b c d $$ Hhead Htail

theorem product_mono' (E : ExternalCtx) (L : LocalCtx) (source target : List (PackedType GF))
    (sub : List.Forall₂ (subtype E L) source target) :
    subtype E L (packedProduct source) (packedProduct target) := by
  induction sub with
  | nil => exact subtype_refl E L packedUnit
  | cons head _ ih => exact product2_mono E L _ _ _ _ head ih

theorem product2_proper (E : ExternalCtx) (L : LocalCtx) (a b c d : PackedType GF)
    (head : eqtype E L a b) (tail : eqtype E L c d) :
    eqtype E L (packedProduct2 a c) (packedProduct2 b d) :=
  ⟨product2_mono E L a b c d head.1 tail.1, product2_mono E L b a d c head.2 tail.2⟩

private theorem forall2_reverse {α : Type} {r s : α → α → Prop} {a b : List α}
    (h : List.Forall₂ r a b) (reverse : ∀ x y, r x y → s y x) : List.Forall₂ s b a := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (reverse _ _ h) ih

theorem product_proper' (E : ExternalCtx) (L : LocalCtx) (source target : List (PackedType GF))
    (eq : List.Forall₂ (eqtype E L) source target) :
    eqtype E L (packedProduct source) (packedProduct target) :=
  ⟨product_mono' E L source target (eq.imp And.left),
    product_mono' E L target source (forall2_reverse eq (fun _ _ h => h.2))⟩

/-- Pairwise inclusions at the same step index and under the same external context. -/
private noncomputable def variantIncls : List (PackedType GF) → List (PackedType GF) → IProp GF
  | [], [] => iprop(True)
  | a :: restA, b :: restB => iprop(type_incl a b ∗ variantIncls restA restB)
  | _, _ => iprop(False)

private instance variantIncls_persistent (source target : List (PackedType GF)) :
    Persistent (variantIncls source target) := by
  induction source generalizing target with
  | nil => cases target <;> (unfold variantIncls; infer_instance)
  | cons a source ih =>
    cases target with
    | nil => unfold variantIncls; infer_instance
    | cons b target =>
      letI := ih target
      unfold variantIncls
      infer_instance

private theorem variants_from_context (E : ExternalCtx) (L : LocalCtx) (q : Qp)
    {source target : List (PackedType GF)} (sub : List.Forall₂ (subtype E L) source target) :
    ⊢ localCtxAt q L -∗ □ (externalCtx E -∗ variantIncls source target) := by
  induction sub with
  | nil =>
    iunfold variantIncls
    iintro _ !> _
    itrivial
  | cons head _ ih =>
    iintro HL
    icases persistent_entails_right (wand_entails (head q)) $$ HL with ⟨#Hhead, HL⟩
    ihave #Htail := ih $$ HL
    iintro !> #HE
    iunfold variantIncls
    isplitl []
    · iapply Hhead $$ HE
    · iapply Htail $$ HE

private theorem variant_max (source target : List (PackedType GF)) :
    variantIncls source target ⊢ ⌜sumPayloadSize source = sumPayloadSize target⌝ := by
  induction source generalizing target with
  | nil =>
    cases target with
    | nil => iunfold variantIncls; iintro _; ipureintro; rfl
    | cons => iunfold variantIncls; iintro ⟨⟩
  | cons a source ih =>
    cases target with
    | nil => iunfold variantIncls; iintro ⟨⟩
    | cons b target =>
      iunfold variantIncls
      iintro ⟨Hhead, Htail⟩
      isimp only [incl_fields] at Hhead
      icases Hhead with ⟨%headSize, _, _⟩
      ihave %tailSize := ih target $$ Htail
      ipureintro
      change max a.size (sumPayloadSize source) = max b.size (sumPayloadSize target)
      rw [headSize, tailSize]

private theorem variant_at (source target : List (PackedType GF)) (tag : Nat) (a : PackedType GF)
    (lookup : source[tag]? = some a) :
    variantIncls source target ⊢
      ∃ b : PackedType GF, ⌜target[tag]? = some b⌝ ∗ type_incl a b := by
  induction source generalizing target tag with
  | nil => simp at lookup
  | cons head source ih =>
    cases target with
    | nil => iunfold variantIncls; iintro ⟨⟩
    | cons b target =>
      iunfold variantIncls
      iintro ⟨Hhead, Htail⟩
      cases tag with
      | zero =>
        have eq : head = a := Option.some.inj lookup
        subst head
        iexists b
        iframe Hhead
        ipureintro
        rfl
      | succ i =>
        have tailLookup : source[i]? = some a := lookup
        isimp only [List.getElem?_cons_succ]
        iapply ih target i tailLookup $$ Htail

theorem sum_mono' (E : ExternalCtx) (L : LocalCtx) (source target : List (PackedType GF))
    (sub : List.Forall₂ (subtype E L) source target) :
    subtype E L (packedSum source) (packedSum target) := by
  intro q
  iintro HL
  ihave #Hctx := variants_from_context E L q sub $$ HL
  iintro !> #HE
  ihave #Hvariants := Hctx $$ HE
  ihave %maxSize := variant_max source target $$ Hvariants
  isimp only [incl_fields]
  isplitl []
  · ipureintro
    exact congrArg (1 + ·) maxSize
  isplitl []
  · have src : (packedSum source).own = sumOwnership source := rfl
    have tgt : (packedSum target).own = sumOwnership target := rfl
    isimp only [src, tgt, sumOwnership]
    iintro !> %tid %vs ⟨%tag, H⟩
    cases found : source[tag]? with
    | none =>
      isimp only [found] at H
      iexfalso
      iexact H
    | some a =>
      isimp only [found] at H
      icases H with ⟨%payload, %pad, %shape, %len, Hown⟩
      icases variant_at source target tag a found $$ Hvariants with ⟨%b, %foundTarget, Hincl⟩
      isimp only [incl_fields] at Hincl
      icases Hincl with ⟨_, #HownIncl, _⟩
      iexists tag
      isimp only [foundTarget, ← maxSize]
      iexists payload, pad
      iframe %shape %len
      iapply HownIncl $$ %tid %payload Hown
  · have src : (packedSum source).shared = sumShared source := rfl
    have tgt : (packedSum target).shared = sumShared target := rfl
    isimp only [src, tgt, sumShared]
    iintro !> %κ %tid %l ⟨%tag, H⟩
    cases found : source[tag]? with
    | none =>
      isimp only [found] at H
      iexfalso
      iexact H
    | some a =>
      isimp only [found] at H
      icases H with ⟨Hheader, Hpayload⟩
      icases variant_at source target tag a found $$ Hvariants with ⟨%b, %foundTarget, Hincl⟩
      isimp only [incl_fields] at Hincl
      icases Hincl with ⟨%size, _, #Hshr⟩
      iexists tag
      isimp only [foundTarget, ← size, ← maxSize]
      iframe Hheader
      iapply Hshr $$ %κ %tid %(l.shift 1) Hpayload

theorem sum_proper' (E : ExternalCtx) (L : LocalCtx) (source target : List (PackedType GF))
    (eq : List.Forall₂ (eqtype E L) source target) :
    eqtype E L (packedSum source) (packedSum target) :=
  ⟨sum_mono' E L source target (eq.imp And.left),
    sum_mono' E L target source (forall2_reverse eq (fun _ _ h => h.2))⟩

private theorem subtype_from_maps (E : ExternalCtx) (L : LocalCtx) (a b : PackedType GF)
    (size : a.size = b.size)
    (own : ∀ tid vs, a.own tid vs ⊢ b.own tid vs)
    (shared : ∀ κ tid l, a.shared κ tid l ⊢ b.shared κ tid l) :
    subtype E L a b := by
  intro q
  iintro _ !> _
  isimp only [incl_fields]
  isplitl []
  · ipureintro
    exact size
  isplitl []
  · iintro !> %tid %vs H
    iapply own tid vs $$ H
  · iintro !> %κ %tid %l H
    iapply shared κ tid l $$ H

private theorem eqtype_from_bi (E : ExternalCtx) (L : LocalCtx) (a b : PackedType GF)
    (size : a.size = b.size)
    (own : ∀ tid vs, a.own tid vs ⊣⊢ b.own tid vs)
    (shared : ∀ κ tid l, a.shared κ tid l ⊣⊢ b.shared κ tid l) :
    eqtype E L a b :=
  ⟨subtype_from_maps E L a b size (fun _ _ => (own _ _).mp) (fun _ _ _ => (shared _ _ _).mp),
    subtype_from_maps E L b a size.symm (fun _ _ => (own _ _).mpr) (fun _ _ _ => (shared _ _ _).mpr)⟩

private theorem product2_own (a b : PackedType GF) :
    (packedProduct2 a b).own = product2Ownership a b := rfl

private theorem product2_shr (a b : PackedType GF) :
    (packedProduct2 a b).shared = product2Shared a b := rfl

theorem prod2_assoc (E : ExternalCtx) (L : LocalCtx) (a b c : PackedType GF) :
    eqtype E L (packedProduct2 (packedProduct2 a b) c) (packedProduct2 a (packedProduct2 b c)) := by
  apply eqtype_from_bi
  · exact Nat.add_assoc a.size b.size c.size
  · intro tid vs
    simp only [product2_own, product2Ownership]
    constructor
    · iintro ⟨%ab, %zs, %left, ⟨%xs, %ys, %right, Hxs, Hys⟩, Hzs⟩
      subst vs
      subst ab
      iexists xs, (ys ++ zs)
      isplitl []
      · ipureintro
        exact List.append_assoc xs ys zs
      iframe Hxs
      iexists ys, zs
      iframe Hys Hzs
      ipureintro
      rfl
    · iintro ⟨%xs, %bc, %left, Hxs, ⟨%ys, %zs, %right, Hys, Hzs⟩⟩
      subst vs
      subst bc
      iexists (xs ++ ys), zs
      isplitl []
      · ipureintro
        exact (List.append_assoc xs ys zs).symm
      iframe Hzs
      iexists xs, ys
      iframe Hxs Hys
      ipureintro
      rfl
  · intro κ tid l
    have offset : (l.shift a.size).shift b.size = l.shift ((packedProduct2 a b).size : Int) := by
      change (l.shift a.size).shift b.size = l.shift ((a.size + b.size : Nat) : Int)
      cases l
      simp [Location.shift, Int.add_assoc]
    simp only [product2_shr, product2Shared, offset]
    exact sep_assoc

theorem prod2_unit_leftid (E : ExternalCtx) (L : LocalCtx) (ty : PackedType GF) :
    eqtype E L (packedProduct2 packedUnit ty) ty := by
  apply eqtype_from_bi
  · exact Nat.zero_add ty.size
  · intro tid vs
    have unit : (packedUnit (GF := GF)).own = unitOwnership := rfl
    simp only [product2_own, product2Ownership, unit, unitOwnership]
    constructor
    · iintro ⟨%xs, %ys, %shape, %empty, H⟩
      subst xs
      simp only [List.nil_append] at shape
      subst vs
      iexact H
    · iintro H
      iexists ([] : List Value), vs
      iframe H
      isplitl [] <;> (ipureintro; rfl)
  · intro κ tid l
    have zero : l.shift (packedUnit (GF := GF)).size = l := by
      change l.shift 0 = l
      cases l
      simp [Location.shift]
    have unit : (packedUnit (GF := GF)).shared κ tid l = iprop(True) := rfl
    simp only [product2_shr, product2Shared, unit, zero]
    exact true_sep

theorem prod2_unit_rightid (E : ExternalCtx) (L : LocalCtx) (ty : PackedType GF) :
    eqtype E L (packedProduct2 ty packedUnit) ty := by
  apply eqtype_from_bi
  · exact Nat.add_zero ty.size
  · intro tid vs
    have unit : (packedUnit (GF := GF)).own = unitOwnership := rfl
    simp only [product2_own, product2Ownership, unit, unitOwnership]
    constructor
    · iintro ⟨%xs, %ys, %shape, H, %empty⟩
      subst ys
      simp only [List.append_nil] at shape
      subst vs
      iexact H
    · iintro H
      iexists vs, ([] : List Value)
      iframe H
      isplitl []
      · ipureintro
        exact (List.append_nil vs).symm
      · ipureintro
        rfl
  · intro κ tid l
    have unit : (packedUnit (GF := GF)).shared κ tid (l.shift ty.size) = iprop(True) := rfl
    simp only [product2_shr, product2Shared, unit]
    exact sep_true

private theorem product_cons (a : PackedType GF) (tail : List (PackedType GF)) :
    packedProduct (a :: tail) = packedProduct2 a (packedProduct tail) := rfl

private theorem product_nil : packedProduct ([] : List (PackedType GF)) = packedUnit := rfl

private theorem eqtype_refl (E : ExternalCtx) (L : LocalCtx) (ty : PackedType GF) : eqtype E L ty ty :=
  ⟨subtype_refl E L ty, subtype_refl E L ty⟩

private theorem eqtype_trans (E : ExternalCtx) (L : LocalCtx) {a b c : PackedType GF}
    (ab : eqtype E L a b) (bc : eqtype E L b c) : eqtype E L a c :=
  ⟨subtype_trans E L a b c ab.1 bc.1, subtype_trans E L c b a bc.2 ab.2⟩

theorem prod_flatten (E : ExternalCtx) (L : LocalCtx)
    (prefixTypes inner suffixTypes : List (PackedType GF)) :
    eqtype E L (packedProduct (prefixTypes ++ packedProduct inner :: suffixTypes))
      (packedProduct (prefixTypes ++ inner ++ suffixTypes)) := by
  induction prefixTypes with
  | cons head tail ih =>
    simp only [List.cons_append, product_cons]
    exact product2_proper E L _ _ _ _ (eqtype_refl E L head) ih
  | nil =>
    simp only [List.nil_append, product_cons]
    induction inner with
    | nil =>
      simp only [product_nil, List.nil_append]
      exact prod2_unit_leftid E L (packedProduct suffixTypes)
    | cons head tail ih =>
      simp only [List.cons_append, product_cons]
      have assoc := prod2_assoc E L head (packedProduct tail) (packedProduct suffixTypes)
      exact eqtype_trans E L assoc (product2_proper E L _ _ _ _ (eqtype_refl E L head) ih)

theorem prod_flatten_l (E : ExternalCtx) (L : LocalCtx)
    (inner suffixTypes : List (PackedType GF)) :
    eqtype E L (packedProduct (packedProduct inner :: suffixTypes)) (packedProduct (inner ++ suffixTypes)) :=
  prod_flatten E L [] inner suffixTypes

theorem prod_flatten_r (E : ExternalCtx) (L : LocalCtx)
    (prefixTypes inner : List (PackedType GF)) :
    eqtype E L (packedProduct (prefixTypes ++ [packedProduct inner])) (packedProduct (prefixTypes ++ inner)) := by
  simpa only [List.append_nil] using prod_flatten E L prefixTypes inner []

theorem prod_app (E : ExternalCtx) (L : LocalCtx) (left right : List (PackedType GF)) :
    eqtype E L (packedProduct [packedProduct left, packedProduct right]) (packedProduct (left ++ right)) :=
  eqtype_trans E L (prod_flatten_l E L left [packedProduct right]) (prod_flatten_r E L left right)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed
