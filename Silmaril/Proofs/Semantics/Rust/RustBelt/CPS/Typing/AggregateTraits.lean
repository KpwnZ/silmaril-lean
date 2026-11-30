module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Traits.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed
open Iris Iris.BI Iris.Std

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem product2_send (a b : PackedType GF) (left : Send a) (right : Send b) :
    Send (packedProduct2 a b) := by
  intro sender receiver vs
  have shape (tid : NaInvPoolName) : (packedProduct2 a b).own tid vs = product2Ownership a b tid vs := rfl
  rw [shape, shape]
  iunfold product2Ownership
  iintro ⟨%xs, %ys, %concat, Hleft, Hright⟩
  iexists xs, ys
  iframe %concat
  isplitl [Hleft]
  · iapply left sender receiver xs $$ Hleft
  · iapply right sender receiver ys $$ Hright

theorem product2_sync (a b : PackedType GF) (left : Sync a) (right : Sync b) :
    Sync (packedProduct2 a b) := by
  intro κ sender receiver l
  have shape (tid : NaInvPoolName) : (packedProduct2 a b).shared κ tid l = product2Shared a b κ tid l := rfl
  rw [shape, shape]
  iunfold product2Shared
  iintro ⟨Hleft, Hright⟩
  isplitl [Hleft]
  · iapply left κ sender receiver l $$ Hleft
  · iapply right κ sender receiver (l.shift a.size) $$ Hright

theorem product_send (types : List (PackedType GF)) (components : ∀ ty ∈ types, Send ty) :
    Send (packedProduct types) := by
  induction types with
  | nil => intro sender receiver vs; exact .rfl
  | cons head tail ih =>
    exact product2_send head (packedProduct tail) (components head List.mem_cons_self)
      (ih (fun ty mem => components ty (List.mem_cons_of_mem _ mem)))

theorem product_sync (types : List (PackedType GF)) (components : ∀ ty ∈ types, Sync ty) :
    Sync (packedProduct types) := by
  induction types with
  | nil => intro κ sender receiver l; exact .rfl
  | cons head tail ih =>
    exact product2_sync head (packedProduct tail) (components head List.mem_cons_self)
      (ih (fun ty mem => components ty (List.mem_cons_of_mem _ mem)))

theorem sum_send (types : List (PackedType GF)) (variants : ∀ ty ∈ types, Send ty) :
    Send (packedSum types) := by
  intro sender receiver vs
  have shape (tid : NaInvPoolName) : (packedSum types).own tid vs = sumOwnership types tid vs := rfl
  rw [shape, shape]
  iunfold sumOwnership
  iintro ⟨%tag, H⟩
  cases found : types[tag]? with
  | none => isimp only [found] at H; iexfalso; iexact H
  | some ty =>
    isimp only [found] at H
    icases H with ⟨%payload, %pad, %concat, %len, Hown⟩
    iexists tag
    isimp only [found]
    iexists payload, pad
    iframe %concat %len
    iapply variants ty (List.mem_of_getElem? found) sender receiver payload $$ Hown

theorem sum_sync (types : List (PackedType GF)) (variants : ∀ ty ∈ types, Sync ty) :
    Sync (packedSum types) := by
  intro κ sender receiver l
  have shape (tid : NaInvPoolName) : (packedSum types).shared κ tid l = sumShared types κ tid l := rfl
  rw [shape, shape]
  iunfold sumShared
  iintro ⟨%tag, H⟩
  cases found : types[tag]? with
  | none => isimp only [found] at H; iexfalso; iexact H
  | some ty =>
    isimp only [found] at H
    icases H with ⟨Hheader, Hpayload⟩
    iexists tag
    isimp only [found]
    iframe Hheader
    iapply variants ty (List.mem_of_getElem? found) κ sender receiver (l.shift 1) $$ Hpayload

theorem product2_ownership_copy (a b : PackedType GF)
    (left : OwnershipCopy a.own) (right : OwnershipCopy b.own) :
    OwnershipCopy (packedProduct2 a b).own := by
  intro tid vs
  change Persistent (product2Ownership a b tid vs)
  unfold product2Ownership
  refine exists_persistent _ (h := ?_)
  intro xs
  refine exists_persistent _ (h := ?_)
  intro ys
  letI : Persistent (a.own tid xs) := left tid xs
  letI : Persistent (b.own tid ys) := right tid ys
  infer_instance

theorem product_ownership_copy (types : List (PackedType GF))
    (components : ∀ ty ∈ types, OwnershipCopy ty.own) : OwnershipCopy (packedProduct types).own := by
  induction types with
  | nil => intro tid vs; change Persistent (unitOwnership tid vs); unfold unitOwnership; infer_instance
  | cons head tail ih =>
    exact product2_ownership_copy head (packedProduct tail) (components head List.mem_cons_self)
      (ih (fun ty mem => components ty (List.mem_cons_of_mem _ mem)))

theorem sum_ownership_copy (types : List (PackedType GF))
    (variants : ∀ ty ∈ types, OwnershipCopy ty.own) : OwnershipCopy (packedSum types).own := by
  intro tid vs
  change Persistent (sumOwnership types tid vs)
  unfold sumOwnership
  refine exists_persistent _ (h := ?_)
  intro tag
  split
  next => infer_instance
  next ty found =>
    refine exists_persistent _ (h := ?_)
    intro payload
    refine exists_persistent _ (h := ?_)
    intro pad
    letI : Persistent (ty.own tid payload) := variants ty (List.mem_of_getElem? found) tid payload
    infer_instance

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed
