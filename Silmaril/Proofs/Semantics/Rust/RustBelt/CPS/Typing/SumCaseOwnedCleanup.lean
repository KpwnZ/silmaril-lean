module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Owned.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.Borrow
open Iris Iris.BI Iris.Std Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem join_uninit (tid : NaInvPoolName) (l : Location) (n a b : Nat)
    (oa ob : Ownership GF) (sizedA : OwnershipHasSize oa a) (sizedB : OwnershipHasSize ob b) :
    ownPtrOwnership n a oa tid [.lit (.loc l)] ∗
      ownPtrOwnership n b ob tid [.lit (.loc (l.shift a))] ⊢
    ownPtrOwnership n (a + b) (uninitOwnership (a + b)) tid [.lit (.loc l)] := by
  isimp only [ownPtrOwnership]
  iintro ⟨⟨Ha, HfreeA⟩, ⟨Hb, HfreeB⟩⟩
  isplitl [Ha Hb]
  · inext
    iunfold ownedCells at Ha Hb
    icases Ha with ⟨%xs, Hxs, Hox⟩
    icases Hb with ⟨%ys, Hys, Hoy⟩
    ihave %xa := sizedA tid xs $$ Hox
    ihave %yb := sizedB tid ys $$ Hoy
    iunfold ownedCells, uninitOwnership
    iexists (xs ++ ys)
    isplitl [Hxs Hys]
    · iapply (mapstoVec_append l 1 xs ys).mpr
      isimp only [xa]
      iframe Hxs Hys
    · ipureintro
      rw [List.length_append, xa, yb]
  · inext
    iapply (freeable_sz_split n a b l).mpr
    iframe HfreeA HfreeB

private theorem offset_zero_owner (tid : NaInvPoolName) (p : Expr) (n : Nat) (own : Ownership GF) :
    typeCtxEntry tid (.hasty (productOffsetPath p 0) (ownPtrOwnership n 1 own)) ⊢
      ∃ l : Location, ⌜evalPath p = some (.lit (.loc l))⌝ ∗ ownPtrOwnership n 1 own tid [.lit (.loc l)] := by
  iunfold typeCtxEntry
  iintro ⟨%v, %eval, Hown⟩
  by_cases loc : ∃ l : Location, v = .lit (.loc l)
  · obtain ⟨l, rfl⟩ := loc
    obtain ⟨base, evalBase, place⟩ := product_base_of_offset eval
    have zero : base.shift 0 = base := by cases base; simp [Location.shift]
    change base.shift 0 = l at place
    rw [zero] at place
    subst l
    iexists base
    iframe %evalBase Hown
  · have invalid : ownPtrOwnership n 1 own tid [v] = iprop(False) := by
      cases v with
      | recursive => rfl
      | lit lit =>
        cases lit with
        | loc l => exact (loc ⟨l, rfl⟩).elim
        | _ => rfl
    isimp only [invalid] at Hown
    iexfalso
    iexact Hown

theorem owned_sum_parts_rejoin_uninit (E : ExternalCtx) (L : LocalCtx) (p : Expr) (n : Nat)
    (types : List (PackedType GF)) (payload : PackedType GF) (fit : payload.size ≤ sumPayloadSize types)
    (rest : TypeCtx GF) :
    TypeCtxIncl E L (ownedSumParts p n types payload rest)
      (.hasty p (ownPtrOwnership n (packedSum types).size (uninitOwnership (packedSum types).size)) :: rest) := by
  intro tid q
  let width := sumPayloadSize types
  let pad := width - payload.size
  have total : payload.size + pad = width := Nat.add_sub_of_le fit
  have fullSize : (packedSum types).size = 1 + width := rfl
  have shift (l : Location) : (l.shift 1).shift payload.size = l.shift (1 + (payload.size : Int)) := by
    cases l
    simp [Location.shift, Int.add_assoc]
  isimp only [ownedSumParts, typeCtx]
  iintro _ _ HL ⟨Htag, Hpayload, Hpad, Hrest⟩
  have tagPath : productOffsetPath p 0 = .binOp .offset p (.lit (.int 0)) := rfl
  isimp only [← tagPath] at Htag
  icases offset_zero_owner tid p n (uninitOwnership 1) $$ Htag with ⟨%l, %base, Htag⟩
  have atPayload : evalPath (sumPayloadPath p) = some (.lit (.loc (l.shift 1))) := by
    simp [sumPayloadPath, evalPath, base]
  have atPad : evalPath (.binOp .offset p (.lit (.int (1 + (payload.size : Int))))) =
      some (.lit (.loc ((l.shift 1).shift payload.size))) := by
    simp [evalPath, base, shift]
  ihave Hpayload := (tctx_hasty_val' tid _ _ _ atPayload).mp $$ Hpayload
  ihave Hpad := (tctx_hasty_val' tid _ _ _ atPad).mp $$ Hpad
  have sized : OwnershipHasSize payload.own payload.size := payload.property.2.1
  ihave Htail := join_uninit tid (l.shift 1) n payload.size pad payload.own (uninitOwnership pad)
    sized (uninit_ownership_has_size pad) $$ [$Hpayload $Hpad]
  isimp only [total] at Htail
  ihave Hwhole := join_uninit tid l n 1 width (uninitOwnership 1) (uninitOwnership width)
    (uninit_ownership_has_size 1) (uninit_ownership_has_size width) $$ [$Htag $Htail]
  isimp only [← fullSize] at Hwhole
  imodintro
  iframe HL Hrest
  iapply (tctx_hasty_val' tid p _ _ base).mpr $$ Hwhole

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
