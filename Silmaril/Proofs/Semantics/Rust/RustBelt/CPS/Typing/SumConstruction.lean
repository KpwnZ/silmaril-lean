module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Construction.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Heap.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Memcpy.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed
open Iris Iris.BI Iris.Std Iris.ProgramLogic Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem bind_item (frame : ContextItem) {e whole : Expr} (fills : frame.fill e = whole)
    (post : Value → IProp GF) :
    WP e {{ v, WP (frame.fill v.toExpr) {{ post }} }} ⊢ WP whole {{ post }} :=
  fills ▸ wp_bind (EvContext.fill ([frame] : Context))

private theorem eval_path_closed {p : Expr} {v : Value} (eval : evalPath p = some v) :
    p.Closed [] := by
  unfold evalPath at eval
  split at eval
  next base i =>
    split at eval
    next _ atBase =>
      simpa [Expr.Closed, Expr.isClosed] using eval_path_closed atBase
    next => cases eval
  next => exact closed_of_toValue (by simp [eval])
termination_by sizeOf p

private theorem seq_anon {first tail : Expr} (closed : tail.Closed []) (post : Value → IProp GF) :
    WP first {{ _v, ▷ WP tail {{ post }} }} ⊢ WP (Expr.letIn .anon first tail) {{ post }} := by
  let k : Value := .recursive .anon [.anon] tail closed
  iintro H
  iapply bind_item (.appR k [] []) (e := first) (whole := .letIn .anon first tail) rfl
  iapply wp_wand $$ H
  iintro %v H
  isimp only [ContextItem.fill, List.map_nil, List.nil_append]
  iapply wp_rec_one .anon .anon tail closed v
  have body : unaryBody .anon .anon tail v = tail := rfl
  isimp only [body]
  iexact H

private theorem install_sum (types : List (PackedType GF)) (tag : Nat) (ty : PackedType GF)
    (lookup : types[tag]? = some ty) (tid : NaInvPoolName) (l : Location) (pad : List Value)
    (lengthEq : ty.size + pad.length = sumPayloadSize types) :
    mapsto l 1 (.lit (.int tag)) ∗ mapstoVec (l.shift (1 + (ty.size : Int))) 1 pad ∗
      ownedCells (l.shift 1) ty.own tid ⊢ ownedCells l (sumOwnership types) tid := by
  iintro ⟨Htag, Hpad, Hown⟩
  iapply (split_sum_mt types tid l).mpr
  iexists tag
  isimp only [sumSplitPayload, lookup, sumHeader]
  iframe Hown Htag
  iexists pad
  iframe %lengthEq Hpad

-- Open the destination and hold its close until the selected payload has been installed.
private theorem wp_sum_tag (E : ExternalCtx) (L : LocalCtx) (tag : Nat)
    (types : List (PackedType GF)) (dstIn dstOut : Ownership GF) (dst : Expr)
    (tid : NaInvPoolName) (qL : Qp) (v : Value) (eval : evalPath dst = some v) :
    ⊢ typedWrite E L dstIn (packedSum types).size (packedSum types).own dstOut -∗
      lftCtx -∗ externalCtx E -∗ localCtxAt qL L -∗ dstIn tid [v] -∗
      WP (sumUnitExpr (tag : Int) dst) {{ _w,
        ∃ (l : Location) (old : List Value), ⌜v = .lit (.loc l)⌝ ∗
          ⌜old.length = sumPayloadSize types⌝ ∗ mapsto l 1 (.lit (.int tag)) ∗
          mapstoVec (l.shift 1) 1 old ∗
          (▷ ownedCells l (sumOwnership types) tid ={⊤}=∗ localCtxAt qL L ∗ dstOut tid [v]) }} := by
  iunfold typedWrite
  iintro #Hwrite #HLft #HE HL HDst
  iapply bind_item (.writeL .na1 (.lit (.int tag))) (e := dst)
    (whole := sumUnitExpr (tag : Int) dst) rfl
  ihave Hpath := wp_eval_path ⊤ dst v eval
  iapply wp_wand $$ Hpath
  iintro %w %eq
  subst w
  isimp only [ContextItem.fill]
  iapply fupd_wp
  have mask : (↑lftN ∪ ↑lrustN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  imod Hwrite $$ %v %tid %(⊤ : CoPset) %qL %mask HLft HE HL HDst with
    ⟨%l, %old, %facts, Hcells, Hclose⟩
  obtain ⟨blockSize, rfl⟩ := facts
  have sumOwn : (packedSum types).own = sumOwnership types := rfl
  isimp only [sumOwn] at Hclose
  have lengthEq : old.length = 1 + sumPayloadSize types := blockSize
  cases old with
  | nil => simp only [List.length_nil] at lengthEq; omega
  | cons prev old =>
    have tailSize : old.length = sumPayloadSize types := by simp only [List.length_cons] at lengthEq; omega
    isimp only [mapstoVec] at Hcells
    icases Hcells with ⟨Htag, Htail⟩
    imodintro
    isimp only [Value.toExpr]
    ihave Htag := wp_write_na ⊤ l prev (e := .lit (.int tag))
      (v := .lit (.int tag)) rfl $$ [Htag]
    · iapply later_intro $$ Htag
    iapply wp_wand $$ Htag
    iintro %w ⟨_, Htag⟩
    iexists l, old
    iframe %tailSize Htag Htail Hclose
    ipureintro
    rfl

theorem type_sum_unit_instr (E : ExternalCtx) (L : LocalCtx)
    (tag : Nat) (types : List (PackedType GF)) (dstIn dstOut : Ownership GF)
    (dst : Expr)
    (lookup : types[tag]? = some packedUnit)
    (write : ⊢ typedWrite E L dstIn (packedSum types).size (packedSum types).own dstOut) :
    ⊢ typedInstruction E L [.hasty dst dstIn]
      (sumUnitExpr (tag : Int) dst) (fun _ => [.hasty dst dstOut]) := by
  iunfold typedInstruction
  isimp only [typeCtx, typeCtxEntry]
  iintro %tid #HLft #HE Hpool HL ⟨⟨%v, %eval, HDst⟩, _⟩
  isimp only [← local_ctx_at_one L] at HL
  ihave #Hwrite := write
  ihave Htag := wp_sum_tag E L tag types dstIn dstOut dst tid 1 v eval $$ Hwrite HLft HE HL HDst
  iapply wp_fupd
  iapply wp_wand $$ Htag
  iintro %_ ⟨%l, %old, %addr, %len, Htag, Hpad, Hclose⟩
  subst v
  imod Hclose $$ [Htag Hpad] with ⟨HL, HDst⟩
  · inext
    have padSize : (packedUnit (GF := GF)).size + old.length = sumPayloadSize types := by
      change 0 + old.length = _
      simpa using len
    iapply install_sum types tag packedUnit lookup tid l old padSize
    isimp only [show (packedUnit (GF := GF)).size = 0 from rfl, Int.ofNat_zero, Int.add_zero]
    iframe Htag Hpad
    iunfold ownedCells
    iexists ([] : List Value)
    isimp only [mapstoVec, packedUnit, packPointee, type_pack, PackedType.own, type_unpack, unitOwnership]
    isplitl []
    · itrivial
    · itrivial
  imodintro
  isimp only [local_ctx_at_one L] at HL
  iframe Hpool HL
  isplitl [HDst]
  · iexists (.lit (.loc l)); iframe %eval HDst
  · itrivial

theorem type_sum_unit (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF)
    (tag : Int) (types : List (PackedType GF)) (dstIn dstOut : Ownership GF)
    (dst e : Expr)
    (closed : e.Closed []) (nonnegative : 0 ≤ tag) (sty : PackedType GF) (sumEq : sty = packedSum types)
    (extract : TypeCtxExtractHasty E L dst dstIn T rest)
    (lookup : types[tag.toNat]? = some packedUnit)
    (write : ⊢ typedWrite E L dstIn sty.size sty.own dstOut) :
    typedBody E L C (.hasty dst dstOut :: rest) e ⊢
      typedBody E L C T (.letIn .anon (sumUnitExpr tag dst) e) := by
  subst sty
  have instr := type_sum_unit_instr E L tag.toNat types dstIn dstOut dst lookup write
  rw [Int.toNat_of_nonneg nonnegative] at instr
  exact type_seq E L C T rest [.hasty dst dstIn] [.hasty dst dstOut]
    (sumUnitExpr tag dst) e closed instr extract

theorem type_sum_assign_instr (E : ExternalCtx) (L : LocalCtx)
    (tag : Nat) (types : List (PackedType GF)) (ty : PackedType GF) (dstIn dstOut : Ownership GF)
    (dst src : Expr)
    (lookup : types[tag]? = some ty)
    (write : ⊢ typedWrite E L dstIn (packedSum types).size (packedSum types).own dstOut) :
    ⊢ typedInstruction E L [.hasty dst dstIn, .hasty src ty.own]
      (sumAssignExpr (tag : Int) dst src) (fun _ => [.hasty dst dstOut]) := by
  iunfold typedInstruction
  isimp only [typeCtx, typeCtxEntry]
  iintro %tid #HLft #HE Hpool HL ⟨⟨%v, %evalDst, HDst⟩, ⟨%u, %evalSrc, Hown⟩, _⟩
  have closedDst := eval_path_closed evalDst
  have closedSrc := eval_path_closed evalSrc
  have closedTail : (Expr.write .na1 (sumPayloadPath dst) src).Closed [] := by
    simp [sumPayloadPath, Expr.Closed, Expr.isClosed, closedDst, closedSrc]
  isimp only [← local_ctx_at_one L] at HL
  iunfold sumAssignExpr
  iapply seq_anon closedTail
  ihave #Hwrite := write
  ihave Htag := wp_sum_tag E L tag types dstIn dstOut dst tid 1 v evalDst $$ Hwrite HLft HE HL HDst
  iapply wp_wand $$ Htag
  iintro %_ ⟨%l, %old, %addr, %len, Htag, Htail, Hclose⟩
  subst v
  inext
  have evalPayload : evalPath (sumPayloadPath dst) = some (.lit (.loc (l.shift 1))) := by
    simp [sumPayloadPath, evalPath, evalDst]
  iapply bind_item (.writeL .na1 src) (e := sumPayloadPath dst)
    (whole := .write .na1 (sumPayloadPath dst) src) rfl
  ihave Hpath := wp_eval_path ⊤ (sumPayloadPath dst) (.lit (.loc (l.shift 1))) evalPayload
  iapply wp_wand $$ Hpath
  iintro %w %eq
  subst w
  isimp only [ContextItem.fill, Value.toExpr]
  iapply bind_item (.writeR .na1 (.lit (.loc (l.shift 1)))) (e := src)
    (whole := .write .na1 (.lit (.loc (l.shift 1))) src) rfl
  ihave Hpath := wp_eval_path ⊤ src u evalSrc
  iapply wp_wand $$ Hpath
  iintro %w %eq
  subst w
  have locExpr : (Value.lit (.loc (l.shift 1))).toExpr = .lit (.loc (l.shift 1)) := rfl
  isimp only [ContextItem.fill, locExpr]
  have sized : ty.own tid [u] ⊢ ⌜[u].length = ty.size⌝ := ty.property.2.1 tid [u]
  ihave %size := sized $$ Hown
  have width : ty.size = 1 := size.symm
  have fits := sum_payload_fits types tag ty lookup
  cases old with
  | nil => simp only [List.length_nil] at len; omega
  | cons prev pad =>
    have padSize : ty.size + pad.length = sumPayloadSize types := by
      simp only [List.length_cons] at len
      omega
    have shifted : (l.shift 1).shift 1 = l.shift (1 + (ty.size : Int)) := by
      rw [width]
      cases l
      simp [Location.shift, Int.add_assoc]
    isimp only [mapstoVec, shifted] at Htail
    icases Htail with ⟨Hcell, Hpad⟩
    iapply wp_fupd
    ihave Hwrite := wp_write_na ⊤ (l.shift 1) prev (toValue_toExpr u) $$ [Hcell]
    · iapply later_intro $$ Hcell
    iapply wp_wand $$ Hwrite
    iintro %_ ⟨_, Hcell⟩
    imod Hclose $$ [Htag Hpad Hcell Hown] with ⟨HL, HDst⟩
    · inext
      iapply install_sum types tag ty lookup tid l pad padSize
      iframe Htag Hpad
      iunfold ownedCells
      iexists [u]
      isimp only [mapstoVec]
      iframe Hcell Hown
    imodintro
    isimp only [local_ctx_at_one L] at HL
    iframe Hpool HL
    isplitl [HDst]
    · iexists (.lit (.loc l)); iframe %evalDst HDst
    · itrivial

theorem type_sum_assign (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF)
    (tag : Int) (types : List (PackedType GF)) (ty : PackedType GF) (dstIn dstOut : Ownership GF)
    (dst src e : Expr)
    (closed : e.Closed []) (nonnegative : 0 ≤ tag) (sty : PackedType GF) (sumEq : sty = packedSum types)
    (extract : TypeCtxExtractCtx E L [.hasty dst dstIn, .hasty src ty.own] T rest)
    (lookup : types[tag.toNat]? = some ty)
    (write : ⊢ typedWrite E L dstIn sty.size sty.own dstOut) :
    typedBody E L C (.hasty dst dstOut :: rest) e ⊢
      typedBody E L C T (.letIn .anon (sumAssignExpr tag dst src) e) := by
  subst sty
  have instr := type_sum_assign_instr E L tag.toNat types ty dstIn dstOut dst src lookup write
  rw [Int.toNat_of_nonneg nonnegative] at instr
  exact type_seq E L C T rest [.hasty dst dstIn, .hasty src ty.own] [.hasty dst dstOut]
    (sumAssignExpr tag dst src) e closed instr extract

theorem type_sum_memcpy_instr (E : ExternalCtx) (L : LocalCtx)
    (tag : Nat) (types : List (PackedType GF)) (ty : PackedType GF) (dstIn dstOut srcIn srcOut : Ownership GF)
    (dst src : Expr)
    (lookup : types[tag]? = some ty)
    (write : ⊢ typedWrite E L dstIn (packedSum types).size (packedSum types).own dstOut)
    (read : ⊢ typedRead E L srcIn ty.own srcOut) :
    ⊢ typedInstruction E L [.hasty dst dstIn, .hasty src srcIn]
      (sumMemcpyExpr (tag : Int) (ty.size : Int) dst src) (fun _ => [.hasty dst dstOut, .hasty src srcOut]) := by
  iunfold typedInstruction
  isimp only [typeCtx, typeCtxEntry]
  iintro %tid #HLft #HE Hpool HL ⟨⟨%v, %evalDst, HDst⟩, ⟨%u, %evalSrc, HSrc⟩, _⟩
  have closedDst := eval_path_closed evalDst
  have closedSrc := eval_path_closed evalSrc
  let size : Int := ty.size
  let tail := memcpyExpr (sumPayloadPath dst) (.lit (.int size)) src
  have closedTail : tail.Closed [] := by
    simp [tail, memcpyExpr, sumPayloadPath, Expr.Closed, Expr.isClosed, Expr.areClosed,
      memcpyFn.closed, closedDst, closedSrc]
  -- The destination loan stays open across the source access and the copy.
  let qL : Qp := (1 : Qp).half
  have halves := local_ctx_half (GF := GF) 1 L
  isimp only [← local_ctx_at_one L] at HL
  icases halves.mp $$ HL with ⟨HDstL, HSrcL⟩
  iunfold sumMemcpyExpr
  iapply seq_anon closedTail
  ihave #Hwrite := write
  ihave Htag := wp_sum_tag E L tag types dstIn dstOut dst tid qL v evalDst $$ Hwrite HLft HE HDstL HDst
  iapply wp_wand $$ Htag
  iintro %_ ⟨%l, %old, %addr, %len, Htag, Htail, HDstClose⟩
  subst v
  inext
  have evalPayload : evalPath (sumPayloadPath dst) = some (.lit (.loc (l.shift 1))) := by
    simp [sumPayloadPath, evalPath, evalDst]
  iapply bind_item (.appR memcpyFn [] [.lit (.int size), src]) (e := sumPayloadPath dst)
    (whole := tail) rfl
  ihave Hpath := wp_eval_path ⊤ (sumPayloadPath dst) (.lit (.loc (l.shift 1))) evalPayload
  iapply wp_wand $$ Hpath
  iintro %w %eq
  subst w
  have locExpr (address : Location) : (Value.lit (.loc address)).toExpr = .lit (.loc address) := rfl
  have memcpyApp (a b c : Expr) : Expr.app memcpyFn.toExpr [a, b, c] = memcpyExpr a b c := rfl
  isimp only [ContextItem.fill, List.map_nil, List.nil_append, locExpr, memcpyApp]
  iapply bind_item (.appR memcpyFn [.lit (.loc (l.shift 1)), .lit (.int size)] []) (e := src)
    (whole := memcpyExpr (.lit (.loc (l.shift 1))) (.lit (.int size)) src) rfl
  ihave Hpath := wp_eval_path ⊤ src u evalSrc
  iapply wp_wand $$ Hpath
  iintro %w %eq
  subst w
  isimp only [ContextItem.fill, List.map_cons, List.map_nil, List.cons_append, List.nil_append, memcpyApp]
  iapply fupd_wp
  have mask : (↑lftN ∪ ↑lrustN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  ihave #Hread := read
  iunfold typedRead at Hread
  imod Hread $$ %u %tid %(⊤ : CoPset) %qL %mask HLft HE Hpool HSrcL HSrc with
    ⟨%s, %vs, %q, %srcAddress, HSrcCells, Hown, HSrcClose⟩
  subst u
  isimp only [locExpr, show (Value.lit (.int size)).toExpr = .lit (.int size) from rfl]
  have sized : (▷ ty.own tid vs) ⊢ (▷ ⌜vs.length = ty.size⌝) ∗ (▷ ty.own tid vs) :=
    (and_intro (later_mono (ty.property.2.1 tid vs)) .rfl).trans persistent_and_sep_mp
  icases sized $$ Hown with ⟨Hsize, Hown⟩
  imod Hsize with %srcLen
  have fits := sum_payload_fits types tag ty lookup
  let front := old.take ty.size
  let pad := old.drop ty.size
  have prefixSize : front.length = ty.size := by
    simp only [front, List.length_take, len]
    exact Nat.min_eq_left fits
  have padSize : ty.size + pad.length = sumPayloadSize types := by
    simp only [pad, List.length_drop, len]
    omega
  have split := (mapstoVec_append (GF := GF) (l.shift 1) 1 front pad).mp
  have combine : front ++ pad = old := List.take_append_drop _ _
  have shifted : (l.shift 1).shift front.length = l.shift (1 + (ty.size : Int)) := by
    rw [prefixSize]
    cases l
    simp [Location.shift, Int.add_assoc]
  rw [combine, shifted] at split
  icases split $$ Htail with ⟨HDstCells, Hpad⟩
  imodintro
  iapply wp_fupd
  have dstSize : (front.length : Int) = size := congrArg Int.ofNat prefixSize
  have srcSize : (vs.length : Int) = size := congrArg Int.ofNat srcLen
  ihave Hcopy := wp_memcpy ⊤ (l.shift 1) s front vs q size dstSize srcSize $$ [$HDstCells $HSrcCells]
  have notVal : toVal (memcpyExpr (.lit (.loc (l.shift 1))) (.lit (.int size)) (.lit (.loc s))) = none := rfl
  have age := wp_frame_step_l' (s := .NotStuck) (E₁ := (⊤ : CoPset)) (E₂ := ⊤)
    (R := ty.own tid vs)
    (Φ := fun w => iprop(⌜w = .lit .poison⌝ ∗ mapstoVec (l.shift 1) 1 vs ∗ mapstoVec s q vs))
    notVal LawfulSet.subset_refl
  ihave Haged := age $$ [$Hown $Hcopy]
  iapply wp_wand $$ Haged
  iintro %w ⟨Hown, _, HDstCells, HSrcCells⟩
  imod HSrcClose $$ HSrcCells with ⟨Hpool, HSrcL, HSrc⟩
  imod HDstClose $$ [Htag Hpad Hown HDstCells] with ⟨HDstL, HDst⟩
  · inext
    iapply install_sum types tag ty lookup tid l pad padSize
    iframe Htag Hpad
    iunfold ownedCells
    iexists vs
    iframe Hown HDstCells
  imodintro
  ihave HL := halves.mpr $$ [$HDstL $HSrcL]
  isimp only [local_ctx_at_one L] at HL
  iframe Hpool HL
  isplitl [HDst]
  · iexists (.lit (.loc l)); iframe %evalDst HDst
  isplitl [HSrc]
  · iexists (.lit (.loc s)); iframe %evalSrc HSrc
  · itrivial

theorem type_sum_memcpy (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF)
    (tag : Int) (types : List (PackedType GF)) (ty : PackedType GF) (dstIn dstOut srcIn srcOut : Ownership GF)
    (dst src e : Expr) (size : Int)
    (closed : e.Closed []) (nonnegative : 0 ≤ tag) (sty : PackedType GF) (sumEq : sty = packedSum types)
    (extract : TypeCtxExtractCtx E L [.hasty dst dstIn, .hasty src srcIn] T rest)
    (lookup : types[tag.toNat]? = some ty)
    (write : ⊢ typedWrite E L dstIn sty.size sty.own dstOut)
    (read : ⊢ typedRead E L srcIn ty.own srcOut)
    (sizeEq : (ty.size : Int) = size) :
    typedBody E L C (.hasty dst dstOut :: .hasty src srcOut :: rest) e ⊢
      typedBody E L C T (.letIn .anon (sumMemcpyExpr tag size dst src) e) := by
  subst sty
  subst size
  have instr := type_sum_memcpy_instr E L tag.toNat types ty dstIn dstOut srcIn srcOut dst src lookup write read
  rw [Int.toNat_of_nonneg nonnegative] at instr
  exact type_seq E L C T rest [.hasty dst dstIn, .hasty src srcIn]
    [.hasty dst dstOut, .hasty src srcOut] (sumMemcpyExpr tag (ty.size : Int) dst src) e closed instr extract

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
