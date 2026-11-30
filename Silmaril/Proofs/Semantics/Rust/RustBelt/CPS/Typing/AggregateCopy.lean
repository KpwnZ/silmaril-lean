module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Copy.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Aggregate.Traits.Thms

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.Shared
open Operational (Location)
open Iris Iris.BI Iris.Std Lifetime

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private theorem shift_add (l : Location) (a b : Nat) :
    (l.shift a).shift b = l.shift ((a + b : Nat) : Int) := by
  cases l
  simp [Location.shift, Int.add_assoc]

private theorem shift_zero (l : Location) : l.shift (0 : Nat) = l := by
  cases l
  simp [Location.shift]

private theorem shift_injective (l : Location) : Function.Injective (fun n : Nat => l.shift n) := by
  intro i j eq
  have h := congrArg Location.offset eq
  simp only [Location.shift] at h
  omega

private theorem mem_shr_locs (l : Location) (n : Nat) (p : Pos) :
    p ∈ shrLocsE l n ↔ ∃ i < n, p ∈ (↑(shrCellN (l.shift i)) : CoPset) := by
  induction n generalizing l with
  | zero => simp [shrLocsE, LawfulSet.mem_empty]
  | succ n ih =>
    rw [shrLocsE, LawfulSet.mem_union, ih]
    constructor
    · rintro (head | ⟨i, lt, tail⟩)
      · exact ⟨0, by omega, by simpa only [shift_zero] using head⟩
      · refine ⟨1 + i, by omega, ?_⟩
        rwa [← shift_add l 1 i]
    · rintro ⟨i, lt, cell⟩
      cases i with
      | zero => exact Or.inl (by simpa only [shift_zero] using cell)
      | succ i =>
        refine Or.inr ⟨i, by omega, ?_⟩
        have addr : (l.shift 1).shift i = l.shift (i + 1 : Nat) :=
          (shift_add l 1 i).trans (congrArg (fun n : Nat => l.shift n) (Nat.one_add i))
        rwa [addr]

private theorem shr_locs_mono (l : Location) {m n : Nat} (le : m ≤ n) :
    shrLocsE l m ⊆ shrLocsE l n := by
  intro p hp
  obtain ⟨i, lt, hi⟩ := (mem_shr_locs l m p).mp hp
  exact (mem_shr_locs l n p).mpr ⟨i, Nat.lt_of_lt_of_le lt le, hi⟩

private theorem shr_locs_append (l : Location) (m n : Nat) :
    shrLocsE l (m + n) = shrLocsE l m ∪ shrLocsE (l.shift m) n := by
  ext p
  simp only [LawfulSet.mem_union, mem_shr_locs, shift_add]
  constructor
  · rintro ⟨i, lt, hi⟩
    by_cases before : i < m
    · exact Or.inl ⟨i, before, hi⟩
    · refine Or.inr ⟨i - m, by omega, ?_⟩
      rwa [show m + (i - m) = i by omega]
  · rintro (⟨i, lt, hi⟩ | ⟨i, lt, hi⟩)
    · exact ⟨i, by omega, hi⟩
    · exact ⟨m + i, by omega, hi⟩

private theorem shr_locs_adjacent (l : Location) (m n : Nat) :
    shrLocsE l m ## shrLocsE (l.shift m) n := by
  intro p hp
  obtain ⟨i, lt, hi⟩ := (mem_shr_locs l m p).mp hp.1
  obtain ⟨j, _, hj⟩ := (mem_shr_locs (l.shift m) n p).mp hp.2
  rw [shift_add] at hj
  apply ndot_ne_disjoint shrN _ p ⟨hi, hj⟩
  intro he
  have offsets := (List.cons.inj (List.cons.inj he).2).1
  have hloc : l.shift i = l.shift ((m + j : Nat) : Int) := by
    cases l
    simp only [Location.shift, Location.mk.injEq, true_and]
    exact Pos.encode_inj offsets
  have := shift_injective l hloc
  omega

private theorem common_fraction (p q : Qp) : ∃ r dp dq : Qp, r + dp = p ∧ r + dq = q := by
  have half_lt (x : Qp) : x.half < x := by
    have pos := x.2
    grind
  by_cases le : p.val ≤ q.val
  · have lt : p.half < q := by have := half_lt p; grind
    obtain ⟨dq, hdq⟩ := Qp.lt_iff_exists_add.mp lt
    exact ⟨p.half, p.half, dq, Qp.half_add_half p, hdq⟩
  · have lt : q.half < p := by have := half_lt q; grind
    obtain ⟨dp, hdp⟩ := Qp.lt_iff_exists_add.mp lt
    exact ⟨q.half, dp, q.half, hdp, Qp.half_add_half q⟩

-- Keep the residual heap fragment until the delayed loan returns. Equal
-- widths suffice for points-to agreement, so the close need not inspect
-- or duplicate any value ownership.
private theorem split_copy_loan (ty : PackedType GF) (l : Location) (tid : NaInvPoolName)
    (r extra : Qp) :
    (▷ copyCellsAt ty.own l (r + extra) tid) ⊢
      (▷ copyCellsAt ty.own l r tid) ∗
        ((▷ copyCellsAt ty.own l r tid) -∗ ▷ copyCellsAt ty.own l (r + extra) tid) := by
  iunfold copyCellsAt
  iintro ⟨%vs, Hcells, Hown⟩
  have split := (mapstoVec_fractional (GF := GF) l vs).fractional r extra
  icases later_mono split.mp $$ Hcells with ⟨Hloan, Hresidual⟩
  have sized (ws : List Value) : ty.own tid ws ⊢ ⌜ws.length = ty.size⌝ :=
    ty.property.2.1 tid ws
  ihave #Hsize := later_mono (sized vs) $$ Hown
  isplitl [Hloan Hown]
  · inext
    iexists vs
    iframe Hloan Hown
  · iintro ⟨%ws, Hloan, Hown⟩
    inext
    ihave %oldLen := Hsize
    ihave %newLen := sized ws $$ Hown
    icases (mapstoVec_op l r extra (newLen.trans oldLen.symm)).mp $$ [$Hloan $Hresidual] with ⟨_, Hcells⟩
    iexists ws
    iframe Hcells Hown

theorem unit_copy : PackedCopy (packedUnit (GF := GF)) := by
  refine ⟨product_ownership_copy [] (by simp), ?_⟩
  intro κ tid l q E F _ _
  have pool : F \ shrLocsE l (packedUnit (GF := GF)).size = F := by
    change F \ (∅ : CoPset) = F
    exact LawfulSet.diff_empty
  isimp only [pool]
  iintro _ _ Hpool Htok
  imodintro
  iexists 1
  iframe Hpool
  isplitl []
  · inext
    iunfold copyCellsAt
    iexists ([] : List Value)
    change ⊢ iprop(True ∗ ⌜([] : List Value) = []⌝)
    itrivial
  · iintro Hpool _
    imodintro
    iframe Hpool Htok

theorem product2_copy (a b : PackedType GF) (copyA : PackedCopy a) (copyB : PackedCopy b) :
    PackedCopy (packedProduct2 a b) := by
  refine ⟨product2_ownership_copy a b copyA.own_copy copyB.own_copy, ?_⟩
  intro κ tid l q E F hE
  let right := l.shift a.size
  let A := shrLocsE l a.size
  let B := shrLocsE right b.size
  change shrLocsE l (a.size + b.size + 1) ⊆ F → _
  intro hF
  have hA : shrLocsE l (a.size + 1) ⊆ F :=
    LawfulSet.subset_trans (shr_locs_mono l (by omega)) hF
  have hB : shrLocsE right (b.size + 1) ⊆ F \ A := by
    have append := shr_locs_append l a.size (b.size + 1)
    rw [← Nat.add_assoc] at append
    intro i hi
    apply LawfulSet.mem_diff.mpr
    exact ⟨hF i (append ▸ LawfulSet.mem_union.mpr (Or.inr hi)),
      fun hAi => shr_locs_adjacent l a.size (b.size + 1) i ⟨hAi, hi⟩⟩
  have pool : F \ shrLocsE l (packedProduct2 a b).size = (F \ A) \ B := by
    change F \ shrLocsE l (a.size + b.size) = (F \ A) \ B
    rw [shr_locs_append]
    ext i
    simp only [LawfulSet.mem_diff, LawfulSet.mem_union]
    grind
  have shared : (packedProduct2 a b).shared κ tid l = iprop(a.shared κ tid l ∗ b.shared κ tid right) := rfl
  have own : (packedProduct2 a b).own = product2Ownership a b := rfl
  have split := split_prod_mt a b tid
  have halves := (lft_tok_fractional (GF := GF) G.atomicName κ).fractional q.half q.half
  rw [Qp.half_add_half] at halves
  isimp only [shared, pool, own]
  iintro #HLft #HaHb Hpool Htok
  icases HaHb with ⟨#Ha, #Hb⟩
  icases halves.mp $$ Htok with ⟨Hta, Htb⟩
  imod copyA.copy_shr_acc κ tid l q.half E F hE hA $$ HLft Ha Hpool Hta with
    ⟨%qa, Hpool, HaLoan, HaClose⟩
  imod copyB.copy_shr_acc κ tid right q.half E (F \ A) hE hB $$ HLft Hb Hpool Htb with
    ⟨%qb, Hpool, HbLoan, HbClose⟩
  obtain ⟨r, da, db, rfl, rfl⟩ := common_fraction qa qb
  icases split_copy_loan a l tid r da $$ HaLoan with ⟨HaLoan, HaJoin⟩
  icases split_copy_loan b right tid r db $$ HbLoan with ⟨HbLoan, HbJoin⟩
  imodintro
  iexists r
  iframe Hpool
  isplitl [HaLoan HbLoan]
  · inext
    iapply (split r l).mpr
    iframe HaLoan HbLoan
  · iintro Hpool Hloan
    icases later_mono (split r l).mp $$ Hloan with ⟨HaLoan, HbLoan⟩
    ihave HbLoan := HbJoin $$ HbLoan
    imod HbClose $$ Hpool HbLoan with ⟨Hpool, Htb⟩
    ihave HaLoan := HaJoin $$ HaLoan
    imod HaClose $$ Hpool HaLoan with ⟨Hpool, Hta⟩
    imodintro
    iframe Hpool
    iapply halves.mpr
    iframe Hta Htb

theorem product_copy (types : List (PackedType GF)) (copies : ∀ ty ∈ types, PackedCopy ty) :
    PackedCopy (packedProduct types) := by
  induction types with
  | nil => exact unit_copy
  | cons head tail ih =>
    exact product2_copy head (packedProduct tail) (copies head List.mem_cons_self)
      (ih (fun ty mem => copies ty (List.mem_cons_of_mem _ mem)))

-- A residual tag fragment pins the variant before the returned payload is
-- passed to its close. The header's fractional law rejoins the padding vector.
private theorem rejoin_sum_loan (types : List (PackedType GF)) (tid : NaInvPoolName)
    (l : Location) (i : Nat) (ty : PackedType GF) (lookup : types[i]? = some ty)
    (r extra : Qp) :
    (▷ sumHeader l i ty.size (sumPayloadSize types) extra) ∗
      (▷ copyCellsAt (sumOwnership types) l r tid) ⊢
        ▷ (sumHeader l i ty.size (sumPayloadSize types) (r + extra) ∗
          copyCellsAt ty.own (l.shift 1) r tid) := by
  iintro ⟨Hkept, Hloan⟩
  inext
  icases (split_sum_copy_cells types tid l r).mp $$ Hloan with ⟨%j, H⟩
  cases found : types[j]? with
  | none =>
    isimp only [found] at H
    iexfalso
    iexact H
  | some variant =>
    isimp only [found, sumHeader] at H
    isimp only [sumHeader] at Hkept
    icases H with ⟨⟨Htag, Hpad⟩, Hpayload⟩
    icases Hkept with ⟨Hkept, HkeptPad⟩
    icases persistent_entails_right (mapsto_agree l r extra (.lit (.int j)) (.lit (.int i))) $$
      [$Htag $Hkept] with ⟨%equal, Htags⟩
    have tag : j = i := by
      have same := Operational.Literal.int.inj (Value.lit.inj equal)
      exact Int.ofNat_inj.mp same
    subst j
    have same := Option.some.inj (found.symm.trans lookup)
    subst variant
    iframe Hpayload
    iapply ((sumHeader_fractional (GF := GF) l i ty.size (sumPayloadSize types)).fractional r extra).mpr
    iunfold sumHeader
    icases Htags with ⟨Htag, Hkept⟩
    isplitl [Htag Hpad] <;> iframe

theorem sum_copy (types : List (PackedType GF)) (copies : ∀ ty ∈ types, PackedCopy ty) :
    PackedCopy (packedSum types) := by
  refine ⟨sum_ownership_copy types (fun ty mem => (copies ty mem).own_copy), ?_⟩
  intro κ tid l q E F hE
  change shrLocsE l (1 + sumPayloadSize types + 1) ⊆ F → _
  intro hF
  have hLft : ↑lftN ⊆ E := LawfulSet.subset_trans LawfulSet.union_subset_left hE
  have halves := (lft_tok_fractional (GF := GF) G.atomicName κ).fractional q.half q.half
  rw [Qp.half_add_half] at halves
  have shared : (packedSum types).shared κ tid l = sumShared types κ tid l := rfl
  have own : (packedSum types).own = sumOwnership types := rfl
  isimp only [shared, own, sumShared]
  iintro #HLft Hshared Hpool Htok
  icases Hshared with ⟨%tag, Hshared⟩
  cases found : types[tag]? with
  | none =>
    isimp only [found] at Hshared
    iexfalso
    iexact Hshared
  | some ty =>
    isimp only [found] at Hshared
    icases Hshared with ⟨#Hheader, #Hpayload⟩
    let payload := l.shift 1
    let Header := sumHeader (GF := GF) l tag ty.size (sumPayloadSize types)
    have fit := sum_payload_fits types tag ty found
    have inside {n : Nat} (le : n ≤ sumPayloadSize types) :
        shrLocsE payload n ⊆ shrLocsE l (1 + sumPayloadSize types) := by
      rw [shr_locs_append]
      exact LawfulSet.subset_trans (shr_locs_mono payload le) LawfulSet.union_subset_right
    have hPayload : shrLocsE payload (ty.size + 1) ⊆ F := by
      rw [Nat.add_assoc, shr_locs_append l 1 (sumPayloadSize types + 1)] at hF
      exact LawfulSet.subset_trans (shr_locs_mono payload (by omega))
        (LawfulSet.subset_trans LawfulSet.union_subset_right hF)
    have reduced : F \ shrLocsE l (packedSum types).size ⊆ F \ shrLocsE payload ty.size :=
      LawfulSet.diff_subset_diff_right (inside fit)
    icases halves.mp $$ Htok with ⟨HheaderTok, HpayloadTok⟩
    imod frac_bor_acc κ Header q.half E hLft $$ HLft Hheader HheaderTok with
      ⟨%qh, HheaderLoan, HheaderClose⟩
    imod (copies ty (List.mem_of_getElem? found)).copy_shr_acc κ tid payload q.half E F hE hPayload $$
      HLft Hpayload Hpool HpayloadTok with ⟨%qp, Hpool, HpayloadLoan, HpayloadClose⟩
    icases NonAtomicInvariant.own_acc reduced $$ Hpool with ⟨Hpool, HpoolClose⟩
    obtain ⟨r, dh, dp, rfl, rfl⟩ := common_fraction qh qp
    have split := (sumHeader_fractional (GF := GF) l tag ty.size (sumPayloadSize types)).fractional r dh
    icases later_mono split.mp $$ HheaderLoan with ⟨HheaderLoan, Hkept⟩
    icases split_copy_loan ty payload tid r dp $$ HpayloadLoan with ⟨HpayloadLoan, HpayloadJoin⟩
    imodintro
    iexists r
    iframe Hpool
    isplitl [HheaderLoan HpayloadLoan]
    · inext
      iapply (split_sum_copy_cells types tid l r).mpr
      iexists tag
      isimp only [found]
      iframe HheaderLoan HpayloadLoan
    · iintro Hpool Hloan
      icases rejoin_sum_loan types tid l tag ty found r dh $$ [$Hkept $Hloan] with ⟨HheaderLoan, HpayloadLoan⟩
      ihave Hpool := HpoolClose $$ Hpool
      ihave HpayloadLoan := HpayloadJoin $$ HpayloadLoan
      imod HpayloadClose $$ Hpool HpayloadLoan with ⟨Hpool, HpayloadTok⟩
      imod HheaderClose $$ HheaderLoan with HheaderTok
      imodintro
      iframe Hpool
      iapply halves.mpr
      iframe HheaderTok HpayloadTok

theorem read_shr (E : ExternalCtx) (L : LocalCtx) (κ : Lft) (ty : PackedType GF)
    (copy : PackedCopy ty) (alive : LocalLifetimeAlive (GF := GF) E L κ) :
    ⊢ typedRead E L (sharedRef κ ty).own ty.own (sharedRef κ ty).own := by
  have ref : (sharedRef κ ty).own = shrOwnership (ty.shared κ) := rfl
  isimp only [ref]
  iunfold typedRead
  iintro !> %v %tid %F %qL %mask #HLft #HE Hpool HL Href
  cases v
  case' lit lit => cases lit
  case lit.loc l =>
    have hLft : ↑lftN ⊆ F := LawfulSet.subset_trans LawfulSet.union_subset_left mask
    have hRust : ↑lrustN ⊆ F := LawfulSet.subset_trans LawfulSet.union_subset_right mask
    have hShr : ↑shrN ⊆ F := nclose_subseteq' "shr" hRust
    have hAccess : ↑lftN ∪ ↑shrN ⊆ F := fun i hi =>
      (LawfulSet.mem_union.mp hi).elim (hLft i) (hShr i)
    have hPool : shrLocsE l (ty.size + 1) ⊆ F := by
      intro p hp
      obtain ⟨i, _, cell⟩ := (mem_shr_locs l (ty.size + 1) p).mp hp
      exact hShr p (nclose_subseteq shrN _ p cell)
    imod alive F qL hLft $$ HE HL with ⟨%q, Htok, Hrecover⟩
    iunfold shrOwnership at Href
    ihave #Href := Href
    imod copy.copy_shr_acc κ tid l q F F hAccess hPool $$ HLft Href Hpool Htok with
      ⟨%r, Hpool, Hloan, Hclose⟩
    iunfold copyCellsAt at Hloan
    icases Hloan with ⟨%vs, Hcells, Hown⟩
    letI := copy.own_copy tid vs
    ihave #Hown := Hown
    imod Hcells with Hcells
    imodintro
    iexists l, vs, r
    iframe Hcells Hown
    isplitl []
    · ipureintro
      rfl
    iintro Hcells
    imod Hclose $$ Hpool [Hcells] with ⟨Hpool, Htok⟩
    · inext
      iunfold copyCellsAt
      iexists vs
      iframe Hcells Hown
    imod Hrecover $$ Htok with HL
    imodintro
    iunfold shrOwnership
    iframe Hpool HL Href
  all_goals
    iunfold shrOwnership at Href
    icases Href with ⟨⟩

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed
