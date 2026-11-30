module

public import Silmaril.Semantics.Rust.RustBelt.Lifetime.Defs

import Silmaril.Semantics.Rust.RustBelt.Lifetime.Thms
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Accessors
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Tokens

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime

open Silmaril.Semantics.Rust.RustBelt.Lifetime
open Iris Iris.Std Iris.Algebra Auth Iris.ORA Iris.BI
open LawfulPartialMap

variable {GF : BundledGFunctors} [ElemG GF (constOF (Auth AtomicMap))]
  [ElemG GF (constOF (Auth IntersectionGhostMap))] [ElemG GF (constOF (Auth BorrowGhostMap))]

local bi (IProp GF)

private abbrev storedFragment (n : IntersectionNames) (i : SliceName) (r : Qp) : IProp GF :=
  own_borrow n (◯ (PartialMap.singleton i (borrow_ghost_state r .stored) : BorrowGhostMap))

omit [ElemG GF (constOF (Auth AtomicMap))] [ElemG GF (constOF (Auth IntersectionGhostMap))] in
private theorem stored_lookup (n : IntersectionNames) (B : BorrowMap) (i : SliceName) (r : Qp) :
    ⊢ own_borrow (GF := GF) n (● to_borrow_map B) -∗ storedFragment n i r -∗
      ⌜get? B i = some .stored⌝ := by
  iintro HB Hi
  icases iOwn_cmraValid_op $$ [$HB $Hi] with %valid
  obtain ⟨entry, found, inc⟩ := Heap.singleton_inc_iff.mp (auth_both_valid_discrete.mp valid).1
  rw [to_borrow_map, get?_map] at found
  obtain ⟨state, slot, rfl⟩ := Option.map_eq_some_iff.mp found
  have agree : (DiscreteO.mk BorrowState.stored) = DiscreteO.mk state := by
    rcases Option.some_inc_some_iff.mp inc with eq | inc
    · exact Agree.toAgree_inj (congrArg Prod.snd eq)
    · exact Agree.toAgree_included.mp (Prod.inc_def.mp inc).2
  ipureintro
  have same : .stored = state := congrArg DiscreteO.car agree
  exact slot.trans (congrArg some same.symm)

omit [ElemG GF (constOF (Auth AtomicMap))] in
theorem indexed_stored_fractional (γ : GName) (κ : Lft) (i : SliceName) (r s : Qp) :
    indexed_borrow_own (GF := GF) γ κ i (r + s) .stored ⊣⊢
      indexed_borrow_own γ κ i r .stored ∗ indexed_borrow_own γ κ i s .stored := by
  have split (n : IntersectionNames) :
      storedFragment (GF := GF) n i (r + s) ⊣⊢ storedFragment n i r ∗ storedFragment n i s := by
    have shape : borrow_ghost_state (r + s) .stored =
        borrow_ghost_state r .stored • borrow_ghost_state s .stored := by
      refine Prod.ext rfl ?_
      exact (pcore_op_left (x := toAgree (DiscreteO.mk BorrowState.stored)) rfl).symm
    unfold storedFragment
    rw [← iOwn_op.to_eq, ← frag_op, Heap.singleton_op_singleton, shape]
    exact .rfl
  simp only [indexed_borrow_own]
  constructor
  · iintro ⟨%n, #Hn, Hidx⟩
    icases (split n).mp $$ Hidx with ⟨H1, H2⟩
    isplitl [H1]
    · iexists n
      iframe H1 Hn
    · iexists n
      iframe H2 Hn
  · iintro ⟨⟨%n, #Hn, H1⟩, ⟨%m, #Hm, H2⟩⟩
    icases intersection_registered_agree γ κ n m $$ Hn Hm with %eq
    subst m
    iexists n
    iframe Hn
    iapply (split n).mpr
    iframe H1 H2

omit [ElemG GF (constOF (Auth AtomicMap))] in
theorem indexed_stored_timeless (γ : GName) (κ : Lft) (i : SliceName) (r : Qp) :
    Timeless (indexed_borrow_own (GF := GF) γ κ i r .stored) := by
  letI (n : IntersectionNames) : Timeless (intersection_registered (GF := GF) γ κ n) := by
    unfold intersection_registered
    infer_instance
  letI (n : IntersectionNames) : Timeless (storedFragment (GF := GF) n i r) := by
    unfold storedFragment own_borrow
    infer_instance
  unfold indexed_borrow_own
  infer_instance

variable [ElemG GF (constOF (Auth Nat))] [ElemG GF (constOF (Auth InheritanceGhost))]
  [BoxG GF] {hlc : HasLC} [InvGS_gen hlc GF]

theorem idx_bor_atomic_acc (γa γ : GName) (κ backing : Lft) (i : SliceName) (P : IProp GF)
    (r : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ idx_bor γa κ backing i P -∗
      indexed_borrow_own γ backing i r .stored ={E,E \ ↑lftN}=∗
        (▷ P ∗ (▷ P ={E \ ↑lftN,E}=∗ indexed_borrow_own γ backing i r .stored)) ∨
        (lft_dead γa κ ∗ |={E \ ↑lftN,E}=> indexed_borrow_own γ backing i r .stored) := by
  iunfold idx_bor
  iintro #Hctx ⟨#Hincl, %Pstored, #Heq, #Hslice⟩ Hidx
  iunfold indexed_borrow_own at Hidx
  icases Hidx with ⟨%n, #Hn, Hidx⟩
  have hBor : (↑borN : CoPset) ⊆ E \ ↑mgmtN := by
    intro a ha
    exact LawfulSet.mem_diff.mpr ⟨nclose_subseteq' "bor" hE a ha,
      fun hm => ndot_ne_disjoint lftN (show "bor" ≠ "mgmt" by decide) a ⟨ha, hm⟩⟩
  have hMask : E \ (↑lftN : CoPset) ⊆ E \ ↑mgmtN :=
    LawfulSet.diff_subset_diff_right (nclose_subseteq' "mgmt" LawfulSet.subset_refl)
  imod registered_entry_acc γa γ backing n E (nclose_subseteq' "mgmt" hE) $$ Hctx Hn with
    ⟨%A, HA, Hentry, Hclose⟩
  isimp only [recursive_lifetime_entry, recursive_entry_alive_unfold,
    recursive_entry_alive_body, entry_borrow_alive] at Hentry
  icases Hentry with
    (⟨⟨%B, %Pb, %Pi, %count, ⟨>HB, Hbox, Haccount⟩, Hcount, Hshift, Hinh⟩, >%live⟩ |
      ⟨Hentry, >%deadPhase⟩)
  · ihave %stored := stored_lookup n B i r $$ HB Hidx
    let flags : SliceMap Bool := Iris.Std.PartialMap.map borrow_filled B
    have filled : get? flags i = some true := by
      change get? (Iris.Std.PartialMap.map (M := SliceMap) borrow_filled B) i = some true
      rw [get?_map, stored]
      rfl
    have emptySlice := slice_empty (q := true) (P := Pb) (Q := Pstored) (N := borN) hBor filled
    dsimp [BIBase.laterN, Bool.toNat, Nat.repeat] at emptySlice
    imod emptySlice $$ [$Hslice $Hbox] with ⟨HP, Hbox⟩
    ihave HP := translate_payload P Pstored $$ Heq HP
    imod fupd_mask_subseteq hMask with Hmask
    imodintro
    ileft
    iframe HP
    iintro HP
    ihave HPstored : ▷ Pstored $$ [HP]
    · inext
      icases intuitionistically_elim $$ Heq with ⟨_, #Hback⟩
      iapply Hback $$ HP
    imod Hmask with _
    have empty : get? (insert flags i false) i = some false := get?_insert_eq rfl
    have fillSlice := slice_fill (q := true) (P := Pb) (Q := Pstored) (N := borN) hBor empty
    dsimp [BIBase.laterN, Bool.toNat, Nat.repeat] at fillSlice
    imod fillSlice $$ [$Hslice $HPstored $Hbox] with Hbox
    have sameFlags : insert (insert flags i false) i true = flags := by
      apply equiv_iff_eq.mp
      intro j
      by_cases same : j = i
      · subst j
        rw [get?_insert_eq rfl, filled]
      · simp only [get?_insert_ne (Ne.symm same)]
    isimp only [sameFlags] at Hbox
    imod Hclose $$ HA [HB Hbox Haccount Hcount Hshift Hinh] with _
    · rw [recursive_lifetime_entry, recursive_entry_alive_unfold]
      inext
      ileft
      iframe %live
      unfold recursive_entry_alive_body
      iexists B, Pb, Pi, count
      iunfold entry_borrow_alive
      iframe HB Hbox Haccount Hcount Hshift Hinh
    imodintro
    iunfold indexed_borrow_own
    iexists n
    iframe Hn Hidx
  · imod lft_dead_in_tok γa A backing deadPhase $$ HA with ⟨HA, Hd⟩
    imod Hclose $$ HA [Hentry] with _
    · unfold recursive_lifetime_entry
      inext
      iright
      iframe Hentry %deadPhase
    imod lft_incl_dead γa κ backing E hE $$ Hincl Hd with Hd
    imod fupd_mask_subseteq (LawfulSet.diff_subset_left (s₁ := E) (s₂ := ↑lftN)) with Hmask
    imodintro
    iright
    iframe Hd
    imod Hmask with _
    imodintro
    iunfold indexed_borrow_own
    iexists n
    iframe Hn Hidx

theorem raw_idx_bor_atomic_acc_tok (γa γ : GName) (κ : Lft) (i : SliceName) (P : IProp GF)
    (r q : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ slice borN i P -∗
      indexed_borrow_own γ κ i r .stored -∗ lft_tok γa q κ ={E,E \ ↑lftN}=∗
        ▷ P ∗ (▷ P ={E \ ↑lftN,E}=∗
          indexed_borrow_own γ κ i r .stored ∗ lft_tok γa q κ) := by
  iintro Hctx #Hslice Hidx Htok
  imod idx_bor_atomic_acc γa γ κ κ i P r E hE $$ Hctx [] Hidx with
    (⟨HP, Hclose⟩ | ⟨Hd, _⟩)
  · unfold idx_bor
    isplitl []
    · iapply lft_incl_refl (GF := GF) γa κ
    · iexists P
      iframe Hslice
      inext
      imodintro
      exact iff_refl_alias
  · imodintro
    iframe HP
    iintro HP
    imod Hclose $$ HP with Hidx
    imodintro
    iframe Hidx Htok
  · iexfalso
    iapply lft_tok_dead γa q κ $$ Htok Hd

end Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime
