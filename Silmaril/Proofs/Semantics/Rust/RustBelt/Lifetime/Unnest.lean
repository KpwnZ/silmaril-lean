module

public import Silmaril.Semantics.Rust.RustBelt.Lifetime.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Accessors
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.BorrowCreation
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Entries
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.OrderedDeath
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Reborrow
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.RecursiveEntries
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Registry

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime

open Silmaril.Semantics.Rust.RustBelt.Lifetime
open Iris Iris.Std Iris.Algebra Auth Iris.ORA Iris.BI Iris.ProofMode
open LawfulPartialMap BigSepM

variable {GF : BundledGFunctors}
  [ElemG GF (constOF (Auth AtomicMap))]
  [ElemG GF (constOF (Auth IntersectionGhostMap))]
  [ElemG GF (constOF (Auth BorrowGhostMap))]
  [ElemG GF (constOF (Auth Nat))]
  [ElemG GF (constOF (Auth InheritanceGhost))]
  [BoxG GF] {hlc : HasLC} [InvGS_gen hlc GF]

local bi (IProp GF)

attribute [local instance] intersection_registered_persistent recursive_lifetime_ctx_persistent

private local instance (γ : GName) (I : IntersectionMap) :
    Timeless (own_intersections (GF := GF) γ I) := by
  unfold own_intersections
  infer_instance

omit [ElemG GF (constOF (Auth AtomicMap))] [ElemG GF (constOF (Auth Nat))]
  [ElemG GF (constOF (Auth InheritanceGhost))] [BoxG GF] in
theorem indexed_borrow_own_timeless (γ : GName) (κ : Lft) (i : SliceName) (s : BorrowState) :
    Timeless (indexed_borrow_own (GF := GF) γ κ i 1 s) := by
  letI (n : IntersectionNames) : Timeless (intersection_registered (GF := GF) γ κ n) := by
    unfold intersection_registered
    infer_instance
  letI (n : IntersectionNames) : Timeless (own_borrow (GF := GF) n
      (◯ (PartialMap.singleton i (borrow_ghost_state 1 s) : BorrowGhostMap))) := by
    unfold own_borrow
    infer_instance
  unfold indexed_borrow_own
  infer_instance

attribute [local instance] indexed_borrow_own_timeless

abbrev full_fragment (n : IntersectionNames) (i : SliceName) (s : BorrowState) : IProp GF :=
  own_borrow n (◯ (PartialMap.singleton i (borrow_ghost_state 1 s) : BorrowGhostMap))

private theorem open_predecessor (γa γ : GName) (κ target : Lft) (n : IntersectionNames)
    (i : SliceName) (P : IProp GF) (E : CoPset) (hE : ↑borN ⊆ E) (hstrict : lft_strict κ target) :
    ⊢ intersection_registered γ κ n -∗ ▷ recursive_entry_alive γa γ κ n -∗
      full_fragment n i .stored -∗ slice borN i P -∗ count_ticket γ target 1 ={E}=∗
      ▷ recursive_entry_alive γa γ κ n ∗ indexed_borrow_own γ κ i 1 (.reborrowed target) ∗ ▷ P := by
  rw [recursive_entry_alive_unfold]
  unfold recursive_entry_alive_body entry_borrow_alive
  iintro #Hn ⟨%B, %Pb, %Pi, %count, ⟨>HB, Hbox, Haccount⟩, HC, Hshift, Hinh⟩
    Hi #Hs Hticket
  icases borrow_state_lookup n B i .stored $$ HB Hi with %hs
  have hf : get? (Iris.Std.PartialMap.map (M := SliceMap) borrow_filled B) i = some true := by
    rw [get?_map, hs]
    rfl
  have hempty := slice_empty (q := true) (N := borN) (P := Pb) (Q := P) hE hf
  dsimp [BIBase.laterN, Bool.toNat, Nat.repeat] at hempty
  imod hempty $$ [$Hs $Hbox] with ⟨HP, Hbox⟩
  imod borrow_state_update_at n B i .stored (.reborrowed target) hs $$ HB Hi with ⟨HB, Hi⟩
  icases (later_mono (bigSepM_delete hs).mp).trans later_sep.mp $$ Haccount with ⟨_, Haccount⟩
  imodintro
  iframe HP
  isplitr [Hi]
  · inext
    iexists (insert B i (.reborrowed target)), Pb, Pi, count
    simp only [map_insert, borrow_filled, bigSepM_insert_delete.to_eq, borrow_accounting]
    iframe HB Hbox Haccount HC Hshift Hinh Hticket %hstrict
  · unfold indexed_borrow_own
    iexists n
    iframe Hn Hi

/-- Move the delayed payload to the successor. The recursive death shift gets
the full predecessor fragment and the one-count ticket from restoration. -/
theorem raw_bor_unnest (γa γ : GName) (κ target : Lft) (m n : IntersectionNames)
    (B : BorrowMap) (i : SliceName) (P Pb Pi : IProp GF) (count : Nat)
    (E : CoPset) (hE : ↑borN ⊆ E) (hstrict : lft_strict κ target) :
    ⊢ intersection_registered γ κ m -∗ intersection_registered γ target n -∗
      ▷ recursive_entry_alive γa γ κ m -∗ full_fragment m i .stored -∗ slice borN i P -∗
      ▷ entry_borrow_alive γa γ target n B Pb -∗ ▷ own_count n (● count) -∗
      ▷ recursive_death_shift γa γ target n (fun k _ => recursive_entry_alive γa γ k)
        iprop(indexed_borrow_own γ κ i 1 .stored ∗ Pb) Pi count -∗
      ▷ entry_inheritance n false Pi ={E}=∗
      ▷ recursive_entry_alive γa γ κ m ∗ ▷ recursive_entry_alive γa γ target n ∗ raw_bor γ target P := by
  iintro #Hm #Hn Hsmall Hi #Hs Hbig HC Hshift Hinh
  icases HC with >HC
  imod count_ticket_issue γ target n count $$ Hn HC with ⟨HC, Hticket⟩
  imod open_predecessor γa γ κ target m i P E hE hstrict $$ Hm Hsmall Hi Hs Hticket with
    ⟨Hsmall, Hi, HP⟩
  iunfold entry_borrow_alive at Hbig
  icases Hbig with ⟨>HB, Hbox, Haccount⟩
  have hadd := slice_insert_full (q := true) (N := borN) (P := Pb) (Q := P)
    (f := Iris.Std.PartialMap.map (M := SliceMap) borrow_filled B) hE
  dsimp [BIBase.laterN, Bool.toNat, Nat.repeat] at hadd
  imod hadd $$ [$HP $Hbox] with ⟨%j, %fresh, #Hnew, Hbox⟩
  rw [get?_map, Option.map_eq_none_iff] at fresh
  imod allocate_stored_slice γ target n B j P fresh $$ Hn Hnew HB with ⟨HB, Hraw⟩
  imodintro
  iframe Hsmall Hraw
  rw [recursive_entry_alive_unfold]
  unfold recursive_entry_alive_body entry_borrow_alive
  inext
  iexists (insert B j .stored), iprop(P ∗ Pb), Pi, count + 1
  simp only [map_insert, borrow_filled, (bigSepM_insert fresh).to_eq, borrow_accounting]
  iframe HB Hbox Haccount HC Hinh
  iapply recursive_death_shift_reborrow γa γ κ target n i P Pb Pi count hstrict $$ Hn Hi Hs Hshift

omit [ElemG GF (constOF (Auth AtomicMap))] [ElemG GF (constOF (Auth IntersectionGhostMap))]
  [ElemG GF (constOF (Auth Nat))] [ElemG GF (constOF (Auth InheritanceGhost))] [BoxG GF] in
private theorem delete_stored_fragment (n : IntersectionNames) (B : BorrowMap) (j : SliceName) :
    ⊢ own_borrow (GF := GF) n (● to_borrow_map B) -∗ full_fragment n j .stored ==∗
      own_borrow n (● to_borrow_map (delete B j)) := by
  iintro HB Hj
  letI : Exclusive (borrow_ghost_state 1 .stored) := by
    unfold borrow_ghost_state
    infer_instance
  have h := auth_update_dealloc
    (Heap.delete_singleton_local_update (m := to_borrow_map B) (i := j) (borrow_ghost_state 1 .stored))
  have heq : to_borrow_map (delete B j) = delete (to_borrow_map B) j := by
    simp only [to_borrow_map, map_delete]
  rw [heq]
  iapply iOwn_update_op h $$ [$HB $Hj]

omit [ElemG GF (constOF (Auth InheritanceGhost))] in
private theorem remove_index (γa γ : GName) (κ target : Lft) (n : IntersectionNames)
    (B : BorrowMap) (i j : SliceName) (Pstored Pb : IProp GF) (E : CoPset) (hE : ↑borN ⊆ E) :
    ⊢ ▷ entry_borrow_alive γa γ target n B Pb -∗ full_fragment n j .stored -∗ slice borN j Pstored -∗
      ▷ □ (Pstored ↔ indexed_borrow_own γ κ i 1 .stored) ={E}=∗
      ∃ rest : IProp GF, ▷ ▷ (Pb ≡ iprop(Pstored ∗ rest)) ∗
        ▷ entry_borrow_alive γa γ target n (delete B j) rest ∗ indexed_borrow_own γ κ i 1 .stored := by
  unfold entry_borrow_alive
  iintro ⟨>HB, Hbox, Haccount⟩ Hj #Hs #Heq
  icases borrow_state_lookup n B j .stored $$ HB Hj with %hs
  have hf : get? (Iris.Std.PartialMap.map (M := SliceMap) borrow_filled B) j = some true := by
    rw [get?_map, hs]
    rfl
  have hdelete := slice_delete_full (q := true) (N := borN) (P := Pb) (Q := Pstored) hE hf
  dsimp [BIBase.laterN, Bool.toNat, Nat.repeat] at hdelete
  imod hdelete $$ [$Hs $Hbox] with ⟨%rest, Hidx, #HeqBox, Hbox⟩
  ihave Hidx := translate_payload (indexed_borrow_own γ κ i 1 .stored) Pstored $$ Heq Hidx
  imod Hidx with Hidx
  imod delete_stored_fragment n B j $$ HB Hj with HB
  icases (later_mono (bigSepM_delete hs).mp).trans later_sep.mp $$ Haccount with ⟨_, Haccount⟩
  imodintro
  iexists rest
  iframe HeqBox Hidx
  rw [map_delete]
  inext
  iframe HB Hbox Haccount

private theorem shift_from_index (γa γ : GName) (κ target : Lft) (n : IntersectionNames)
    (i : SliceName) (Pstored Pb rest Pi : IProp GF) (count : Nat) :
    ⊢ ▷ (Pb ≡ iprop(Pstored ∗ rest)) -∗ □ (Pstored ↔ indexed_borrow_own γ κ i 1 .stored) -∗
      recursive_death_shift γa γ target n (fun k _ => recursive_entry_alive γa γ k) Pb Pi count -∗
      recursive_death_shift γa γ target n (fun k _ => recursive_entry_alive γa γ k)
        iprop(indexed_borrow_own γ κ i 1 .stored ∗ rest) Pi count := by
  unfold recursive_death_shift
  iintro #Heq #Hiff Hshift %I HI Hlive HB HP Hd
  iapply Hshift $$ %I HI Hlive HB [HP] Hd
  inext
  irewrite [Heq]
  · exact ⟨fun _ _ _ H => H⟩
  icases Hiff with ⟨_, #Hfrom⟩
  icases HP with ⟨Hidx, Hrest⟩
  iframe Hrest
  iapply Hfrom $$ Hidx

private theorem registered_pair (γa γ : GName) (A : AtomicMapF Bool) (I : IntersectionMap)
    (κ target : Lft) (m n : IntersectionNames)
    (hsmall : get? I κ = some m) (hbig : get? I target = some n) (hne : κ ≠ target) :
    ▷ intersection_entries (recursive_lifetime_entry (GF := GF) γa γ A) I ⊣⊢
      ▷ recursive_lifetime_entry γa γ A κ m ∗ ▷ recursive_lifetime_entry γa γ A target n ∗
      ▷ intersection_entries (recursive_lifetime_entry γa γ A) (delete (delete I target) κ) := by
  unfold intersection_entries
  have hsmall' : get? (delete I target) κ = some m := (get?_delete_ne (Ne.symm hne)).trans hsmall
  rw [(bigSepM_delete hbig).to_eq, (bigSepM_delete hsmall').to_eq]
  constructor
  · iintro ⟨Hbig, Hsmall, Hrest⟩
    iframe Hsmall Hbig Hrest
  · iintro ⟨Hsmall, Hbig, Hrest⟩
    inext
    iframe Hsmall Hbig Hrest

theorem raw_idx_bor_unnest (γa γ : GName) (κ target : Lft) (i : SliceName) (P : IProp GF)
    (E : CoPset) (hE : ↑lftN ⊆ E) (hstrict : lft_strict κ target) :
    ⊢ recursive_lifetime_ctx γa γ -∗ slice borN i P -∗
      raw_bor γ target (indexed_borrow_own γ κ i 1 .stored) ={E}=∗ raw_bor γ target P := by
  iintro #Hctx #Hs Hraw
  iunfold raw_bor at Hraw
  icases Hraw with ⟨%j, Hj, %Pstored, #Heq, #HnestedSlice⟩
  iunfold indexed_borrow_own at Hj
  icases Hj with ⟨%n, #Hn, Hj⟩
  iunfold recursive_lifetime_ctx at Hctx
  imod inv_acc (N := mgmtN) (nclose_subseteq' "mgmt" hE) $$ Hctx with
    ⟨⟨%A, %I, >HA, >HI, Hentries⟩, Hclose⟩
  icases intersection_lookup γ I target n $$ HI Hn with %found
  iunfold intersection_entries at Hentries
  icases (later_mono (bigSepM_delete found).mp).trans later_sep.mp $$ Hentries with ⟨Htarget, Hrest⟩
  iunfold recursive_lifetime_entry at Htarget
  icases Htarget with (⟨Hlive, >%hlive⟩ | ⟨Hdead, >%hdead⟩)
  · ieval (rewrite [recursive_entry_alive_unfold]) at Hlive
    iunfold recursive_entry_alive_body at Hlive
    icases Hlive with ⟨%B, %Pb, %Pi, %count, Hborrow, HC, Hshift, Hinh⟩
    have hbor := mask_under_management hE "bor" (by decide)
    imod remove_index γa γ κ target n B i j Pstored Pb _ hbor $$ Hborrow Hj HnestedSlice Heq with
      ⟨%rest, #HBoxEq, Hborrow, Hi⟩
    iunfold indexed_borrow_own at Hi
    icases Hi with ⟨%m, #Hm, Hi⟩
    icases intersection_lookup γ I κ m $$ HI Hm with %hsmall
    have hsmall' : get? (delete I target) κ = some m :=
      (get?_delete_ne (Ne.symm hstrict.2)).trans hsmall
    icases (later_mono (bigSepM_delete hsmall').mp).trans later_sep.mp $$ Hrest with
      ⟨Hsmall, Hrest⟩
    iunfold recursive_lifetime_entry at Hsmall
    icases Hsmall with (⟨Hsmall, >%hsmallLive⟩ | ⟨_, >%hsmallDead⟩)
    · imod raw_bor_unnest γa γ κ target m n (delete B j) i P rest Pi count _ hbor hstrict $$
        Hm Hn Hsmall Hi Hs Hborrow HC [Hshift] Hinh with ⟨Hsmall, Htarget, Hraw⟩
      · inext
        iapply shift_from_index γa γ κ target n i Pstored Pb rest Pi count $$ HBoxEq Heq Hshift
      imod Hclose $$ [HA HI Htarget Hsmall Hrest] with _
      · ihave Hentries : ▷ intersection_entries (recursive_lifetime_entry γa γ A) I $$
          [Hsmall Htarget Hrest]
        · iapply (registered_pair γa γ A I κ target m n hsmall found hstrict.2).mpr
          unfold intersection_entries
          iframe Hrest
          isplitl [Hsmall]
          · unfold recursive_lifetime_entry
            inext
            ileft
            iframe Hsmall %hsmallLive
          · unfold recursive_lifetime_entry
            inext
            ileft
            iframe Htarget %hlive
        iexists A, I
        iframe Hentries
        inext
        iframe HA HI
      imodintro
      iexact Hraw
    · obtain ⟨a, ha, hd⟩ := hsmallDead
      have hmem : a ∈ target := Iris.Std.mem_iff_multiplicity_pos.mpr
        (Nat.lt_of_lt_of_le (Iris.Std.mem_iff_multiplicity_pos.mp ha) (Iris.Std.subset_iff.mp hstrict.1 a))
      rw [hlive a hmem] at hd
      cases hd
  · iunfold entry_dead at Hdead
    icases Hdead with ⟨%Pi, Hborrow, HC, Hinh⟩
    imod raw_bor_fake γ target n P _ $$ Hn Hborrow with ⟨Hborrow, Hraw⟩
    imod Hclose $$ [HA HI Hborrow HC Hinh Hrest] with _
    · iexists A, I
      unfold intersection_entries
      rw [(bigSepM_delete found).to_eq]
      iframe Hrest
      inext
      iframe HA HI
      unfold recursive_lifetime_entry entry_dead
      iright
      iframe %hdead
      iexists Pi
      iframe Hborrow HC Hinh
    imodintro
    iexact Hraw

end Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime
