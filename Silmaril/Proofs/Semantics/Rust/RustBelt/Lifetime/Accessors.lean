module

public import Silmaril.Semantics.Rust.RustBelt.Lifetime.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.OrderedDeath
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Reborrow
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.RecursiveEntries
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Registry
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Tokens

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime

open Silmaril.Semantics.Rust.RustBelt.Lifetime
open Iris Iris.Std Iris.Algebra Auth Iris.ORA Iris.BI Iris.ProofMode
open LawfulPartialMap BigSepM

variable {GF : BundledGFunctors} [ElemG GF (constOF (Auth AtomicMap))]
  {hlc : HasLC} [InvGS_gen hlc GF]

local bi (IProp GF)

theorem lft_incl_persistent (γa : GName) (κ κ' : Lft) :
    Persistent (lft_incl (GF := GF) γa κ κ') := by
  unfold lft_incl
  infer_instance

theorem lft_incl_refl (γa : GName) (κ : Lft) : ⊢ lft_incl (GF := GF) γa κ κ := by
  unfold lft_incl
  iintro !>
  isplitl []
  · iintro %q Htok
    imodintro
    iexists q
    iframe Htok
    iintro Htok
    imodintro
    iexact Htok
  · iintro Hd
    imodintro
    iexact Hd

theorem lft_incl_acc (γa : GName) (κ κ' : Lft) (q : Qp) (E : CoPset)
    (hE : ↑lftN ⊆ E) :
    ⊢ lft_incl γa κ κ' -∗ lft_tok γa q κ ={E}=∗ ∃ q' : Qp,
      lft_tok γa q' κ' ∗ (lft_tok γa q' κ' ={E}=∗ lft_tok γa q κ) := by
  unfold lft_incl
  iintro ⟨#Hacc, _⟩ Htok
  imod fupd_mask_mono hE $$ (Hacc $$ %q Htok) with ⟨%q', Htok, Hclose⟩
  imodintro
  iexists q'
  iframe Htok
  iintro Htok
  iapply fupd_mask_mono hE $$ (Hclose $$ Htok)

theorem lft_incl_dead (γa : GName) (κ κ' : Lft) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lft_incl γa κ κ' -∗ lft_dead γa κ' ={E}=∗ lft_dead γa κ := by
  unfold lft_incl
  iintro ⟨_, #Hdead⟩ Hd
  iapply fupd_mask_mono hE $$ (Hdead $$ Hd)

attribute [local instance] lft_incl_persistent

theorem lft_incl_trans (γa : GName) (κ κ' κ'' : Lft) :
    ⊢ lft_incl (GF := GF) γa κ κ' -∗ lft_incl γa κ' κ'' -∗ lft_incl γa κ κ'' := by
  iintro #Hincl #Hincl'
  iunfold lft_incl
  iintro !>
  isplitl []
  · iintro %q Htok
    imod lft_incl_acc γa κ κ' q _ LawfulSet.subset_refl $$ Hincl Htok with ⟨%q', Htok, Hrecover⟩
    imod lft_incl_acc γa κ' κ'' q' _ LawfulSet.subset_refl $$ Hincl' Htok with
      ⟨%q'', Htok, Hrecover'⟩
    imodintro
    iexists q''
    iframe Htok
    iintro Htok
    imod Hrecover' $$ Htok with Htok
    iapply Hrecover $$ Htok
  · iintro Hd
    imod lft_incl_dead γa κ' κ'' _ LawfulSet.subset_refl $$ Hincl' Hd with Hd
    iapply lft_incl_dead γa κ κ' _ LawfulSet.subset_refl $$ Hincl Hd

private theorem token_excludes_dead_phase (γa : GName) (A : AtomicMapF Bool)
    (κ : Lft) (q : Qp) (hd : lft_dead_in A κ) :
    ⊢ own_atomic (GF := GF) γa (● to_atomic_map A) -∗ lft_tok γa q κ -∗ False := by
  obtain ⟨a, ha, hdead⟩ := hd
  unfold lft_tok
  iintro HA Htok
  ihave Hfrag := BigSepMS.bigSepMS_elem_of ha $$ Htok
  icases iOwn_cmraValid_op $$ [$HA $Hfrag] with %hv
  obtain ⟨hinc, _⟩ := auth_both_valid_discrete.mp hv
  obtain ⟨s, hs, hinc⟩ := Heap.singleton_inc_iff.mp hinc
  rw [to_atomic_map, get?_map, hdead] at hs
  have heq : s = dead := by
    simpa [Option.some.injEq] using hs.symm
  subst s
  rcases Option.some_inc_some_iff.mp hinc with heq | hinc
  · cases heq
  · rcases Csum.included.mp hinc with h | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _, _⟩ <;> cases h

variable [ElemG GF (constOF (Auth IntersectionGhostMap))]
  [ElemG GF (constOF (Auth BorrowGhostMap))] [ElemG GF (constOF (Auth Nat))]
  [ElemG GF (constOF (Auth InheritanceGhost))] [BoxG GF]

attribute [local instance] intersection_registered_persistent recursive_lifetime_ctx_persistent
  lft_tok_timeless lft_dead_persistent

private abbrev borrow_fragment (n : IntersectionNames) (i : SliceName) (s : BorrowState) :
    IProp GF :=
  own_borrow n (◯ (PartialMap.singleton i (borrow_ghost_state 1 s) : BorrowGhostMap))

private local instance (γ : GName) (I : IntersectionMap) :
    Timeless (own_intersections (GF := GF) γ I) := by
  unfold own_intersections
  infer_instance

theorem registered_entry_acc (γa γ : GName) (κ : Lft) (n : IntersectionNames)
    (E : CoPset) (hE : ↑mgmtN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ intersection_registered γ κ n
      ={E, E \ ↑mgmtN}=∗ ∃ A : AtomicMapF Bool,
      own_atomic γa (● to_atomic_map A) ∗ ▷ recursive_lifetime_entry γa γ A κ n ∗
      (own_atomic γa (● to_atomic_map A) -∗ ▷ recursive_lifetime_entry γa γ A κ n
        ={E \ ↑mgmtN,E}=∗ True) := by
  iintro Hctx Hn
  iunfold recursive_lifetime_ctx at Hctx
  imod inv_acc hE $$ Hctx with ⟨⟨%A, %I, >HA, >HI, Hentries⟩, Hclose⟩
  icases intersection_lookup γ I κ n $$ HI Hn with %found
  iunfold intersection_entries at Hentries
  icases (later_mono (bigSepM_delete found).mp).trans later_sep.mp $$ Hentries with
    ⟨Hentry, Hrest⟩
  imodintro
  iexists A
  iframe HA Hentry
  iintro HA Hentry
  iapply Hclose
  iexists A, I
  unfold intersection_entries
  rw [(bigSepM_delete found).to_eq]
  iframe Hentry Hrest
  inext
  iframe HA HI

private theorem borrow_mask {E : CoPset} (hE : ↑lftN ⊆ E) :
    (↑borN : CoPset) ⊆ E \ ↑mgmtN := by
  intro p hp
  exact LawfulSet.mem_diff.mpr ⟨nclose_subseteq' "bor" hE p hp,
    fun hm => ndot_ne_disjoint lftN (show "bor" ≠ "mgmt" by decide) p ⟨hp, hm⟩⟩

omit [ElemG GF (constOF (Auth InheritanceGhost))] in
private theorem open_stored (γa γ : GName) (κ : Lft) (n : IntersectionNames)
    (B : BorrowMap) (i : SliceName) (Pb P : IProp GF) (q : Qp)
    (E : CoPset) (hE : ↑borN ⊆ E) :
    ⊢ ▷ entry_borrow_alive γa γ κ n B Pb -∗ slice borN i P -∗
      borrow_fragment n i .stored -∗ lft_tok γa q κ ={E}=∗
      ▷ entry_borrow_alive γa γ κ n (insert B i (.opened q)) Pb ∗
      borrow_fragment n i (.opened q) ∗ ▷ P := by
  unfold entry_borrow_alive
  iintro ⟨>HB, Hbox, Haccount⟩ #Hslice Hi Htok
  icases borrow_state_lookup n B i .stored $$ HB Hi with %hs
  have hflag : get? (Iris.Std.PartialMap.map (M := SliceMap) borrow_filled B) i = some true := by
    rw [get?_map, hs]
    rfl
  imod borrow_state_update_at n B i .stored (.opened q) hs $$ HB Hi with ⟨HB, Hi⟩
  have hempty := slice_empty (q := true) (P := Pb) (Q := P) (N := borN) hE hflag
  dsimp [BIBase.laterN, Bool.toNat, Nat.repeat] at hempty
  imod hempty $$ [$Hslice $Hbox] with ⟨HP, Hbox⟩
  icases (later_mono (bigSepM_delete hs).mp).trans later_sep.mp $$ Haccount with ⟨_, Haccount⟩
  imodintro
  iframe Hi HP
  simp only [map_insert, borrow_filled, bigSepM_insert_delete.to_eq, borrow_accounting]
  inext
  iframe HB Hbox Htok Haccount

private theorem open_registered (γa γ : GName) (κ : Lft) (i : SliceName)
    (P : IProp GF) (q : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ slice borN i P -∗
      indexed_borrow_own γ κ i 1 .stored -∗ lft_tok γa q κ ={E}=∗
      indexed_borrow_own γ κ i 1 (.opened q) ∗ ▷ P := by
  iintro #Hctx #Hslice Hi Htok
  iunfold indexed_borrow_own at Hi
  icases Hi with ⟨%n, #Hn, Hi⟩
  imod registered_entry_acc γa γ κ n E (nclose_subseteq' "mgmt" hE) $$ Hctx Hn with
    ⟨%A, HA, Hentry, Hclose⟩
  ieval (simp only [recursive_lifetime_entry, recursive_entry_alive_unfold,
    recursive_entry_alive_body]) at Hentry
  icases Hentry with (⟨⟨%B, %Pb, %Pi, %count, Hbor, Hcount, Hshift, Hinh⟩, >%hlive⟩ |
    ⟨_, >%hdead⟩)
  · imod open_stored γa γ κ n B i Pb P q _ (borrow_mask hE) $$ Hbor Hslice Hi Htok with
      ⟨Hbor, Hi, HP⟩
    imod Hclose $$ HA [Hbor Hcount Hshift Hinh] with _
    · rw [recursive_lifetime_entry, recursive_entry_alive_unfold]
      inext
      ileft
      iframe %hlive
      unfold recursive_entry_alive_body
      iexists _, Pb, Pi, count
      iframe Hbor Hcount Hshift Hinh
    imodintro
    iframe HP
    unfold indexed_borrow_own
    iexists n
    iframe Hn Hi
  · iexfalso
    iapply token_excludes_dead_phase γa A κ q hdead $$ HA Htok

/-- Compose the replacement's empty-mask obligation with the predecessor under
its original borrow mask. The equality supplied by the box keeps its later. -/
theorem replace_death_payload (γa γ : GName) (κ : Lft) (n : IntersectionNames)
    (P Q Pb rest Pi : IProp GF) (count : Nat) :
    ⊢ ▷ (Pb ≡ iprop(P ∗ rest)) -∗
      recursive_death_shift γa γ κ n (fun k _ => recursive_entry_alive γa γ k) Pb Pi count -∗
      (▷ Q -∗ lft_dead γa κ ={∅}=∗ ▷ P) -∗
      recursive_death_shift γa γ κ n (fun k _ => recursive_entry_alive γa γ k)
        iprop(Q ∗ rest) Pi count := by
  unfold recursive_death_shift
  iintro #Heq Hshift Hreplace %I HI Hlive HB HQrest #Hd
  icases later_sep.mp $$ HQrest with ⟨HQ, Hrest⟩
  imod fupd_mask_mono LawfulSet.empty_subset $$ (Hreplace $$ HQ Hd) with HP
  iapply Hshift $$ %I HI Hlive HB [HP Hrest] Hd
  inext
  irewrite [Heq]
  · exact ⟨fun _ _ _ H => H⟩
  iframe HP Hrest

omit [ElemG GF (constOF (Auth AtomicMap))] [ElemG GF (constOF (Auth IntersectionGhostMap))]
  [ElemG GF (constOF (Auth Nat))] [ElemG GF (constOF (Auth InheritanceGhost))] [BoxG GF] in
private theorem swap_borrow_fragment (n : IntersectionNames) (B : BorrowMap)
    (i j : SliceName) (q : Qp) (fresh : get? (delete B i) j = none) :
    ⊢ own_borrow (GF := GF) n (● to_borrow_map B) -∗ borrow_fragment n i (.opened q) ==∗
      own_borrow n (● to_borrow_map (insert (delete B i) j .stored)) ∗
      borrow_fragment n j .stored := by
  iintro HB Hi
  have hghost : get? (delete (to_borrow_map B) i) j = none := by
    rw [to_borrow_map, ← map_delete, get?_map, fresh]
    rfl
  letI : Exclusive (borrow_ghost_state 1 (.opened q)) := by
    unfold borrow_ghost_state
    infer_instance
  have hupdate : ORA.op (● to_borrow_map B)
      (◯ (PartialMap.singleton i (borrow_ghost_state 1 (.opened q)) : BorrowGhostMap)) ~~>
      ORA.op (● to_borrow_map (insert (delete B i) j .stored))
      (◯ (PartialMap.singleton j (borrow_ghost_state 1 .stored) : BorrowGhostMap)) := by
    apply auth_update
    rw [show to_borrow_map (insert (delete B i) j .stored) =
      insert (delete (to_borrow_map B) i) j (borrow_ghost_state 1 .stored) by
        simp only [to_borrow_map, map_insert, map_delete]]
    exact (Heap.delete_singleton_local_update _).trans
      (Heap.alloc_singleton_local_update hghost (borrow_ghost_state_valid .stored))
  imod iOwn_update_op hupdate $$ [$HB $Hi] with Hboth
  icases iOwn_op $$ Hboth with ⟨HB, Hj⟩
  imodintro
  iframe HB Hj

private theorem close_opened (γa γ : GName) (κ : Lft) (n : IntersectionNames)
    (i : SliceName) (P Q : IProp GF) (q : Qp) (E : CoPset) (hE : ↑borN ⊆ E) :
    ⊢ ▷ recursive_entry_alive γa γ κ n -∗ intersection_registered γ κ n -∗
      slice borN i P -∗ borrow_fragment n i (.opened q) -∗
      ▷ (▷ Q -∗ lft_dead γa κ ={∅}=∗ ▷ P) -∗ ▷ Q ={E}=∗
      ▷ recursive_entry_alive γa γ κ n ∗ raw_bor γ κ Q ∗ lft_tok γa q κ := by
  rw [recursive_entry_alive_unfold]
  unfold recursive_entry_alive_body entry_borrow_alive
  iintro ⟨%B, %Pb, %Pi, %count, ⟨>HB, Hbox, Haccount⟩, Hcount, Hshift, Hinh⟩
    #Hn #Hslice Hi Hreplace HQ
  icases borrow_state_lookup n B i (.opened q) $$ HB Hi with %hs
  have hflag : get? (Iris.Std.PartialMap.map (M := SliceMap) borrow_filled B) i = some false := by
    rw [get?_map, hs]
    rfl
  have hdelete := slice_delete_empty (q := true) (P := Pb) (Q := P) (N := borN) (E := E) hflag
  dsimp [BIBase.laterN, Bool.toNat, Nat.repeat] at hdelete
  imod hdelete $$ [$Hslice Hbox] with ⟨%rest, #Heq, Hbox⟩
  · iexact Hbox
  have hinsert := slice_insert_full (q := true) (P := rest) (Q := Q) (N := borN)
    (f := delete (Iris.Std.PartialMap.map (M := SliceMap) borrow_filled B) i) hE
  dsimp [BIBase.laterN, Bool.toNat, Nat.repeat] at hinsert
  imod hinsert $$ [$HQ $Hbox] with ⟨%j, %hfresh, #Hnew, Hbox⟩
  have fresh : get? (delete B i) j = none := by
    rw [← map_delete, get?_map, Option.map_eq_none_iff] at hfresh
    exact hfresh
  imod swap_borrow_fragment n B i j q fresh $$ HB Hi with ⟨HB, Hj⟩
  icases (later_mono (bigSepM_delete hs).mp).trans later_sep.mp $$ Haccount with ⟨Htok, Haccount⟩
  ieval (simp only [borrow_accounting]) at Htok
  imod Htok with Htok
  imodintro
  iframe Htok
  isplitr [Hj]
  · inext
    iexists (insert (delete B i) j .stored), iprop(Q ∗ rest), Pi, count
    simp only [map_insert, map_delete, borrow_filled, (bigSepM_insert fresh).to_eq,
      borrow_accounting]
    iframe HB Hbox Haccount Hcount Hinh
    iapply replace_death_payload γa γ κ n P Q Pb rest Pi count $$ Heq Hshift Hreplace
  · unfold raw_bor
    iexists j
    isplitl [Hj]
    · unfold indexed_borrow_own
      iexists n
      iframe Hn Hj
    · iexists Q
      iframe Hnew
      inext
      imodintro
      exact iff_refl_alias

omit [ElemG GF (constOF (Auth AtomicMap))] [ElemG GF (constOF (Auth IntersectionGhostMap))]
  [ElemG GF (constOF (Auth BorrowGhostMap))] [ElemG GF (constOF (Auth Nat))]
  [ElemG GF (constOF (Auth InheritanceGhost))] [BoxG GF] in
theorem translate_payload (P P' : IProp GF) :
    ⊢ ▷ □ (P' ↔ P) -∗ ▷ P' -∗ ▷ P := by
  iintro #Heq HP
  inext
  icases intuitionistically_elim $$ Heq with ⟨#Hto, _⟩
  iapply Hto $$ HP

omit [ElemG GF (constOF (Auth IntersectionGhostMap))] [ElemG GF (constOF (Auth BorrowGhostMap))]
  [ElemG GF (constOF (Auth Nat))] [ElemG GF (constOF (Auth InheritanceGhost))] [BoxG GF] in
theorem translate_replacement (γa : GName) (κ : Lft) (P P' Q : IProp GF) :
    ⊢ ▷ □ (P' ↔ P) -∗ ▷ (▷ Q -∗ lft_dead γa κ ={∅}=∗ ▷ P) -∗
      ▷ (▷ Q -∗ lft_dead γa κ ={∅}=∗ ▷ P') := by
  iintro #Heq Hreplace
  inext
  iintro HQ Hd
  imod Hreplace $$ HQ Hd with HP
  imodintro
  inext
  icases intuitionistically_elim $$ Heq with ⟨_, #Hfrom⟩
  iapply Hfrom $$ HP

private theorem close_registered (γa γ : GName) (κ : Lft) (i : SliceName)
    (P Q : IProp GF) (q : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ slice borN i P -∗
      indexed_borrow_own γ κ i 1 (.opened q) -∗
      ▷ (▷ Q -∗ lft_dead γa κ ={∅}=∗ ▷ P) -∗ ▷ Q ={E}=∗
      raw_bor γ κ Q ∗ lft_tok γa q κ := by
  iintro #Hctx #Hslice Hi Hreplace HQ
  iunfold indexed_borrow_own at Hi
  icases Hi with ⟨%n, #Hn, Hi⟩
  imod registered_entry_acc γa γ κ n E (nclose_subseteq' "mgmt" hE) $$ Hctx Hn with
    ⟨%A, HA, Hentry, Hclose⟩
  iunfold recursive_lifetime_entry at Hentry
  icases Hentry with (⟨Hlive, >%hlive⟩ | ⟨Hdead, _⟩)
  · imod close_opened γa γ κ n i P Q q _ (borrow_mask hE) $$
      Hlive Hn Hslice Hi Hreplace HQ with ⟨Hlive, Hraw, Htok⟩
    imod Hclose $$ HA [Hlive] with _
    · unfold recursive_lifetime_entry
      inext
      ileft
      iframe Hlive %hlive
    imodintro
    iframe Hraw Htok
  · ieval (simp only [entry_dead, entry_borrow_dead]) at Hdead
    icases Hdead with ⟨%Pi, ⟨%B, %Pb, >%stored, >HB, _⟩, _, _⟩
    icases borrow_state_lookup n B i (.opened q) $$ HB Hi with %hs
    cases stored i (.opened q) hs

omit [ElemG GF (constOF (Auth InheritanceGhost))] in
private theorem restore_opened_slice (γa γ : GName) (κ : Lft) (n : IntersectionNames)
    (B : BorrowMap) (i : SliceName) (Pb P : IProp GF) (q : Qp) (E : CoPset) (hE : ↑borN ⊆ E) :
    ⊢ ▷ entry_borrow_alive γa γ κ n B Pb -∗ slice borN i P -∗
      borrow_fragment n i (.opened q) -∗ ▷ P ={E}=∗
      ▷ entry_borrow_alive γa γ κ n (insert B i .stored) Pb ∗
      borrow_fragment n i .stored ∗ lft_tok γa q κ := by
  unfold entry_borrow_alive
  iintro ⟨>HB, Hbox, Haccount⟩ #Hslice Hi HP
  icases borrow_state_lookup n B i (.opened q) $$ HB Hi with %hs
  have empty : get? (Iris.Std.PartialMap.map (M := SliceMap) borrow_filled B) i = some false := by
    rw [get?_map, hs]
    rfl
  have fill := slice_fill (q := true) (P := Pb) (Q := P) (N := borN) hE empty
  dsimp [BIBase.laterN, Bool.toNat, Nat.repeat] at fill
  imod fill $$ [$Hslice $HP $Hbox] with Hbox
  imod borrow_state_update_at n B i (.opened q) .stored hs $$ HB Hi with ⟨HB, Hi⟩
  icases (later_mono (bigSepM_delete hs).mp).trans later_sep.mp $$ Haccount with ⟨Htok, Haccount⟩
  ieval (simp only [borrow_accounting]) at Htok
  imod Htok with Htok
  imodintro
  iframe Hi Htok
  simp only [map_insert, borrow_filled, bigSepM_insert_delete.to_eq, borrow_accounting]
  inext
  iframe HB Hbox Haccount

private theorem restore_registered_slice (γa γ : GName) (κ : Lft) (i : SliceName)
    (P : IProp GF) (q : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ slice borN i P -∗
      indexed_borrow_own γ κ i 1 (.opened q) -∗ ▷ P ={E}=∗
      indexed_borrow_own γ κ i 1 .stored ∗ lft_tok γa q κ := by
  iintro #Hctx #Hslice Hi HP
  iunfold indexed_borrow_own at Hi
  icases Hi with ⟨%n, #Hn, Hi⟩
  imod registered_entry_acc γa γ κ n E (nclose_subseteq' "mgmt" hE) $$ Hctx Hn with
    ⟨%A, HA, Hentry, Hclose⟩
  ieval (simp only [recursive_lifetime_entry, recursive_entry_alive_unfold,
    recursive_entry_alive_body]) at Hentry
  icases Hentry with (⟨⟨%B, %Pb, %Pi, %count, Hbor, Hcount, Hshift, Hinh⟩, >%hlive⟩ |
    ⟨Hdead, _⟩)
  · imod restore_opened_slice γa γ κ n B i Pb P q _ (borrow_mask hE) $$
      Hbor Hslice Hi HP with ⟨Hbor, Hi, Htok⟩
    imod Hclose $$ HA [Hbor Hcount Hshift Hinh] with _
    · rw [recursive_lifetime_entry, recursive_entry_alive_unfold]
      inext
      ileft
      iframe %hlive
      unfold recursive_entry_alive_body
      iexists _, Pb, Pi, count
      iframe Hbor Hcount Hshift Hinh
    imodintro
    iframe Htok
    iunfold indexed_borrow_own
    iexists n
    iframe Hn Hi
  · ieval (simp only [entry_dead, entry_borrow_dead]) at Hdead
    icases Hdead with ⟨%Pi, ⟨%B, %Pb, >%stored, >HB, _⟩, _, _⟩
    icases borrow_state_lookup n B i (.opened q) $$ HB Hi with %hs
    cases stored i (.opened q) hs

theorem idx_bor_acc (γa γ : GName) (κ backing : Lft) (i : SliceName)
    (P : IProp GF) (q : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ idx_bor γa κ backing i P -∗
      indexed_borrow_own γ backing i 1 .stored -∗ lft_tok γa q κ ={E}=∗
      ▷ P ∗ (▷ P ={E}=∗ indexed_borrow_own γ backing i 1 .stored ∗ lft_tok γa q κ) := by
  iunfold idx_bor
  iintro #Hctx ⟨#Hincl, %P', #Heq, #Hslice⟩ Hi Htok
  imod lft_incl_acc γa κ backing q E hE $$ Hincl Htok with ⟨%q', Htok, Hrecover⟩
  imod open_registered γa γ backing i P' q' E hE $$ Hctx Hslice Hi Htok with ⟨Hi, HP⟩
  ihave HP := translate_payload P P' $$ Heq HP
  imodintro
  iframe HP
  iintro HP
  ihave Horiginal : ▷ P' $$ [HP]
  · inext
    icases intuitionistically_elim $$ Heq with ⟨_, #Hback⟩
    iapply Hback $$ HP
  imod restore_registered_slice γa γ backing i P' q' E hE $$
    Hctx Hslice Hi Horiginal with ⟨Hi, Htok⟩
  imod Hrecover $$ Htok with Htok
  imodintro
  iframe Hi Htok

theorem bor_acc_strong (γa γ : GName) (κ : Lft) (P : IProp GF) (q : Qp)
    (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ bor γa γ κ P -∗ lft_tok γa q κ ={E}=∗
      ∃ κ' : Lft, lft_incl γa κ κ' ∗ ▷ P ∗
        (∀ Q : IProp GF, ▷ (▷ Q -∗ lft_dead γa κ' ={∅}=∗ ▷ P) -∗
          ▷ Q ={E}=∗ bor γa γ κ' Q ∗ lft_tok γa q κ) := by
  iintro #Hctx Hbor Htok
  iunfold bor, raw_bor at Hbor
  icases Hbor with ⟨%κ', #Hincl, %i, Hi, %P', #Heq, #Hslice⟩
  imod lft_incl_acc γa κ κ' q E hE $$ Hincl Htok with ⟨%q', Htok, Hrecover⟩
  imod open_registered γa γ κ' i P' q' E hE $$ Hctx Hslice Hi Htok with ⟨Hi, HP⟩
  ihave HP := translate_payload P P' $$ Heq HP
  imodintro
  iexists κ'
  iframe Hincl HP
  iintro %Q Hreplace HQ
  ihave Hreplace := translate_replacement γa κ' P P' Q $$ Heq Hreplace
  imod close_registered γa γ κ' i P' Q q' E hE $$ Hctx Hslice Hi Hreplace HQ with
    ⟨Hraw, Htok⟩
  imod Hrecover $$ Htok with Htok
  imodintro
  iframe Htok
  unfold bor
  iexists κ'
  iframe Hraw
  iapply lft_incl_refl (GF := GF) γa κ'

omit [ElemG GF (constOF (Auth Nat))] [ElemG GF (constOF (Auth InheritanceGhost))] in
theorem bor_shorten (γa γ : GName) (κ κ' : Lft) (P : IProp GF) :
    ⊢ lft_incl γa κ κ' -∗ bor γa γ κ' P -∗ bor γa γ κ P := by
  unfold bor
  iintro Hincl ⟨%κ'', Hincl', Hraw⟩
  iexists κ''
  iframe Hraw
  iapply lft_incl_trans γa κ κ' κ'' $$ Hincl Hincl'

theorem bor_acc_cons (γa γ : GName) (κ : Lft) (P : IProp GF) (q : Qp)
    (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ bor γa γ κ P -∗ lft_tok γa q κ ={E}=∗
      ▷ P ∗ (∀ Q : IProp GF, ▷ (▷ Q ={∅}=∗ ▷ P) -∗
        ▷ Q ={E}=∗ bor γa γ κ Q ∗ lft_tok γa q κ) := by
  iintro Hctx Hbor Htok
  imod bor_acc_strong γa γ κ P q E hE $$ Hctx Hbor Htok with ⟨%κ', #Hincl, HP, Hclose⟩
  imodintro
  iframe HP
  iintro %Q Hreplace HQ
  ihave Hreplace : ▷ (▷ Q -∗ lft_dead γa κ' ={∅}=∗ ▷ P) $$ [Hreplace]
  · inext
    iintro HQ _
    iapply Hreplace $$ HQ
  imod Hclose $$ %Q Hreplace HQ with ⟨Hbor, Htok⟩
  imodintro
  iframe Htok
  iapply bor_shorten γa γ κ κ' Q $$ Hincl Hbor

theorem bor_acc (γa γ : GName) (κ : Lft) (P : IProp GF) (q : Qp)
    (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ bor γa γ κ P -∗ lft_tok γa q κ ={E}=∗
      ▷ P ∗ (▷ P ={E}=∗ bor γa γ κ P ∗ lft_tok γa q κ) := by
  iintro Hctx Hbor Htok
  imod bor_acc_cons γa γ κ P q E hE $$ Hctx Hbor Htok with ⟨HP, Hclose⟩
  imodintro
  iframe HP
  iintro HP
  iapply Hclose $$ %P [] HP
  inext
  iintro HP
  imodintro
  iexact HP

theorem bor_persistent_tok (γa γ : GName) (κ : Lft) (P : IProp GF) [Persistent P] (q : Qp)
    (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ bor γa γ κ P -∗ lft_tok γa q κ ={E}=∗
      ▷ P ∗ lft_tok γa q κ := by
  iintro Hctx Hbor Htok
  imod bor_acc γa γ κ P q E hE $$ Hctx Hbor Htok with ⟨#HP, Hclose⟩
  imod Hclose $$ HP with ⟨_, Htok⟩
  imodintro
  iframe HP Htok

end Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime
