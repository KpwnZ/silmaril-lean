module

public import Silmaril.Semantics.Rust.RustBelt.Lifetime.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Accessors
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Inheritance
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.OrderedDeath
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Reborrow
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.RecursiveEntries
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Registration
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Registry

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime

open Silmaril.Semantics.Rust.RustBelt.Lifetime
open Iris Iris.Std Iris.Algebra Auth Iris.ORA Iris.BI Iris.ProofMode
open LawfulPartialMap BigSepM

variable {GF : BundledGFunctors}

local bi (IProp GF)

section Ghost

variable [ElemG GF (constOF (Auth AtomicMap))]

private theorem death_excludes_live_phase (γa : GName) (A : AtomicMapF Bool)
    (κ : Lft) (hlive : lft_alive_in A κ) :
    ⊢ own_atomic (GF := GF) γa (● to_atomic_map A) -∗ lft_dead γa κ -∗ False := by
  unfold lft_dead
  iintro HA ⟨%a, %ha, Hd⟩
  icases iOwn_cmraValid_op $$ [$HA $Hd] with %hv
  obtain ⟨s, hs, hinc⟩ := Heap.singleton_inc_iff.mp (auth_both_valid_discrete.mp hv).1
  rw [to_atomic_map, get?_map, hlive a ha] at hs
  have heq : s = alive 1 := by simpa using hs.symm
  subst s
  rcases Option.some_inc_some_iff.mp hinc with heq | hinc
  · cases heq
  · rcases Csum.included.mp hinc with h | ⟨_, _, h, _, _⟩ | ⟨_, _, _, h, _⟩ <;> cases h

end Ghost

section Slice

variable [ElemG GF (constOF (Auth IntersectionGhostMap))]
  [ElemG GF (constOF (Auth BorrowGhostMap))] [BoxG GF]
  {hlc : HasLC} [InvGS_gen hlc GF]

attribute [local instance] intersection_registered_persistent

private theorem allocate_stored_slice (γ : GName) (κ : Lft) (n : IntersectionNames)
    (B : BorrowMap) (i : SliceName) (P : IProp GF) (fresh : get? B i = none) :
    ⊢ intersection_registered γ κ n -∗ slice borN i P -∗
      own_borrow n (● to_borrow_map B) ==∗
      own_borrow n (● to_borrow_map (insert B i .stored)) ∗ raw_bor γ κ P := by
  iintro #Hn #Hs HB
  imod borrow_state_alloc n B i fresh $$ HB with ⟨HB, Hi⟩
  imodintro
  iframe HB
  unfold raw_bor
  iexists i
  isplitl [Hi]
  · unfold indexed_borrow_own
    iexists n
    iframe Hn Hi
  · iexists P
    iframe Hs
    inext
    imodintro
    exact iff_refl_alias

private theorem raw_bor_fake (γ : GName) (κ : Lft) (n : IntersectionNames)
    (P : IProp GF) (E : CoPset) :
    ⊢ intersection_registered γ κ n -∗ ▷ entry_borrow_dead n ={E}=∗
      ▷ entry_borrow_dead n ∗ raw_bor γ κ P := by
  unfold entry_borrow_dead
  iintro #Hn ⟨%B, %Pb, >%stored, >HB, Hbox⟩
  have h := slice_insert_empty (q := true) (N := borN) (P := Pb)
    (f := Iris.Std.PartialMap.map (M := SliceMap) (fun _ => false) B) E P
  dsimp [BIBase.laterN, Bool.toNat, Nat.repeat] at h
  imod h $$ Hbox with ⟨%i, %fresh, #Hs, Hbox⟩
  rw [get?_map, Option.map_eq_none_iff] at fresh
  imod allocate_stored_slice γ κ n B i P fresh $$ Hn Hs HB with ⟨HB, Hraw⟩
  have allStored (j : SliceName) (s : BorrowState)
      (h : get? (insert B i .stored) j = some s) : s = .stored := by
    by_cases heq : i = j
    · rw [get?_insert_eq heq] at h
      exact (Option.some.inj h).symm
    · exact stored j s ((get?_insert_ne heq).symm.trans h)
  imodintro
  iframe Hraw
  inext
  iexists (insert B i .stored), iprop(P ∗ Pb)
  simp only [map_insert]
  iframe HB Hbox %allStored

end Slice

variable [ElemG GF (constOF (Auth AtomicMap))]
  [ElemG GF (constOF (Auth IntersectionGhostMap))] [ElemG GF (constOF (Auth BorrowGhostMap))]
  [ElemG GF (constOF (Auth Nat))] [ElemG GF (constOF (Auth InheritanceGhost))]
  [BoxG GF] {hlc : HasLC} [InvGS_gen hlc GF]

attribute [local instance] intersection_registered_persistent recursive_lifetime_ctx_persistent

private theorem frame_death_shift (γa γ : GName) (κ : Lft) (n : IntersectionNames)
    (P Pb Pi : IProp GF) (count : Nat) :
    recursive_death_shift γa γ κ n (fun k _ => recursive_entry_alive (GF := GF) γa γ k) Pb Pi count ⊢
      recursive_death_shift γa γ κ n (fun k _ => recursive_entry_alive γa γ k)
        iprop(P ∗ Pb) iprop(P ∗ Pi) count := by
  unfold recursive_death_shift
  iintro Hshift %I HI Hlive HB HP Hd
  icases later_sep.mp $$ HP with ⟨HP, HPb⟩
  imod Hshift $$ %I HI Hlive HB HPb Hd with ⟨HI, Hlive, HB, HPi, Hcount⟩
  imodintro
  iframe HI Hlive HB Hcount
  inext
  iframe HP HPi

private theorem raw_bor_insert_alive (γa γ : GName) (κ : Lft) (n : IntersectionNames)
    (P : IProp GF) (E : CoPset) (hbor : ↑borN ⊆ E) (hinh : ↑inhN ⊆ E) :
    ⊢ intersection_registered γ κ n -∗ ▷ recursive_entry_alive γa γ κ n -∗ ▷ P ={E}=∗
      ▷ recursive_entry_alive γa γ κ n ∗ raw_bor γ κ P ∗
      (∀ Pi : IProp GF, ▷ entry_inheritance n true Pi ={E}=∗
        ∃ rest : IProp GF, ▷ P ∗ ▷ entry_inheritance n true rest) := by
  rw [recursive_entry_alive_unfold]
  unfold recursive_entry_alive_body entry_borrow_alive
  iintro #Hn ⟨%B, %Pb, %Pi, %count, ⟨>HB, Hbox, Haccount⟩, Hcount, Hshift, Hinh⟩ HP
  imod lft_inh_extend n P Pi E hinh $$ Hinh with ⟨Hinh, Htake⟩
  have h := slice_insert_full (q := true) (N := borN) (P := Pb) (Q := P)
    (f := Iris.Std.PartialMap.map (M := SliceMap) borrow_filled B) hbor
  dsimp [BIBase.laterN, Bool.toNat, Nat.repeat] at h
  imod h $$ [$HP $Hbox] with ⟨%i, %fresh, #Hs, Hbox⟩
  rw [get?_map, Option.map_eq_none_iff] at fresh
  imod allocate_stored_slice γ κ n B i P fresh $$ Hn Hs HB with ⟨HB, Hraw⟩
  imodintro
  iframe Hraw Htake
  inext
  iexists (insert B i .stored), iprop(P ∗ Pb), iprop(P ∗ Pi), count
  simp only [map_insert, borrow_filled, (bigSepM_insert fresh).to_eq, borrow_accounting]
  iframe HB Hbox Haccount Hcount Hinh
  iapply frame_death_shift γa γ κ n P Pb Pi count $$ Hshift

private theorem mask_under_management {E : CoPset} (hE : ↑lftN ⊆ E)
    (name : String) (hne : name ≠ "mgmt") :
    (↑(lftN .@ name) : CoPset) ⊆ E \ ↑mgmtN := by
  intro p hp
  exact LawfulSet.mem_diff.mpr ⟨nclose_subseteq' name hE p hp,
    fun hm => ndot_ne_disjoint lftN hne p ⟨hp, hm⟩⟩

private theorem recover_after_death (γa γ : GName) (κ : Lft) (n : IntersectionNames)
    (P : IProp GF) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ intersection_registered γ κ n -∗
      (∀ Pi : IProp GF, ▷ entry_inheritance n true Pi ={E \ ↑mgmtN}=∗
        ∃ rest : IProp GF, ▷ P ∗ ▷ entry_inheritance n true rest) -∗
      lft_dead γa κ ={E}=∗ ▷ P := by
  iintro #Hctx #Hn Htake Hd
  imod registered_entry_acc γa γ κ n E (nclose_subseteq' "mgmt" hE) $$ Hctx Hn with
    ⟨%A, HA, Hentry, Hclose⟩
  iunfold recursive_lifetime_entry at Hentry
  icases Hentry with (⟨_, >%hlive⟩ | ⟨Hdead, >%hdead⟩)
  · iexfalso
    iapply death_excludes_live_phase γa A κ hlive $$ HA Hd
  · iunfold entry_dead at Hdead
    icases Hdead with ⟨%Pi, Hbor, Hcount, Hinh⟩
    imod Htake $$ %Pi Hinh with ⟨%rest, HP, Hinh⟩
    imod Hclose $$ HA [Hbor Hcount Hinh] with _
    · unfold recursive_lifetime_entry
      inext
      iright
      iframe %hdead
      unfold entry_dead
      iexists rest
      iframe Hbor Hcount Hinh
    imodintro
    iexact HP

theorem raw_bor_create (γa γ : GName) (κ : Lft) (P : IProp GF) (E : CoPset)
    (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ ▷ P ={E}=∗
      raw_bor γ κ P ∗ (lft_dead γa κ ={E}=∗ ▷ P) := by
  iintro #Hctx HP
  imod register_entry_acc γa γ κ E hE $$ Hctx with ⟨%A, %n, #Hn, HA, Hentry, Hclose⟩
  iunfold recursive_lifetime_entry at Hentry
  icases Hentry with (⟨Hlive, >%hlive⟩ | ⟨Hdead, >%hdead⟩)
  · imod raw_bor_insert_alive γa γ κ n P _ (mask_under_management hE "bor" (by decide))
      (mask_under_management hE "inh" (by decide)) $$ Hn Hlive HP with ⟨Hlive, Hraw, Htake⟩
    imod Hclose $$ HA [Hlive] with _
    · unfold recursive_lifetime_entry
      inext
      ileft
      iframe Hlive %hlive
    imodintro
    iframe Hraw
    iapply recover_after_death γa γ κ n P E hE $$ Hctx Hn Htake
  · iunfold entry_dead at Hdead
    icases Hdead with ⟨%Pi, Hbor, Hcount, Hinh⟩
    imod raw_bor_fake γ κ n P _ $$ Hn Hbor with ⟨Hbor, Hraw⟩
    imod Hclose $$ HA [Hbor Hcount Hinh] with _
    · unfold recursive_lifetime_entry
      inext
      iright
      iframe %hdead
      unfold entry_dead
      iexists Pi
      iframe Hbor Hcount Hinh
    imodintro
    iframe Hraw
    iintro _
    imodintro
    iexact HP

theorem bor_create (γa γ : GName) (κ : Lft) (P : IProp GF) (E : CoPset)
    (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ ▷ P ={E}=∗
      bor γa γ κ P ∗ (lft_dead γa κ ={E}=∗ ▷ P) := by
  iintro Hctx HP
  imod raw_bor_create γa γ κ P E hE $$ Hctx HP with ⟨Hraw, Hreturn⟩
  imodintro
  iframe Hreturn
  unfold bor
  iexists κ
  iframe Hraw
  iapply lft_incl_refl (GF := GF) γa κ

end Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime
