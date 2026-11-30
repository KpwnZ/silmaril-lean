module

public import Silmaril.Semantics.Rust.RustBelt.Lifetime.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Accessors
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.BorrowCreation
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Inclusion
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.OrderedDeath
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Rebor
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Reborrow
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.RecursiveEntries
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Registry
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Tokens
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Unnest

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime

open Silmaril.Semantics.Rust.RustBelt.Lifetime
open Iris Iris.Std Iris.Algebra Auth Iris.BI Iris.ProofMode
open LawfulPartialMap BigSepM

variable {GF : BundledGFunctors}
  [ElemG GF (constOF (Auth AtomicMap))] [ElemG GF (constOF (Auth IntersectionGhostMap))]
  [ElemG GF (constOF (Auth BorrowGhostMap))] [ElemG GF (constOF (Auth Nat))]
  [ElemG GF (constOF (Auth InheritanceGhost))] [BoxG GF]
  {hlc : HasLC} [InvGS_gen hlc GF]

local bi (IProp GF)

attribute [local instance] recursive_lifetime_ctx_persistent intersection_registered_persistent
  lft_incl_persistent idx_bor_persistent

omit [ElemG GF (constOF (Auth InheritanceGhost))] in
private theorem remove_stored_slice (γa γ : GName) (κ : Lft) (n : IntersectionNames)
    (B : BorrowMap) (i : SliceName) (P Pb : IProp GF) (E : CoPset) (hE : ↑borN ⊆ E) :
    ⊢ ▷ entry_borrow_alive γa γ κ n B Pb -∗ full_fragment n i .stored -∗ slice borN i P ={E}=∗
      ∃ rest : IProp GF, ▷ P ∗ ▷ ▷ (Pb ≡ iprop(P ∗ rest)) ∗
        ▷ entry_borrow_alive γa γ κ n (delete B i) rest := by
  unfold entry_borrow_alive
  iintro ⟨>HB, Hbox, Haccount⟩ Hi #Hs
  icases borrow_state_lookup n B i .stored $$ HB Hi with %hs
  have hf : get? (Iris.Std.PartialMap.map (M := SliceMap) borrow_filled B) i = some true := by
    rw [get?_map, hs]
    rfl
  have hdelete := slice_delete_full (q := true) (N := borN) (P := Pb) (Q := P) hE hf
  dsimp [BIBase.laterN, Bool.toNat, Nat.repeat] at hdelete
  imod hdelete $$ [$Hs $Hbox] with ⟨%rest, HP, #Heq, Hbox⟩
  imod delete_stored_fragment n B i $$ HB Hi with HB
  icases (later_mono (bigSepM_delete hs).mp).trans later_sep.mp $$ Haccount with ⟨_, Haccount⟩
  imodintro
  iexists rest
  iframe HP Heq
  rw [map_delete]
  inext
  iframe HB Hbox Haccount

omit [ElemG GF (constOF (Auth InheritanceGhost))] in
private theorem insert_stored_slice (γa γ : GName) (κ : Lft) (n : IntersectionNames)
    (B : BorrowMap) (P Pb : IProp GF) (E : CoPset) (hE : ↑borN ⊆ E) :
    ⊢ intersection_registered γ κ n -∗ ▷ entry_borrow_alive γa γ κ n B Pb -∗ ▷ P ={E}=∗
      ∃ B' : BorrowMap, ▷ entry_borrow_alive γa γ κ n B' iprop(P ∗ Pb) ∗ raw_bor γ κ P := by
  unfold entry_borrow_alive
  iintro #Hn ⟨>HB, Hbox, Haccount⟩ HP
  have hinsert := slice_insert_full (q := true) (N := borN) (P := Pb) (Q := P)
    (f := Iris.Std.PartialMap.map (M := SliceMap) borrow_filled B) hE
  dsimp [BIBase.laterN, Bool.toNat, Nat.repeat] at hinsert
  imod hinsert $$ [$HP $Hbox] with ⟨%i, %fresh, #Hs, Hbox⟩
  rw [get?_map, Option.map_eq_none_iff] at fresh
  imod allocate_stored_slice γ κ n B i P fresh $$ Hn Hs HB with ⟨HB, Hraw⟩
  imodintro
  iexists (insert B i .stored)
  iframe Hraw
  inext
  simp only [map_insert, borrow_filled, (bigSepM_insert fresh).to_eq, borrow_accounting]
  iframe HB Hbox Haccount

/-- Adapt the predecessor's death shift to the new box aggregate. The
reconstruction consumes the two actual pieces, or the chosen witness. -/
private theorem rebuild_death_shift (γa γ : GName) (κ : Lft) (n : IntersectionNames)
    (Pstored Pb rest new Pi : IProp GF) (count : Nat) :
    ⊢ ▷ (Pb ≡ iprop(Pstored ∗ rest)) -∗ (new -∗ Pstored ∗ rest) -∗
      recursive_death_shift γa γ κ n (fun k _ => recursive_entry_alive γa γ k) Pb Pi count -∗
      recursive_death_shift γa γ κ n (fun k _ => recursive_entry_alive γa γ k) new Pi count := by
  unfold recursive_death_shift
  iintro #Heq Hpack Hshift %I HI Hlive HB Hnew Hd
  iapply Hshift $$ %I HI Hlive HB [Hpack Hnew] Hd
  inext
  irewrite [Heq]
  · exact ⟨fun _ _ _ H => H⟩
  iapply Hpack $$ Hnew

private theorem split_live (γa γ : GName) (κ : Lft) (n : IntersectionNames)
    (i : SliceName) (P Q Pstored : IProp GF) (E : CoPset) (hE : ↑borN ⊆ E) :
    ⊢ intersection_registered γ κ n -∗ ▷ recursive_entry_alive γa γ κ n -∗
      full_fragment n i .stored -∗ slice borN i Pstored -∗ ▷ □ (Pstored ↔ P ∗ Q) ={E}=∗
      ▷ recursive_entry_alive γa γ κ n ∗ raw_bor γ κ P ∗ raw_bor γ κ Q := by
  rw [recursive_entry_alive_unfold]
  unfold recursive_entry_alive_body
  iintro #Hn ⟨%B, %Pb, %Pi, %count, Hbor, HC, Hshift, Hinh⟩ Hi #Hs #Heq
  imod remove_stored_slice γa γ κ n B i Pstored Pb E hE $$ Hbor Hi Hs with
    ⟨%rest, HPQ, #HboxEq, Hbor⟩
  ihave HPQ := translate_payload iprop(P ∗ Q) Pstored $$ Heq HPQ
  icases later_sep.mp $$ HPQ with ⟨HP, HQ⟩
  imod insert_stored_slice γa γ κ n (delete B i) P rest E hE $$ Hn Hbor HP with
    ⟨%B₁, Hbor, HP⟩
  imod insert_stored_slice γa γ κ n B₁ Q iprop(P ∗ rest) E hE $$ Hn Hbor HQ with
    ⟨%B₂, Hbor, HQ⟩
  imodintro
  iframe HP HQ
  inext
  iexists B₂, iprop(Q ∗ (P ∗ rest)), Pi, count
  iframe Hbor HC Hinh
  iapply rebuild_death_shift γa γ κ n Pstored Pb rest _ Pi count $$ HboxEq [] Hshift
  iintro ⟨HQ, HP, Hrest⟩
  iframe Hrest
  icases intuitionistically_elim $$ Heq with ⟨_, #Hback⟩
  iapply Hback
  iframe HP HQ

private theorem extract_live {α : Type} [Inhabited α]
    (γa γ : GName) (κ : Lft) (n : IntersectionNames) (i : SliceName)
    (Φ : α → IProp GF) (Pstored : IProp GF) (E : CoPset) (hE : ↑borN ⊆ E) :
    ⊢ intersection_registered γ κ n -∗ ▷ recursive_entry_alive γa γ κ n -∗
      full_fragment n i .stored -∗ slice borN i Pstored -∗ ▷ □ (Pstored ↔ ∃ x, Φ x) ={E}=∗
      ▷ recursive_entry_alive γa γ κ n ∗ ∃ x, raw_bor γ κ (Φ x) := by
  rw [recursive_entry_alive_unfold]
  unfold recursive_entry_alive_body
  iintro #Hn ⟨%B, %Pb, %Pi, %count, Hbor, HC, Hshift, Hinh⟩ Hi #Hs #Heq
  imod remove_stored_slice γa γ κ n B i Pstored Pb E hE $$ Hbor Hi Hs with
    ⟨%rest, HP, #HboxEq, Hbor⟩
  ihave HP := translate_payload iprop(∃ x, Φ x) Pstored $$ Heq HP
  icases HP with ⟨%x, HP⟩
  imod insert_stored_slice γa γ κ n (delete B i) (Φ x) rest E hE $$ Hn Hbor HP with
    ⟨%B', Hbor, Hraw⟩
  imodintro
  isplitr [Hraw]
  · inext
    iexists B', iprop(Φ x ∗ rest), Pi, count
    iframe Hbor HC Hinh
    iapply rebuild_death_shift γa γ κ n Pstored Pb rest _ Pi count $$ HboxEq [] Hshift
    iintro ⟨HP, Hrest⟩
    iframe Hrest
    icases intuitionistically_elim $$ Heq with ⟨_, #Hback⟩
    iapply Hback
    iexists x
    iexact HP
  · iexists x
    iexact Hraw

/-- Open the registered entry for a full stored fragment and reclose it with
the phase-appropriate result. The live transition returns its complete entry.
The dead transition only updates dead borrow storage. -/
private theorem update_raw_bor (γa γ : GName) (κ : Lft) (P : IProp GF) (R : Lft → IProp GF)
    (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ bor γa γ κ P -∗
      (∀ (backing : Lft) (n : IntersectionNames) (i : SliceName) (Pstored : IProp GF),
        intersection_registered γ backing n -∗ ▷ recursive_entry_alive γa γ backing n -∗
        full_fragment n i .stored -∗ slice borN i Pstored -∗ ▷ □ (Pstored ↔ P) ={E \ ↑mgmtN}=∗
        ▷ recursive_entry_alive γa γ backing n ∗ R backing) -∗
      (∀ (backing : Lft) (n : IntersectionNames),
        intersection_registered γ backing n -∗ ▷ entry_borrow_dead n ={E \ ↑mgmtN}=∗
        ▷ entry_borrow_dead n ∗ R backing) ={E}=∗
      ∃ backing : Lft, lft_incl γa κ backing ∗ R backing := by
  iintro #Hctx Hraw Hlive Hdead
  icases (bor_unfold_idx γa γ κ P).mp $$ Hraw with ⟨%backing, %i, #Hdesc, Hi⟩
  iunfold idx_bor at Hdesc
  icases Hdesc with ⟨#Hincl, %Pstored, #Heq, #Hs⟩
  iunfold indexed_borrow_own at Hi
  icases Hi with ⟨%n, #Hn, Hi⟩
  imod registered_entry_acc γa γ backing n E (nclose_subseteq' "mgmt" hE) $$ Hctx Hn with
    ⟨%A, HA, Hentry, Hclose⟩
  iunfold recursive_lifetime_entry at Hentry
  icases Hentry with (⟨Hentry, >%hlive⟩ | ⟨Hentry, >%hdead⟩)
  · imod Hlive $$ %backing %n %i %Pstored Hn Hentry Hi Hs Heq with ⟨Hentry, Hresult⟩
    imod Hclose $$ HA [Hentry] with _
    · unfold recursive_lifetime_entry
      inext
      ileft
      iframe Hentry %hlive
    imodintro
    iexists backing
    iframe Hincl Hresult
  · iunfold entry_dead at Hentry
    icases Hentry with ⟨%Pi, Hbor, HC, Hinh⟩
    imod Hdead $$ %backing %n Hn Hbor with ⟨Hbor, Hresult⟩
    imod Hclose $$ HA [Hbor HC Hinh] with _
    · unfold recursive_lifetime_entry
      inext
      iright
      iframe %hdead
      unfold entry_dead
      iexists Pi
      iframe Hbor HC Hinh
    imodintro
    iexists backing
    iframe Hincl Hresult

theorem bor_sep (γa γ : GName) (κ : Lft) (P Q : IProp GF) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ bor γa γ κ iprop(P ∗ Q) ={E}=∗
      bor γa γ κ P ∗ bor γa γ κ Q := by
  iintro Hctx Hbor
  have hbor := mask_under_management hE "bor" (by decide)
  imod update_raw_bor γa γ κ iprop(P ∗ Q)
    (fun backing => iprop(raw_bor γ backing P ∗ raw_bor γ backing Q)) E hE $$ Hctx Hbor [] [] with
    ⟨%backing, #Hincl, HP, HQ⟩
  · iintro %backing %n %i %Pstored
    iapply split_live γa γ backing n i P Q Pstored _ hbor
  · iintro %backing %n #Hn Hbor
    imod raw_bor_fake γ backing n P _ $$ Hn Hbor with ⟨Hbor, HP⟩
    imod raw_bor_fake γ backing n Q _ $$ Hn Hbor with ⟨Hbor, HQ⟩
    imodintro
    iframe Hbor HP HQ
  imodintro
  unfold bor
  isplitl [HP]
  · iexists backing
    iframe Hincl HP
  · iexists backing
    iframe Hincl HQ

theorem bor_exists {α : Type} [Inhabited α] (γa γ : GName) (κ : Lft) (Φ : α → IProp GF)
    (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ bor γa γ κ iprop(∃ x, Φ x) ={E}=∗
      ∃ x, bor γa γ κ (Φ x) := by
  iintro Hctx Hbor
  have hbor := mask_under_management hE "bor" (by decide)
  imod update_raw_bor γa γ κ iprop(∃ x, Φ x)
    (fun backing => iprop(∃ x, raw_bor γ backing (Φ x))) E hE $$ Hctx Hbor [] [] with
    ⟨%backing, #Hincl, %x, Hraw⟩
  · iintro %backing %n %i %Pstored
    iapply extract_live γa γ backing n i Φ Pstored _ hbor
  · iintro %backing %n #Hn Hbor
    imod raw_bor_fake γ backing n (Φ default) _ $$ Hn Hbor with ⟨Hbor, Hraw⟩
    imodintro
    iframe Hbor
    iexists default
    iexact Hraw
  imodintro
  iexists x
  unfold bor
  iexists backing
  iframe Hincl Hraw

private theorem combine_live (γa γ : GName) (κ : Lft) (n : IntersectionNames)
    (i j : SliceName) (P Q Pstored Qstored : IProp GF) (E : CoPset) (hE : ↑borN ⊆ E) :
    ⊢ intersection_registered γ κ n -∗ ▷ recursive_entry_alive γa γ κ n -∗
      full_fragment n i .stored -∗ slice borN i Pstored -∗ ▷ □ (Pstored ↔ P) -∗
      full_fragment n j .stored -∗ slice borN j Qstored -∗ ▷ □ (Qstored ↔ Q) ={E}=∗
      ▷ recursive_entry_alive γa γ κ n ∗ raw_bor γ κ iprop(P ∗ Q) := by
  rw [recursive_entry_alive_unfold]
  unfold recursive_entry_alive_body
  iintro #Hn ⟨%B, %Pb, %Pi, %count, Hbor, HC, Hshift, Hinh⟩ Hi #HsP #HeqP Hj #HsQ #HeqQ
  imod remove_stored_slice γa γ κ n B i Pstored Pb E hE $$ Hbor Hi HsP with
    ⟨%restP, HP, #HboxP, Hbor⟩
  imod remove_stored_slice γa γ κ n (delete B i) j Qstored restP E hE $$ Hbor Hj HsQ with
    ⟨%rest, HQ, #HboxQ, Hbor⟩
  ihave HP := translate_payload P Pstored $$ HeqP HP
  ihave HQ := translate_payload Q Qstored $$ HeqQ HQ
  ihave HPQ := later_sep.mpr $$ [$HP $HQ]
  imod insert_stored_slice γa γ κ n (delete (delete B i) j) iprop(P ∗ Q) rest E hE $$
    Hn Hbor HPQ with ⟨%B', Hbor, Hraw⟩
  imodintro
  iframe Hraw
  inext
  iexists B', iprop((P ∗ Q) ∗ rest), Pi, count
  iframe Hbor HC Hinh
  iunfold recursive_death_shift at Hshift
  unfold recursive_death_shift
  iintro %I HI Hlive HB Hnew Hd
  iapply Hshift $$ %I HI Hlive HB [Hnew] Hd
  inext
  irewrite [HboxP]
  · exact ⟨fun _ _ _ H => H⟩
  irewrite [HboxQ]
  · exact ⟨fun _ _ _ H => sep_ne.ne .rfl H⟩
  icases Hnew with ⟨⟨HP, HQ⟩, Hrest⟩
  icases intuitionistically_elim $$ HeqP with ⟨_, #HbackP⟩
  icases intuitionistically_elim $$ HeqQ with ⟨_, #HbackQ⟩
  iframe Hrest
  isplitl [HP]
  · iapply HbackP $$ HP
  · iapply HbackQ $$ HQ

theorem bor_combine (γa γ : GName) (κ : Lft) (P Q : IProp GF) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ bor γa γ κ P -∗ bor γa γ κ Q ={E}=∗
      bor γa γ κ iprop(P ∗ Q) := by
  unfold bor
  iintro #Hctx ⟨%κP, #HinclP, HP⟩ ⟨%κQ, #HinclQ, HQ⟩
  let backing := lft_intersect κP κQ
  have hQ : κQ ⊆ backing := by
    change κQ ⊆ κP ⊎ κQ
    rw [disjUnion_comm]
    exact disjUnion_subset_left
  imod raw_bor_shorten γa γ κP backing P E hE disjUnion_subset_left $$ Hctx HP with HP
  imod raw_bor_shorten γa γ κQ backing Q E hE hQ $$ Hctx HQ with HQ
  iunfold raw_bor at HP HQ
  icases HP with ⟨%i, Hi, %Pstored, #HeqP, #HsP⟩
  icases HQ with ⟨%j, Hj, %Qstored, #HeqQ, #HsQ⟩
  iunfold indexed_borrow_own at Hi Hj
  icases Hi with ⟨%n, #Hn, Hi⟩
  icases Hj with ⟨%m, #Hm, Hj⟩
  icases intersection_registered_agree γ backing n m $$ Hn Hm with %heq
  subst m
  imod registered_entry_acc γa γ backing n E (nclose_subseteq' "mgmt" hE) $$ Hctx Hn with
    ⟨%A, HA, Hentry, Hclose⟩
  iunfold recursive_lifetime_entry at Hentry
  ihave #Hincl := lft_incl_glb γa κ κP κQ $$ HinclP HinclQ
  icases Hentry with (⟨Hentry, >%hlive⟩ | ⟨Hentry, >%hdead⟩)
  · imod combine_live γa γ backing n i j P Q Pstored Qstored _
      (mask_under_management hE "bor" (by decide)) $$ Hn Hentry Hi HsP HeqP Hj HsQ HeqQ with
      ⟨Hentry, Hraw⟩
    imod Hclose $$ HA [Hentry] with _
    · unfold recursive_lifetime_entry
      inext
      ileft
      iframe Hentry %hlive
    imodintro
    iexists backing
    iframe Hincl Hraw
  · iunfold entry_dead at Hentry
    icases Hentry with ⟨%Pi, Hbor, HC, Hinh⟩
    imod raw_bor_fake γ backing n iprop(P ∗ Q) _ $$ Hn Hbor with ⟨Hbor, Hraw⟩
    imod Hclose $$ HA [Hbor HC Hinh] with _
    · unfold recursive_lifetime_entry
      inext
      iright
      iframe %hdead
      unfold entry_dead
      iexists Pi
      iframe Hbor HC Hinh
    imodintro
    iexists backing
    iframe Hincl Hraw

theorem bor_acc_atomic_strong (γa γ : GName) (κ : Lft) (P : IProp GF) (E : CoPset)
    (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ bor γa γ κ P ={E,E \ ↑lftN}=∗
      (∃ backing : Lft, lft_incl γa κ backing ∗ ▷ P ∗
        (∀ Q : IProp GF, ▷ (▷ Q -∗ lft_dead γa backing ={∅}=∗ ▷ P) -∗
          ▷ Q ={E \ ↑lftN,E}=∗ bor γa γ backing Q)) ∨
      (lft_dead γa κ ∗ |={E \ ↑lftN,E}=> True) := by
  iintro #Hctx Hbor
  iunfold bor, raw_bor at Hbor
  icases Hbor with ⟨%backing, #Hincl, %i, Hi, %Pstored, #Heq, #Hs⟩
  iunfold indexed_borrow_own at Hi
  icases Hi with ⟨%n, #Hn, Hi⟩
  have hBor := mask_under_management hE "bor" (by decide)
  have hMask : E \ (↑lftN : CoPset) ⊆ E \ ↑mgmtN :=
    LawfulSet.diff_subset_diff_right (nclose_subseteq' "mgmt" LawfulSet.subset_refl)
  imod registered_entry_acc γa γ backing n E (nclose_subseteq' "mgmt" hE) $$ Hctx Hn with
    ⟨%A, HA, Hentry, Hclose⟩
  isimp only [recursive_lifetime_entry, recursive_entry_alive_unfold, recursive_entry_alive_body] at Hentry
  icases Hentry with (⟨⟨%B, %Pb, %Pi, %count, Hbor, Hcount, Hshift, Hinh⟩, >%live⟩ |
    ⟨Hdead, >%deadPhase⟩)
  · imod remove_stored_slice γa γ backing n B i Pstored Pb _ hBor $$ Hbor Hi Hs with
      ⟨%rest, HP, #HboxEq, Hbor⟩
    ihave HP := translate_payload P Pstored $$ Heq HP
    imod fupd_mask_subseteq hMask with Hmask
    imodintro
    ileft
    iexists backing
    iframe Hincl HP
    iintro %Q Hreplace HQ
    ihave Hreplace := translate_replacement γa backing P Pstored Q $$ Heq Hreplace
    imod Hmask with _
    imod insert_stored_slice γa γ backing n (delete B i) Q rest _ hBor $$ Hn Hbor HQ with
      ⟨%B', Hbor, Hraw⟩
    imod Hclose $$ HA [Hbor Hcount Hinh Hshift Hreplace] with _
    · rw [recursive_lifetime_entry, recursive_entry_alive_unfold]
      inext
      ileft
      iframe %live
      unfold recursive_entry_alive_body
      iexists B', iprop(Q ∗ rest), Pi, count
      iframe Hbor Hcount Hinh
      iapply replace_death_payload γa γ backing n Pstored Q Pb rest Pi count $$ HboxEq Hshift Hreplace
    imodintro
    unfold bor
    iexists backing
    iframe Hraw
    iapply lft_incl_refl (GF := GF) γa backing
  · imod lft_dead_in_tok γa A backing deadPhase $$ HA with ⟨HA, Hd⟩
    imod Hclose $$ HA [Hdead] with Hdone
    · unfold recursive_lifetime_entry
      inext
      iright
      iframe Hdead %deadPhase
    imod lft_incl_dead γa κ backing E hE $$ Hincl Hd with Hd
    imod fupd_mask_subseteq (LawfulSet.diff_subset_left (s₁ := E) (s₂ := ↑lftN)) with Hmask
    imodintro
    iright
    iframe Hd
    imod Hmask with _
    imodintro
    iexact Hdone

end Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime
