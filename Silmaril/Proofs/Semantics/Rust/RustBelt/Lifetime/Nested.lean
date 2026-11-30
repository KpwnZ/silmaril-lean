module

public import Silmaril.Semantics.Rust.RustBelt.Lifetime.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Accessors
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.BorrowCreation
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.OrderedDeath
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Rebor
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Reborrow
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.RecursiveEntries
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Registration
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Registry
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Tokens
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Unnest

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime

open Silmaril.Semantics.Rust.RustBelt.Lifetime
open Iris Iris.Std Iris.BI Iris.Algebra Auth Iris.ORA Iris.ProofMode
open LawfulPartialMap BigSepM

variable {GF : BundledGFunctors} [ElemG GF (constOF (Auth AtomicMap))]
local bi (IProp GF)

private local instance : CoreId (() : Unit) := ⟨rfl⟩
private local instance : Inhabited Lft := ⟨static⟩

/-- Read a persistent dead fragment from the authoritative phase of the key
(`model/primitive.v:229–243`). -/
private theorem lft_dead_in_tok (γa : GName) (A : AtomicMapF Bool) (κ : Lft)
    (hdead : lft_dead_in A κ) :
    ⊢ own_atomic (GF := GF) γa (● to_atomic_map A) ==∗
      own_atomic γa (● to_atomic_map A) ∗ lft_dead γa κ := by
  obtain ⟨a, ha, found⟩ := hdead
  have hget : get? (to_atomic_map A) a = some dead := by
    rw [to_atomic_map, get?_map, found]
    rfl
  have hinc : (PartialMap.singleton a dead : AtomicMap) ≼ to_atomic_map A :=
    Heap.singleton_inc_iff.mpr ⟨dead, hget, inc_refl _⟩
  iintro HA
  imod iOwn_update (auth_update_dfrac_alloc hinc) $$ HA with ⟨HA, Hd⟩
  imodintro
  iframe HA
  unfold lft_dead
  iexists a
  iframe %ha Hd

variable [ElemG GF (constOF (Auth IntersectionGhostMap))]
  [ElemG GF (constOF (Auth BorrowGhostMap))] [ElemG GF (constOF (Auth Nat))]
  [ElemG GF (constOF (Auth InheritanceGhost))] [BoxG GF]
  {hlc : HasLC} [InvGS_gen hlc GF]

attribute [local instance] recursive_lifetime_ctx_persistent intersection_registered_persistent
  lft_incl_persistent lft_dead_persistent idx_bor_persistent

/-- The dead-branch operation from `model/faking.v:95–118`. -/
private theorem bor_fake (γa γ : GName) (κ : Lft) (P : IProp GF) (E : CoPset)
    (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ lft_dead γa κ ={E}=∗ bor γa γ κ P := by
  iintro #Hctx Hd
  imod register_entry_acc γa γ κ E hE $$ Hctx with ⟨%A, %n, #Hn, HA, Hentry, Hclose⟩
  iunfold recursive_lifetime_entry at Hentry
  icases Hentry with (⟨_, >%hlive⟩ | ⟨Hdead, >%hdead⟩)
  · iexfalso
    iapply death_excludes_live_phase γa A κ hlive $$ HA Hd
  · iunfold entry_dead at Hdead
    icases Hdead with ⟨%Pi, Hbor, HC, Hinh⟩
    imod raw_bor_fake γ κ n P _ $$ Hn Hbor with ⟨Hbor, Hraw⟩
    imod Hclose $$ HA [Hbor HC Hinh] with _
    · unfold recursive_lifetime_entry
      inext
      iright
      iframe %hdead
      unfold entry_dead
      iexists Pi
      iframe Hbor HC Hinh
    imodintro
    unfold bor
    iexists κ
    iframe Hraw
    iapply lft_incl_refl (GF := GF) γa κ

/-- Factor the nested payload into its delayed persistent descriptor and its
linear index. Replace the outer slice with a borrow of that index before
closing management. The death shift reconstructs the original payload. -/
private theorem prepare_live (γa γ : GName) (κ outer : Lft) (n : IntersectionNames)
    (j : SliceName) (P Pstored : IProp GF) (E : CoPset) (hE : ↑borN ⊆ E) :
    ⊢ intersection_registered γ outer n -∗ ▷ recursive_entry_alive γa γ outer n -∗
      full_fragment n j .stored -∗ slice borN j Pstored -∗ ▷ □ (Pstored ↔ bor γa γ κ P) ={E}=∗
      ∃ (inner : Lft) (i : SliceName), ▷ idx_bor γa κ inner i P ∗
        ▷ recursive_entry_alive γa γ outer n ∗ raw_bor γ outer (indexed_borrow_own γ inner i 1 .stored) := by
  rw [recursive_entry_alive_unfold]
  unfold recursive_entry_alive_body entry_borrow_alive
  iintro #Hn ⟨%B, %Pb, %Pi, %count, ⟨>HB, Hbox, Haccount⟩, HC, Hshift, Hinh⟩ Hj #Hs #Heq
  icases borrow_state_lookup n B j .stored $$ HB Hj with %hs
  have hf : get? (Iris.Std.PartialMap.map (M := SliceMap) borrow_filled B) j = some true := by
    rw [get?_map, hs]
    rfl
  have hdelete := slice_delete_full (q := true) (N := borN) (P := Pb) (Q := Pstored) hE hf
  dsimp [BIBase.laterN, Bool.toNat, Nat.repeat] at hdelete
  imod hdelete $$ [$Hs $Hbox] with ⟨%rest, Hnested, #HboxEq, Hbox⟩
  ihave Hnested := translate_payload (bor γa γ κ P) Pstored $$ Heq Hnested
  icases later_mono (bor_unfold_idx γa γ κ P).mp $$ Hnested with ⟨%inner, %i, #Hdesc, Hidx⟩
  let index := indexed_borrow_own (GF := GF) γ inner i 1 .stored
  have hinsert := slice_insert_full (q := true) (N := borN) (P := rest) (Q := index)
    (f := delete (Iris.Std.PartialMap.map (M := SliceMap) borrow_filled B) j) hE
  dsimp [BIBase.laterN, Bool.toNat, Nat.repeat] at hinsert
  imod hinsert $$ [$Hidx $Hbox] with ⟨%k, %hfresh, #Hnew, Hbox⟩
  have fresh : get? (delete B j) k = none := by
    rw [← map_delete, get?_map, Option.map_eq_none_iff] at hfresh
    exact hfresh
  imod delete_stored_fragment n B j $$ HB Hj with HB
  imod allocate_stored_slice γ outer n (delete B j) k index fresh $$ Hn Hnew HB with ⟨HB, Hraw⟩
  icases (later_mono (bigSepM_delete hs).mp).trans later_sep.mp $$ Haccount with ⟨_, Haccount⟩
  imodintro
  iexists inner, i
  iframe Hdesc Hraw
  inext
  iexists (insert (delete B j) k .stored), iprop(index ∗ rest), Pi, count
  simp only [map_insert, map_delete, borrow_filled, (bigSepM_insert fresh).to_eq, borrow_accounting]
  iframe HB Hbox Haccount HC Hinh
  iapply replace_death_payload γa γ outer n Pstored index Pb rest Pi count $$ HboxEq Hshift []
  iintro Hidx _
  imodintro
  inext
  icases intuitionistically_elim $$ Heq with ⟨_, #Hback⟩
  iapply Hback
  iapply (bor_unfold_idx γa γ κ P).mpr
  iexists inner, i
  iframe Hdesc Hidx

private theorem prepare_nested (γa γ : GName) (κ κ' : Lft) (P : IProp GF)
    (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ bor γa γ κ' (bor γa γ κ P) ={E}=∗
      (∃ (inner : Lft) (i : SliceName), ▷ idx_bor γa κ inner i P ∗
        bor γa γ κ' (indexed_borrow_own γ inner i 1 .stored)) ∨ lft_dead γa κ' := by
  iintro #Hctx Hnested
  icases (bor_unfold_idx γa γ κ' (bor γa γ κ P)).mp $$ Hnested with ⟨%outer, %j, #Hdesc, Hj⟩
  iunfold idx_bor at Hdesc
  icases Hdesc with ⟨#Hincl, %Pstored, #Heq, #Hs⟩
  iunfold indexed_borrow_own at Hj
  icases Hj with ⟨%n, #Hn, Hj⟩
  imod registered_entry_acc γa γ outer n E (nclose_subseteq' "mgmt" hE) $$ Hctx Hn with
    ⟨%A, HA, Hentry, Hclose⟩
  iunfold recursive_lifetime_entry at Hentry
  icases Hentry with (⟨Hlive, >%hlive⟩ | ⟨Hdead, >%hdead⟩)
  · imod prepare_live γa γ κ outer n j P Pstored _ (mask_under_management hE "bor" (by decide)) $$
      Hn Hlive Hj Hs Heq with ⟨%inner, %i, #Hdesc, Hlive, Hraw⟩
    imod Hclose $$ HA [Hlive] with _
    · unfold recursive_lifetime_entry
      inext
      ileft
      iframe Hlive %hlive
    imodintro
    ileft
    iexists inner, i
    iframe Hdesc
    unfold bor
    iexists outer
    iframe Hincl Hraw
  · imod lft_dead_in_tok γa A outer hdead $$ HA with ⟨HA, Hd⟩
    imod Hclose $$ HA [Hdead] with _
    · unfold recursive_lifetime_entry
      inext
      iright
      iframe Hdead %hdead
    imod lft_incl_dead γa κ' outer E hE $$ Hincl Hd with Hd
    imodintro
    iright
    iexact Hd

/-- Unnest at the full caller mask after one logical step (`lifetime.v:169–180`). -/
theorem bor_unnest (γa γ : GName) (κ κ' : Lft) (P : IProp GF)
    (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ bor γa γ κ' (bor γa γ κ P) ={E}[E]▷=∗
      bor γa γ (lft_intersect κ κ') P := by
  iintro #Hctx Hnested
  imod prepare_nested γa γ κ κ' P E hE $$ Hctx Hnested with (⟨%inner, %i, Hdesc, Hidx⟩ | Hd)
  · imodintro
    inext
    iapply idx_bor_unnest γa γ κ κ' inner i P E hE $$ Hctx Hdesc Hidx
  · imodintro
    inext
    iapply bor_fake γa γ (lft_intersect κ κ') P E hE $$ Hctx [Hd]
    iapply (lft_dead_or γa κ κ').mp
    iright
    iexact Hd

end Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime
