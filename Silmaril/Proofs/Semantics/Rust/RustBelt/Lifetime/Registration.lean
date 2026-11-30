module

public import Silmaril.Semantics.Rust.RustBelt.Lifetime.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Entries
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

omit [ElemG GF (constOF (Auth AtomicMap))] [ElemG GF (constOF (Auth IntersectionGhostMap))] in
private theorem dead_entry_init :
    ⊢ |==> ∃ n, entry_dead (GF := GF) n := by
  imod empty_entry_names (GF := GF) with ⟨%n, HB, HC, _, HI⟩
  imodintro
  iexists n
  unfold entry_dead
  iexists iprop(emp)
  iframe HC
  isplitl [HB]
  · unfold entry_borrow_dead
    iexists (∅ : BorrowMap), iprop(emp)
    simp only [to_borrow_map, map_empty]
    iframe HB
    isplitl []
    · ipureintro
      intro i s h
      rw [get?_empty] at h
      cases h
    · iapply box_alloc borN
  · unfold entry_inheritance
    iexists (∅ : InheritanceSet)
    iframe HI
    unfold inheritance_flags
    rw [show (∅ : InheritanceSet).inner = (∅ : SliceMap Unit) from rfl, map_empty]
    iapply box_alloc inhN

omit [ElemG GF (constOF (Auth IntersectionGhostMap))] [ElemG GF (constOF (Auth BorrowGhostMap))]
  [ElemG GF (constOF (Auth Nat))] [ElemG GF (constOF (Auth InheritanceGhost))] [BoxG GF] in
private theorem allocate_dead_atom (γa : GName) (A : AtomicMapF Bool) (a : AtomicLft)
    (fresh : get? A a = none) :
    ⊢ own_atomic (GF := GF) γa (● to_atomic_map A) ==∗
      own_atomic γa (● to_atomic_map (insert A a false)) := by
  have hghost : get? (to_atomic_map A) a = none := by
    simp only [to_atomic_map, get?_map, fresh, Option.map_none]
  have h := auth_update_alloc (Heap.alloc_singleton_local_update hghost
    (show ✓ (dead : AtomicState) from trivial))
  iintro HA
  imod iOwn_update h $$ HA with ⟨HA, _⟩
  imodintro
  simp only [to_atomic_map, map_insert, Bool.cond_false]
  iexact HA

private theorem preserve_phases_after_insert (γa γ : GName) (A : AtomicMapF Bool)
    (I : IntersectionMap) (a : AtomicLft) (fresh : get? A a = none) :
    intersection_entries (recursive_lifetime_entry (GF := GF) γa γ A) I ⊢
      intersection_entries (recursive_lifetime_entry γa γ (insert A a false)) I := by
  unfold intersection_entries
  iintro Hentries
  iapply bigSepM_impl $$ Hentries
  iintro !> %κ %n %_ Hentry
  have different {b : AtomicLft} {v : Bool} (hb : get? A b = some v) : a ≠ b := by
    rintro rfl
    rw [fresh] at hb
    cases hb
  have hlive (h : lft_alive_in A κ) : lft_alive_in (insert A a false) κ :=
    fun b hb => (get?_insert_ne (different (h b hb))).trans (h b hb)
  have hdead (h : lft_dead_in A κ) : lft_dead_in (insert A a false) κ := by
    obtain ⟨b, hb, found⟩ := h
    exact ⟨b, hb, (get?_insert_ne (different found)).trans found⟩
  iapply phase_update γa γ A _ κ n hlive hdead $$ Hentry

private theorem ensure_atomic_phase (γa γ : GName) (A : AtomicMapF Bool)
    (I : IntersectionMap) (κ : Lft) :
    ⊢ own_atomic (GF := GF) γa (● to_atomic_map A) -∗
      ▷ intersection_entries (recursive_lifetime_entry γa γ A) I ==∗
      ∃ A' : AtomicMapF Bool, ⌜lft_alive_in A' κ ∨ lft_dead_in A' κ⌝ ∗
        own_atomic γa (● to_atomic_map A') ∗
        ▷ intersection_entries (recursive_lifetime_entry γa γ A') I := by
  classical
  iintro HA Hentries
  by_cases absent : ∃ a, a ∈ κ ∧ get? A a = none
  · obtain ⟨a, hmem, fresh⟩ := absent
    imod allocate_dead_atom γa A a fresh $$ HA with HA
    have hdead : lft_alive_in (insert A a false) κ ∨ lft_dead_in (insert A a false) κ :=
      Or.inr ⟨a, hmem, get?_insert_eq rfl⟩
    imodintro
    iexists (insert A a false)
    iframe HA %hdead
    iapply later_mono (preserve_phases_after_insert γa γ A I a fresh) $$ Hentries
  · have phase : lft_alive_in A κ ∨ lft_dead_in A κ := by
      by_cases dead : lft_dead_in A κ
      · exact Or.inr dead
      · left
        intro a ha
        cases found : get? A a with
        | none => exact (absent ⟨a, ha, found⟩).elim
        | some value =>
          cases value
          · exact (dead ⟨a, ha, found⟩).elim
          · rfl
    imodintro
    iexists A
    iframe HA Hentries %phase

theorem ilft_create (γa γ : GName) (A : AtomicMapF Bool) (I : IntersectionMap) (κ : Lft) :
    ⊢ own_atomic (GF := GF) γa (● to_atomic_map A) -∗ own_intersections γ I -∗
      ▷ intersection_entries (recursive_lifetime_entry γa γ A) I ==∗
      ∃ (A' : AtomicMapF Bool) (I' : IntersectionMap) (n : IntersectionNames),
        ⌜get? I' κ = some n⌝ ∗ intersection_registered γ κ n ∗
        own_atomic γa (● to_atomic_map A') ∗ own_intersections γ I' ∗
        ▷ intersection_entries (recursive_lifetime_entry γa γ A') I' := by
  iintro HA HI Hentries
  cases found : get? I κ with
  | some n =>
    imod intersection_fragment γ I κ n found $$ HI with ⟨HI, Hn⟩
    imodintro
    iexists A, I, n
    iframe HA HI Hentries Hn %found
  | none =>
    imod ensure_atomic_phase γa γ A I κ $$ HA Hentries with ⟨%A', %phase, HA, Hentries⟩
    ihave Hnew : (|==> ∃ n, recursive_lifetime_entry γa γ A' κ n) $$ []
    · rcases phase with alive | dead
      · imod recursive_entry_alive_init_bupd (GF := GF) γa γ κ with ⟨%n, Hlive⟩
        imodintro
        iexists n
        unfold recursive_lifetime_entry
        ileft
        iframe Hlive %alive
      · imod dead_entry_init (GF := GF) with ⟨%n, Hdead⟩
        imodintro
        iexists n
        unfold recursive_lifetime_entry
        iright
        iframe Hdead %dead
    imod Hnew with ⟨%n, Hentry⟩
    imod intersection_insert γ I κ n found $$ HI with ⟨HI, Hn⟩
    have hget : get? (insert I κ n) κ = some n := get?_insert_eq rfl
    imodintro
    iexists A', (insert I κ n), n
    iframe HA HI Hn %hget
    unfold intersection_entries
    rw [(bigSepM_insert found).to_eq]
    inext
    iframe Hentries Hentry

private local instance (γ : GName) (I : IntersectionMap) :
    Timeless (own_intersections (GF := GF) γ I) := by
  unfold own_intersections
  infer_instance

theorem register_entry_acc (γa γ : GName) (κ : Lft) (E : CoPset)
    (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx (GF := GF) γa γ ={E,E \ ↑mgmtN}=∗
      ∃ (A : AtomicMapF Bool) (n : IntersectionNames), intersection_registered γ κ n ∗
        own_atomic γa (● to_atomic_map A) ∗ ▷ recursive_lifetime_entry γa γ A κ n ∗
        (own_atomic γa (● to_atomic_map A) -∗ ▷ recursive_lifetime_entry γa γ A κ n
          ={E \ ↑mgmtN,E}=∗ True) := by
  unfold recursive_lifetime_ctx
  iintro Hctx
  imod inv_acc (N := mgmtN) (nclose_subseteq' "mgmt" hE) $$ Hctx with
    ⟨⟨%A, %I, >HA, >HI, Hentries⟩, Hclose⟩
  imod ilft_create γa γ A I κ $$ HA HI Hentries with ⟨%A', %I', %n, %found, Hn, HA, HI, Hentries⟩
  iunfold intersection_entries at Hentries
  icases (later_mono (bigSepM_delete found).mp).trans later_sep.mp $$ Hentries with
    ⟨Hentry, Hrest⟩
  imodintro
  iexists A', n
  iframe Hn HA Hentry
  iintro HA Hentry
  iapply Hclose
  iexists A', I'
  unfold intersection_entries
  rw [(bigSepM_delete found).to_eq]
  iframe Hentry Hrest
  inext
  iframe HA HI

theorem recursive_lifetime_register (γa γ : GName) (κ : Lft) (E : CoPset)
    (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx (GF := GF) γa γ ={E}=∗
      ∃ n, intersection_registered γ κ n := by
  iintro Hctx
  imod register_entry_acc γa γ κ E hE $$ Hctx with ⟨%A, %n, Hn, HA, Hentry, Hclose⟩
  imod Hclose $$ HA Hentry with _
  imodintro
  iexists n
  iexact Hn

end Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime
