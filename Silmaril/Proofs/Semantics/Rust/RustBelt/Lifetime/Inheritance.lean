module

public import Silmaril.Semantics.Rust.RustBelt.Lifetime.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime

open Silmaril.Semantics.Rust.RustBelt.Lifetime
open Iris Iris.Std Iris.Algebra Auth Iris.ORA Iris.BI Iris.ProofMode
open LawfulPartialMap LawfulSet

private theorem flag_lookup (S : InheritanceSet) (i : SliceName) (b : Bool) :
    get? (inheritance_flags S b) i = if i ∈ S then some b else none := by
  unfold inheritance_flags
  rw [get?_map]
  change (S.inner[i]?).map (fun _ => b) = _
  by_cases h : i ∈ S
  · have hm : i ∈ S.inner := h
    rw [_root_.Std.ExtTreeMap.getElem?_eq_some_getElem hm, ite_eq_left h]
    rfl
  · have hn : i ∉ S.inner := h
    rw [_root_.Std.ExtTreeMap.getElem?_eq_none hn, ite_eq_right h]
    rfl

private theorem flags_insert (S : InheritanceSet) (i : SliceName) (b : Bool) :
    inheritance_flags ({i} ∪ S) b = insert (inheritance_flags S b) i b := by
  apply _root_.Std.ExtTreeMap.ext_getElem?
  intro j
  change get? (M := SliceMap) _ j = get? (M := SliceMap) _ j
  rw [flag_lookup]
  by_cases h : i = j
  · subst j
    rw [get?_insert_eq rfl, ite_eq_left (mem_union.mpr (Or.inl (mem_singleton.mpr rfl)))]
  · rw [get?_insert_ne h, flag_lookup]
    simp only [mem_union, mem_singleton, Ne.symm h, _root_.false_or]

private theorem flags_delete (S : InheritanceSet) (i : SliceName) (b : Bool) :
    inheritance_flags (S \ {i}) b = delete (inheritance_flags S b) i := by
  apply _root_.Std.ExtTreeMap.ext_getElem?
  intro j
  change get? (M := SliceMap) _ j = get? (M := SliceMap) _ j
  rw [flag_lookup]
  by_cases h : i = j
  · subst j
    rw [get?_delete_eq rfl, ite_eq_right (mem_diff_singleton_eq rfl)]
  · rw [get?_delete_ne h, flag_lookup]
    have heq := mem_diff_singleton_ne S (Ne.symm h)
    by_cases hm : j ∈ S
    · rw [ite_eq_left hm, ite_eq_left (heq.mp hm)]
    · rw [ite_eq_right hm, ite_eq_right (fun hd => hm (heq.mpr hd))]

variable {GF : BundledGFunctors} [ElemG GF (constOF (Auth InheritanceGhost))]
  [BoxG GF] {hlc : HasLC} [InvGS_gen hlc GF]

local bi (IProp GF)

private theorem extract_inheritance (n : IntersectionNames) (i : SliceName)
    (P Pi : IProp GF) (E : CoPset) (hE : ↑inhN ⊆ E) :
    ⊢ slice inhN i P -∗ own_inheritance n (◯ DisjointLeibnizSet.valid ({i} : InheritanceSet)) -∗
      ▷ entry_inheritance n true Pi ={E}=∗
      ∃ rest : IProp GF, ▷ P ∗ ▷ entry_inheritance n true rest := by
  unfold entry_inheritance
  iintro #Hs Hi ⟨%S, >HA, Hbox⟩
  icases iOwn_cmraValid_op $$ [$HA $Hi] with %hv
  have hmember : i ∈ S :=
    (DisjointLeibnizSet.included_iff_subset.mp (auth_both_valid_discrete.mp hv).1)
      i (mem_singleton.mpr rfl)
  have hflag : get? (inheritance_flags S true) i = some true := by
    rw [flag_lookup, ite_eq_left hmember]
  imod iOwn_update_op (auth_update_dealloc DisjointLeibnizSet.localUpdate_dealloc) $$
    [$HA $Hi] with HA
  have hdelete := slice_delete_full (q := true) (P := Pi) (Q := P) (N := inhN) hE hflag
  dsimp [BIBase.laterN, Bool.toNat, Nat.repeat] at hdelete
  imod hdelete $$ [$Hs $Hbox] with ⟨%rest, HP, _, Hbox⟩
  imodintro
  iexists rest
  iframe HP
  inext
  iexists (S \ {i})
  rw [flags_delete]
  iframe HA Hbox

theorem lft_inh_extend (n : IntersectionNames) (P Pi : IProp GF) (E : CoPset)
    (hE : ↑inhN ⊆ E) :
    ⊢ ▷ entry_inheritance n false Pi ={E}=∗ ▷ entry_inheritance n false iprop(P ∗ Pi) ∗
      (∀ Pi' : IProp GF, ▷ entry_inheritance n true Pi' ={E}=∗
        ∃ rest : IProp GF, ▷ P ∗ ▷ entry_inheritance n true rest) := by
  iintro Hentry
  iunfold entry_inheritance at Hentry
  icases Hentry with ⟨%S, >HA, Hbox⟩
  have hinsert := slice_insert_empty (q := true) (N := inhN) (f := inheritance_flags S false)
    (P := Pi) E P
  dsimp [BIBase.laterN, Bool.toNat, Nat.repeat] at hinsert
  imod hinsert $$ Hbox with ⟨%i, %fresh, #Hs, Hbox⟩
  have hnot : i ∉ S := by
    intro hmem
    rw [flag_lookup, ite_eq_left hmem] at fresh
    cases fresh
  have h := auth_update_alloc (DisjointLeibnizSet.localUpdate_alloc_empty_of_disj
    S {i} (disjoint_singleton_left.mpr hnot))
  imod iOwn_update h $$ HA with ⟨HA, Hi⟩
  imodintro
  isplitl [HA Hbox]
  · inext
    unfold entry_inheritance
    iexists ({i} ∪ S)
    rw [flags_insert]
    iframe HA Hbox
  · iintro %Pi' Hfilled
    iapply extract_inheritance n i P Pi' E hE $$ Hs Hi Hfilled

end Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime
