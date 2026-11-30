module
public import Silmaril.Formats.Sqlite.Integrity.Ownership.Defs
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic

/-! What the landed freelist parser `File.freelist?` guarantees about the
pages it returns, as an ownership claim. -/
public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity.Ownership

open Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity.Ownership

/-- A page the freelist may own: in `2..pageCount` and not reserved. -/
@[expose] def Ownable (image : File.Image) (page : Nat) : Prop :=
  2 ≤ page ∧ page ≤ image.pageCount ∧ ¬ (Frame.ofImage image).Reserved page

theorem page?_le (image : File.Image) (number : Nat) (view : File.View)
    (h : image.page? number = some view) : number ≤ image.pageCount := by
  unfold File.Image.page? at h
  split at h
  · simp at h
  · rename_i c; simp at c; omega

theorem usablePage?_le (image : File.Image) (number : Nat) (view : File.View)
    (h : image.usablePage? number = some view) : number ≤ image.pageCount := by
  unfold File.Image.usablePage? at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨page, hp, _⟩ := h
  exact page?_le image number page hp

theorem parseFreelistTrunk?_spec (image : File.Image) (number : Nat) (trunk : File.FreelistTrunk)
    (h : File.parseFreelistTrunk? image number = some trunk) :
    Ownable image number ∧ (∀ leaf ∈ trunk.leaves.toList, Ownable image leaf) := by
  unfold File.parseFreelistTrunk? at h
  split at h
  · simp at h
  rename_i gate
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, Bool.not_eq_true] at gate
  obtain ⟨⟨two, lock⟩, pm⟩ := gate
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨page, hpage, next, _, count, _, h⟩ := h
  have le := usablePage?_le image number page hpage
  split at h
  · simp at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨leaves, _, h⟩ := h
  split at h
  · simp at h
  rename_i bad
  simp only [Option.some.injEq] at h
  subst h
  have ownable : Ownable image number := by
    refine ⟨by omega, le, ?_⟩
    rintro (r | r)
    · exact lock r
    · simp [Frame.ofImage, Frame.pointerMap] at r; simp [r] at pm
  refine ⟨ownable, fun leaf mem => ?_⟩
  simp only [List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_exists,
    not_and, not_or, Bool.not_eq_true] at bad
  obtain ⟨⟨⟨⟨lo, hi⟩, _⟩, lk⟩, lpm⟩ := bad leaf mem
  refine ⟨by omega, by omega, ?_⟩
  rintro (r | r)
  · exact lk r
  · simp [Frame.ofImage, Frame.pointerMap] at r; simp [r] at lpm

/-- The accumulator invariant of `File.freelistAux?`: pages distinct and
ownable, every trunk's listed leaves recorded, every leaf listed by a trunk. -/
structure FreeInv (image : File.Image) (trunks leaves : List Nat) : Prop where
  nodup : (trunks ++ leaves).Nodup
  ownable : ∀ page ∈ trunks ++ leaves, Ownable image page
  complete : ∀ t ∈ trunks, ∃ trunk, File.parseFreelistTrunk? image t = some trunk ∧
    ∀ leaf ∈ trunk.leaves.toList, leaf ∈ leaves
  sound : ∀ leaf ∈ leaves, ∃ t ∈ trunks, ∃ trunk,
    File.parseFreelistTrunk? image t = some trunk ∧ leaf ∈ trunk.leaves.toList

theorem FreeInv.reverse {image : File.Image} {trunks leaves : List Nat}
    (inv : FreeInv image trunks leaves) : FreeInv image trunks.reverse leaves.reverse where
  nodup := by
    have : (trunks.reverse ++ leaves.reverse).Perm (trunks ++ leaves) :=
      (List.reverse_perm _).append (List.reverse_perm _)
    exact this.nodup_iff.mpr inv.nodup
  ownable page mem := inv.ownable page (by simpa using mem)
  complete t mem := by
    obtain ⟨trunk, h, sub⟩ := inv.complete t (by simpa using mem)
    exact ⟨trunk, h, fun leaf m => by simpa using sub leaf m⟩
  sound leaf mem := by
    obtain ⟨t, mt, rest⟩ := inv.sound leaf (by simpa using mem)
    exact ⟨t, by simpa using mt, rest⟩

theorem freelistAux?_inv (image : File.Image) :
    ∀ (fuel number : Nat) (trunks leaves : List Nat) (result : File.Freelist),
      FreeInv image trunks leaves →
      File.freelistAux? image fuel number trunks leaves = some result →
      FreeInv image result.trunks result.leaves
  | _, 0, trunks, leaves, result, inv, h => by
    simp only [File.freelistAux?, Option.some.injEq] at h
    subst h; exact inv.reverse
  | 0, _+1, _, _, _, _, h => by simp [File.freelistAux?] at h
  | fuel+1, number+1, trunks, leaves, result, inv, h => by
    simp only [File.freelistAux?] at h
    split at h
    · simp at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨trunk, ht, h⟩ := h
    split at h
    · simp at h
    rename_i nd
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at nd
    refine freelistAux?_inv image fuel _ _ _ result ?_ h
    obtain ⟨own, leafOwn⟩ := parseFreelistTrunk?_spec image _ trunk ht
    have perm : (((number + 1) :: trunks) ++ (trunk.leaves.toList.reverse ++ leaves)).Perm
        (trunk.leaves.toList ++ (number + 1) :: trunks ++ leaves) := by
      rw [List.perm_iff_count]; intro a
      simp only [List.cons_append, List.append_assoc, List.count_append, List.count_cons,
        List.count_reverse]
      omega
    refine ⟨perm.nodup_iff.mpr nd, fun page mem => ?_, fun t mem => ?_, fun leaf mem => ?_⟩
    · simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_reverse] at mem
      rcases mem with rfl | m | m | m
      · exact own
      · exact inv.ownable page (List.mem_append_left _ m)
      · exact leafOwn page m
      · exact inv.ownable page (List.mem_append_right _ m)
    · rcases List.mem_cons.mp mem with rfl | m
      · exact ⟨trunk, ht, fun leaf m => List.mem_append_left _ (List.mem_reverse.mpr m)⟩
      · obtain ⟨tr, h, sub⟩ := inv.complete t m
        exact ⟨tr, h, fun leaf m => List.mem_append_right _ (sub leaf m)⟩
    · rcases List.mem_append.mp mem with m | m
      · exact ⟨number + 1, List.mem_cons_self, trunk, ht, List.mem_reverse.mp m⟩
      · obtain ⟨t, mt, rest⟩ := inv.sound leaf m
        exact ⟨t, List.mem_cons_of_mem _ mt, rest⟩

theorem freelist?_spec (image : File.Image) (freelist : File.Freelist)
    (h : File.freelist? image = some freelist) :
    FreeInv image freelist.trunks freelist.leaves ∧
      freelist.trunks.length + freelist.leaves.length = image.header.freelistCount := by
  unfold File.freelist? at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨result, hr, h⟩ := h
  split at h
  · rename_i count
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨freelistAux?_inv image _ _ [] [] result ⟨by simp, by simp, by simp, by simp⟩ hr, ?_⟩
    simpa using count
  · simp at h

end Silmaril.Proofs.Formats.Sqlite.Integrity.Ownership
