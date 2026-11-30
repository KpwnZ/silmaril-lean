module
public import Silmaril.Formats.Sqlite.Integrity.Ownership.Defs
import Silmaril.Proofs.Formats.Sqlite.Integrity.Ownership.Scan
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic

/-! Consequences of `Exact` and the classifier's verdicts. -/
public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity.Ownership

open Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity.Ownership

theorem mem_unreserved (frame : Frame) (page : Nat) :
    page ∈ frame.unreserved ↔ frame.InBounds page ∧ ¬ frame.Reserved page := by
  simp only [Frame.unreserved, List.mem_filter, List.mem_range'_1, Frame.InBounds,
    Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨lo, hi⟩, r⟩; exact ⟨⟨lo, by omega⟩, r⟩
  · rintro ⟨⟨lo, hi⟩, r⟩; exact ⟨⟨lo, by omega⟩, r⟩

theorem exact_iff_perm (frame : Frame) (claims : Claims) :
    Exact frame claims ↔ claims.pages.Perm frame.unreserved := by
  have nd : frame.unreserved.Nodup :=
    (List.nodup_range' (s := 1) (n := frame.pageCount)).filter _
  constructor
  · intro exact
    rw [List.perm_ext_iff_of_nodup exact.exclusive nd]
    intro page
    rw [mem_unreserved]
    exact ⟨fun m => ⟨exact.inBounds page m, exact.unreserved page m⟩,
      fun ⟨b, r⟩ => exact.complete page b r⟩
  · intro perm
    have mem := fun page => (perm.mem_iff (a := page)).trans (mem_unreserved frame page)
    exact ⟨fun page m => ((mem page).mp m).1, perm.nodup_iff.mpr nd,
      fun page m => ((mem page).mp m).2, fun page b r => (mem page).mpr ⟨b, r⟩⟩

theorem Exact.owner_unique {frame : Frame} {claims : Claims} (exact : Exact frame claims)
    {a b : Claim} (ma : a ∈ claims.entries) (mb : b ∈ claims.entries) (same : a.page = b.page) :
    a = b :=
  List.inj_on_of_nodup_map exact.exclusive ma mb same

theorem Exact.owner_exists {frame : Frame} {claims : Claims} (exact : Exact frame claims)
    {page : Nat} (bounds : frame.InBounds page) (free : ¬ frame.Reserved page) :
    ∃ claim ∈ claims.entries, claim.page = page := by
  have := exact.complete page bounds free
  simpa [Claims.pages] using this

theorem classify_owned_iff (frame : Frame) (claims : Claims) :
    classify frame claims = .owned ↔
      frame.Admitted ∧ frame.header.autoVacuum = false ∧ Exact frame claims := by
  rw [← scan_eq_nil_iff]
  unfold classify
  by_cases adm : frame.Admitted
  · simp only [adm, not_true_eq_false, ↓reduceIte, true_and]
    cases h : scan frame claims with
    | nil => cases frame.header.autoVacuum <;> simp
    | cons d ds => simp
  · simp [adm]

theorem classify_invalid_iff (frame : Frame) (claims : Claims) (diagnostics : List Diagnostic) :
    classify frame claims = .invalid diagnostics ↔
      frame.Admitted ∧ diagnostics = scan frame claims ∧ ¬ Exact frame claims := by
  rw [← scan_eq_nil_iff]
  unfold classify
  by_cases adm : frame.Admitted
  · simp only [adm, not_true_eq_false, ↓reduceIte, true_and]
    cases h : scan frame claims with
    | nil => cases frame.header.autoVacuum <;> simp
    | cons d ds => simp [eq_comm]
  · simp [adm]

theorem classify_unsupported_iff (frame : Frame) (claims : Claims) (gap : Gap) :
    classify frame claims = .unsupported gap ↔
      (gap = .geometry ∧ ¬ frame.Admitted) ∨
      (gap = .pointerMapEntries ∧ frame.Admitted ∧ frame.header.autoVacuum = true ∧
        Exact frame claims) := by
  rw [← scan_eq_nil_iff]
  unfold classify
  by_cases adm : frame.Admitted
  · simp only [adm, not_true_eq_false, ↓reduceIte, true_and]
    cases h : scan frame claims with
    | nil => cases frame.header.autoVacuum <;> cases gap <;> simp
    | cons d ds => simp
  · cases gap <;> simp [adm]

end Silmaril.Proofs.Formats.Sqlite.Integrity.Ownership
