module
public import Silmaril.Formats.Sqlite.Integrity.Ownership.Defs
import Silmaril.Proofs.Formats.Sqlite.Integrity.Ownership.Scan
import Silmaril.Proofs.Formats.Sqlite.Integrity.Ownership.Exact
import Silmaril.Proofs.Formats.Sqlite.Integrity.Ownership.Freelist

/-! # Global page ownership: theorems

The scan is exact for the declarative rule (`scan_eq_nil_iff`), and each of
its four diagnostic classes is characterized by the claims alone
(`mem_scan_*`). `Exact` is equivalently a permutation of the unreserved pages
(`exact_iff_perm`) and gives every unreserved page exactly one owner
(`Exact.owner_exists`, `Exact.owner_unique`). The landed freelist parser
yields an exclusive, in-bounds, unreserved freelist claim in which every
parsed trunk's leaves are claimed (`freelist?_claim`). -/
public section
namespace Silmaril.Formats.Sqlite.Integrity.Ownership

open Silmaril.Formats.Sqlite

/-! ## Reserved pages -/

/-- The lock-byte page is never a pointer-map page (`ptrmapPageno` skips it,
line 73798), so stock's pre-marked lock page never reads as "pointer map
referenced". -/
theorem lockPage_not_pointerMap (frame : Frame) : frame.pointerMap frame.lockPage = false :=
  Proofs.Formats.Sqlite.Integrity.Ownership.lockPage_not_pointerMap frame

/-! ## Each diagnostic, exactly -/

/-- "invalid page number": a claimed page outside `1..pageCount`. -/
theorem mem_scan_invalidPage (frame : Frame) (claims : Claims) (page : Nat) :
    .invalidPage page ∈ scan frame claims ↔
      page ∈ claims.pages ∧ (page = 0 ∨ frame.pageCount < page) :=
  Proofs.Formats.Sqlite.Integrity.Ownership.mem_scan frame claims (.invalidPage page)

/-- "2nd reference": an in-bounds page claimed twice, by any roles (including
the same role across two trees or chains), or the lock-byte page claimed at
all. -/
theorem mem_scan_secondReference (frame : Frame) (claims : Claims) (page : Nat) :
    .secondReference page ∈ scan frame claims ↔ frame.InBounds page ∧
      (2 ≤ claims.pages.count page ∨ (page = frame.lockPage ∧ page ∈ claims.pages)) :=
  Proofs.Formats.Sqlite.Integrity.Ownership.mem_scan frame claims (.secondReference page)

/-- "never used": an unreserved page in bounds that nothing claims. -/
theorem mem_scan_neverUsed (frame : Frame) (claims : Claims) (page : Nat) :
    .neverUsed page ∈ scan frame claims ↔
      frame.InBounds page ∧ ¬ frame.Reserved page ∧ page ∉ claims.pages :=
  Proofs.Formats.Sqlite.Integrity.Ownership.mem_scan frame claims (.neverUsed page)

/-- "pointer map referenced": a claimed pointer-map page. -/
theorem mem_scan_pointerMapReferenced (frame : Frame) (claims : Claims) (page : Nat) :
    .pointerMapReferenced page ∈ scan frame claims ↔
      frame.InBounds page ∧ frame.pointerMap page = true ∧ page ∈ claims.pages :=
  Proofs.Formats.Sqlite.Integrity.Ownership.mem_scan frame claims (.pointerMapReferenced page)

/-! ## Exactness -/

/-- The scan reports nothing exactly when ownership is complete and exclusive. -/
theorem scan_eq_nil_iff (frame : Frame) (claims : Claims) :
    scan frame claims = [] ↔ Exact frame claims :=
  Proofs.Formats.Sqlite.Integrity.Ownership.scan_eq_nil_iff frame claims

instance (frame : Frame) (claims : Claims) : Decidable (Exact frame claims) :=
  decidable_of_iff _ (scan_eq_nil_iff frame claims)

/-- `Exact` as a permutation: the claimed pages are the unreserved pages of
`1..pageCount`, each once. -/
theorem exact_iff_perm (frame : Frame) (claims : Claims) :
    Exact frame claims ↔ claims.pages.Perm frame.unreserved :=
  Proofs.Formats.Sqlite.Integrity.Ownership.exact_iff_perm frame claims

theorem Exact.owner_exists {frame : Frame} {claims : Claims} (exact : Exact frame claims)
    {page : Nat} (bounds : frame.InBounds page) (free : ¬ frame.Reserved page) :
    ∃ claim ∈ claims.entries, claim.page = page :=
  Proofs.Formats.Sqlite.Integrity.Ownership.Exact.owner_exists exact bounds free

/-- At most one claim per page: two claims on one page are the same claim
(same role, same tree root or chain cell). -/
theorem Exact.owner_unique {frame : Frame} {claims : Claims} (exact : Exact frame claims)
    {a b : Claim} (ma : a ∈ claims.entries) (mb : b ∈ claims.entries) (same : a.page = b.page) :
    a = b :=
  Proofs.Formats.Sqlite.Integrity.Ownership.Exact.owner_unique exact ma mb same

/-! ## Verdicts -/

theorem classify_owned_iff (frame : Frame) (claims : Claims) :
    classify frame claims = .owned ↔
      frame.Admitted ∧ frame.header.autoVacuum = false ∧ Exact frame claims :=
  Proofs.Formats.Sqlite.Integrity.Ownership.classify_owned_iff frame claims

/-- `invalid` carries exactly the scan's diagnostics, and only when ownership
fails in an admitted frame, auto-vacuum or not. -/
theorem classify_invalid_iff (frame : Frame) (claims : Claims) (diagnostics : List Diagnostic) :
    classify frame claims = .invalid diagnostics ↔
      frame.Admitted ∧ diagnostics = scan frame claims ∧ ¬ Exact frame claims :=
  Proofs.Formats.Sqlite.Integrity.Ownership.classify_invalid_iff frame claims diagnostics

/-- `unsupported` is never a disguised `invalid`: either the frame is not
admitted, or ownership holds in an auto-vacuum file. -/
theorem classify_unsupported_iff (frame : Frame) (claims : Claims) (gap : Gap) :
    classify frame claims = .unsupported gap ↔
      (gap = .geometry ∧ ¬ frame.Admitted) ∨
      (gap = .pointerMapEntries ∧ frame.Admitted ∧ frame.header.autoVacuum = true ∧
        Exact frame claims) :=
  Proofs.Formats.Sqlite.Integrity.Ownership.classify_unsupported_iff frame claims gap

/-! ## The landed freelist parser -/

/-- What `File.freelist?` returns is a sound freelist claim: its pages are
distinct, in `2..pageCount` and unreserved; there are `freelistCount` of
them; every leaf listed on a parsed trunk is claimed as a freelist leaf
(trunk-to-leaf completeness), and every claimed leaf is listed on one of the
trunks. -/
theorem freelist?_claim (image : File.Image) (freelist : File.Freelist)
    (h : File.freelist? image = some freelist) :
    (freelist.trunks ++ freelist.leaves).Nodup ∧
    (∀ page ∈ freelist.trunks ++ freelist.leaves,
      2 ≤ page ∧ page ≤ image.pageCount ∧ ¬ (Frame.ofImage image).Reserved page) ∧
    freelist.trunks.length + freelist.leaves.length = image.header.freelistCount ∧
    (∀ t ∈ freelist.trunks, ∃ trunk, File.parseFreelistTrunk? image t = some trunk ∧
      ∀ leaf ∈ trunk.leaves.toList, leaf ∈ freelist.leaves) ∧
    (∀ leaf ∈ freelist.leaves, ∃ t ∈ freelist.trunks, ∃ trunk,
      File.parseFreelistTrunk? image t = some trunk ∧ leaf ∈ trunk.leaves.toList) := by
  obtain ⟨⟨nodup, ownable, complete, sound⟩, count⟩ :=
    Proofs.Formats.Sqlite.Integrity.Ownership.freelist?_spec image freelist h
  exact ⟨nodup, ownable, count, complete, sound⟩

end Silmaril.Formats.Sqlite.Integrity.Ownership
