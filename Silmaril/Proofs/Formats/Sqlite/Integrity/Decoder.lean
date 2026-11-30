module
public import Silmaril.Formats.Sqlite.Integrity.Decoder.Defs
import Silmaril.Proofs.Formats.Sqlite.Integrity.Layout
import Silmaril.Proofs.Formats.Sqlite.Integrity.Check

/-! # Completeness of the reference decoder

`decode?` returns every database a file realizes, provided the header page
count passes the decoder's allocation guard. Each field of `Realizes` is
exactly the read the decoder performs, so the proofs follow the decoder
step by step. -/
public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity

private theorem mapM_some {α β : Type} {f : α → Option β} {g : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = some (g x)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.mapM_cons, h x List.mem_cons_self,
      mapM_some fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

private theorem map_range_getElem {α : Type} (l : List α) :
    (List.range l.length).attach.map (fun i => l[i.1]'(List.mem_range.mp i.2)) = l := by
  apply List.ext_getElem (by simp)
  intro i _ _
  simp

theorem decodeHeader?_of_headerAt {file : Bytes} {header : Header} (h : HeaderAt file header) :
    decodeHeader? file = some header := by
  simp only [decodeHeader?, h.pageSizeField, h.writeVersion, h.readVersion, h.reserved,
    h.changeCounter, h.pageCount, h.freelistTrunk, h.freelistCount, h.schemaFormat,
    h.largestRoot, h.encoding, h.incrementalVacuum, h.versionValidFor]
  rfl

private theorem cellAt_offset (usable : File.View) (kind : LeafKind) (usableSize offset : Nat) :
    (cellAt usable kind usableSize offset).offset = offset := by
  unfold cellAt
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

theorem decodeLeaf?_of_leafAt {page : File.View} {usableSize number : Nat} {leaf : Leaf}
    (h : LeafAt page usableSize number leaf) :
    decodeLeaf? page usableSize number leaf.kind = some leaf := by
  have offsets : (List.range leaf.cells.length).mapM
      (fun i => page.be? (headerOffset number + 8 + 2 * i) 2) =
      some ((List.range leaf.cells.length).map fun i => (leaf.cells[i]?.map Cell.offset).getD 0) :=
    mapM_some fun i hi => by
      have hi := List.mem_range.mp hi
      rw [(h.cells i hi).1, List.getElem?_eq_getElem hi]
      rfl
  have cells : ((List.range leaf.cells.length).map fun i =>
      (leaf.cells[i]?.map Cell.offset).getD 0).map
        (cellAt (usablePrefix page usableSize) leaf.kind usableSize) = leaf.cells := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some]
    exact (h.cells i hi).2.symm
  simp only [decodeLeaf?, h.firstFreeblock, h.cellCount, h.contentStart, h.fragmented,
    offsets, cells, Option.bind_eq_bind, Option.bind_some]
  obtain ⟨kind, free, start, frag, cs, tail, unalloc⟩ := leaf
  simp only [Option.pure_def, Option.some.injEq, Leaf.mk.injEq, true_and]
  exact ⟨h.reservedTail.symm, h.unallocated.symm⟩

private theorem pageType?_eq_some {file : Bytes} {header : Header} {number byte : Nat}
    (h : pageType? file header number = some byte) :
    ∃ page b, pageView? file header number = some page ∧
      page.get? (headerOffset number) = some b ∧ b.toNat = byte := by
  unfold pageType? at h
  cases hp : pageView? file header number with
  | none => rw [hp] at h; cases h
  | some page =>
    rw [hp, Option.bind_some] at h
    cases hb : page.get? (headerOffset number) with
    | none => rw [hb] at h; cases h
    | some b => rw [hb, Option.map_some, Option.some.injEq] at h; exact ⟨page, b, rfl, hb, h⟩

theorem decodePage?_of_pageAt {file : Bytes} {header : Header} {number : Nat} {page : Page}
    (h : PageAt file header number page) : decodePage? file header number = some page := by
  cases page with
  | absent =>
    unfold PageAt pageType? at h
    unfold decodePage?
    cases hp : pageView? file header number with
    | none => rfl
    | some view =>
      rw [hp, Option.bind_some] at h
      cases hb : view.get? (headerOffset number) with
      | none => simp only [hb]
      | some b => rw [hb] at h; cases h
  | interior kind =>
    unfold PageAt at h
    obtain ⟨view, b, hp, hb, hbyte⟩ := pageType?_eq_some h
    unfold decodePage?
    rw [hp]
    simp only [hb]
    cases kind <;> simp_all [LeafKind.interiorTypeByte]
  | other byte =>
    unfold PageAt at h
    obtain ⟨hty, hnot⟩ := h
    obtain ⟨view, b, hp, hb, hbyte⟩ := pageType?_eq_some hty
    unfold decodePage?
    rw [hp]
    simp only [hb]
    subst hbyte
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    obtain ⟨h2, h5, h10, h13⟩ := hnot
    simp [h2, h5, h10, h13]
  | leaf leaf =>
    obtain ⟨view, hp, hleaf⟩ := h
    simp only [Option.mem_def] at hp
    unfold decodePage?
    rw [hp]
    simp only [hleaf.type]
    have := decodeLeaf?_of_leafAt hleaf
    cases hk : leaf.kind <;> rw [hk] at this <;> simp [LeafKind.typeByte, this]

private theorem decode?_eq (file : Bytes) :
    decode? file = (decodeHeader? file).bind fun header =>
      if header.pageCount ≤ file.length / 512 + 1 then
        ((List.range header.pageCount).mapM fun i => decodePage? file header (i + 1)).map
          fun pages => ⟨header, file.length, pages⟩
      else none := by
  unfold decode?
  cases decodeHeader? file with
  | none => rfl
  | some header =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    by_cases g : header.pageCount ≤ file.length / 512 + 1
    · simp only [g, ↓reduceIte, guard, Option.pure_def, Option.bind_some]
      cases ((List.range header.pageCount).mapM fun i => decodePage? file header (i + 1)) <;> rfl
    · simp [g, guard, failure]

private theorem mem_zipIdx_one {α : Type} (l : List α) (i : Nat) (h : i < l.length) :
    (l[i], i + 1) ∈ l.zipIdx 1 := by
  rw [List.mem_zipIdx_iff_le_and_getElem?_sub]
  simp [h]

theorem decode?_of_realizes {file : Bytes} {db : Database} (h : Realizes file db)
    (guard : PageCountGuard file db.header) : decode? file = some db := by
  rw [decode?_eq, decodeHeader?_of_headerAt h.header, Option.bind_some]
  simp only [show db.header.pageCount ≤ file.length / 512 + 1 from guard, ↓reduceIte]
  have pages : ((List.range db.header.pageCount).mapM fun i => decodePage? file db.header (i + 1)) =
      some ((List.range db.header.pageCount).map fun i => (db.pages[i]?).getD .absent) :=
    mapM_some fun i hi => by
      have hi : i < db.pages.length := h.pageCount ▸ List.mem_range.mp hi
      rw [List.getElem?_eq_getElem hi, Option.getD_some]
      exact decodePage?_of_pageAt (h.pages _ (mem_zipIdx_one db.pages i hi))
  rw [pages, Option.map_some]
  obtain ⟨header, length, ps⟩ := db
  simp only [Option.some.injEq, Database.mk.injEq, true_and]
  refine ⟨h.fileLength.symm, ?_⟩
  have hc : header.pageCount = ps.length := h.pageCount.symm
  rw [hc]
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.length_map, List.length_range] at hi
  simp [List.getElem?_eq_getElem hi]

theorem decode?_eq_none_of_realizes {file : Bytes} {db : Database} (h : Realizes file db)
    (guard : ¬ PageCountGuard file db.header) : decode? file = none := by
  rw [decode?_eq, decodeHeader?_of_headerAt h.header, Option.bind_some]
  simp only [show ¬ db.header.pageCount ≤ file.length / 512 + 1 from guard, ↓reduceIte]

theorem pageCountGuard_of_geometry {file : Bytes} {header : Header}
    (h : header.GeometryValid file.length) : PageCountGuard file header := by
  obtain ⟨k, hk, -, hsize⟩ := h.pageSize
  have size : 512 ≤ header.pageSize := by
    rw [hsize]; exact (Nat.pow_le_pow_right (by decide) hk : 2 ^ 9 ≤ 2 ^ k)
  have : header.pageCount * 512 ≤ file.length :=
    Nat.le_trans (Nat.mul_le_mul_left _ size) h.inFile
  have := (Nat.le_div_iff_mul_le (by decide)).mpr this
  unfold PageCountGuard; omega

theorem checkFile_decode {profile : Profile} {policy : Policy} {interp : Interpretation}
    {file : Bytes} {db : Database} (h : Realizes file db) (guard : PageCountGuard file db.header) :
    checkFile decode? profile policy interp file = .checked (check profile policy interp db) := by
  unfold checkFile
  rw [decode?_of_realizes h guard]
  simp [h]

theorem checkFile_decode_iff {profile : Profile} {policy : Policy} {interp : Interpretation}
    {file : Bytes} {verdict : Verdict} :
    checkFile decode? profile policy interp file = .checked verdict ↔
      ∃ db, Realizes file db ∧ PageCountGuard file db.header ∧
        check profile policy interp db = verdict := by
  constructor
  · intro hc
    obtain ⟨⟨db, hr⟩, hall⟩ := checkFile_checked hc
    refine ⟨db, hr, ?_, hall db hr⟩
    by_contra hg
    unfold checkFile at hc
    rw [decode?_eq_none_of_realizes hr hg] at hc
    cases hc
  · rintro ⟨db, hr, hg, hv⟩
    rw [checkFile_decode hr hg, hv]

theorem checkFile_decode_undecoded_iff {profile : Profile} {policy : Policy}
    {interp : Interpretation} {file : Bytes} :
    checkFile decode? profile policy interp file = .undecoded ↔
      ∀ db, Realizes file db → ¬ PageCountGuard file db.header := by
  constructor
  · intro hu db hr hg
    rw [checkFile_decode hr hg] at hu
    cases hu
  · intro hall
    cases hc : checkFile decode? profile policy interp file with
    | undecoded => rfl
    | checked verdict =>
      obtain ⟨db, hr, hg, -⟩ := checkFile_decode_iff.mp hc
      exact absurd hg (hall db hr)

theorem spec_geometry {profile : Profile} {policy : Policy} {interp : Interpretation}
    {db : Database} (h : profile.Spec policy interp db) :
    db.header.GeometryValid db.fileLength := by
  cases profile
  · exact h.physical.geometry
  · exact h.quick.physical.geometry

theorem checkFile_decode_pass_iff {profile : Profile} {policy : Policy}
    {interp : Interpretation} {file : Bytes} :
    checkFile decode? profile policy interp file = .checked .pass ↔
      ∃ db, Realizes file db ∧ profile.Spec policy interp db := by
  constructor
  · intro hc
    obtain ⟨⟨db, hr⟩, hall⟩ := checkFile_checked hc
    exact ⟨db, hr, (check_pass_iff profile policy interp db).mp (hall db hr)⟩
  · rintro ⟨db, hr, hs⟩
    have geometry := spec_geometry hs
    rw [hr.fileLength] at geometry
    rw [checkFile_decode hr (pageCountGuard_of_geometry geometry),
      (check_pass_iff profile policy interp db).mpr hs]

end Silmaril.Proofs.Formats.Sqlite.Integrity
