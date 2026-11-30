module

public import Silmaril.Formats.Sqlite.Wal.Defs
import Silmaril.Proofs.Formats.Sqlite.Wal.Recovery
import Silmaril.Proofs.Formats.Sqlite.Wal.Snapshot

/-! Proofs for `Silmaril.Formats.Sqlite.Wal.Thms` about `Snapshot.Coherent`:
in-bounds reads, what recovery says about coherent parameters, the page
overlay stated over `ByteArray.extract`, the image size, and trimming the WAL
at a coherent mark. -/

public section

namespace Silmaril.Proofs.Formats.Sqlite.Wal

open Silmaril.Formats.Sqlite.Wal

/-! ## Bounds -/

theorem headerOk_pageSize_pos {b : ByteArray} {h : Header} (ok : headerOk b h = true) :
    0 < h.pageSize := by
  simp only [headerOk, Bool.and_eq_true] at ok
  rcases Nat.eq_zero_or_pos h.pageSize with z | pos
  · exact absurd (z ▸ ok.1.2) (by decide)
  · exact pos

theorem frameEnd_le_of_count {b : ByteArray} {h : Header} {m : Nat} (count : m ≤ frameCount b h)
    (head : headerSize ≤ b.size) : frameEnd h m ≤ b.size := by
  have := Nat.div_mul_le_self (b.size - headerSize) (frameSize h)
  have := Nat.mul_le_mul_right (frameSize h) count
  simp only [frameEnd, frameCount] at *
  omega

theorem commitPoint_le_count {b : ByteArray} {h : Header} {m : Nat} (c : CommitPoint b h m) :
    m ≤ frameCount b h := by
  rcases c with z | ⟨p, _⟩
  · omega
  · rcases Nat.eq_zero_or_pos m with z | pos
    · omega
    · exact (p m pos (Nat.le_refl _)).2.1

theorem coherent_frameEnd_le {s : Snapshot} (c : s.Coherent) :
    frameEnd s.header s.mark ≤ s.wal.size :=
  frameEnd_le_of_count (commitPoint_le_count c.commit) c.headerBytes

/-! ## Recovery and coherent parameters -/

theorem recover_snapshot_coherent (b : ByteArray) (l : Log) (hl : recover b = .log l)
    (base : ByteArray) (covers : BaseCovers b l.header l.lastCommit (l.snapshot b base).size base) :
    (l.snapshot b base).Coherent := by
  obtain ⟨size, hdr, ok, ver, -, last, -⟩ := recover_log_sound b l hl
  exact ⟨Nat.le_of_lt size, hdr, ok, ver, last.1, covers⟩

theorem coherent_recover {s : Snapshot} (c : s.Coherent) :
    (s.wal.size = headerSize ∧ s.mark = 0 ∧ recover s.wal = .absent) ∨
      ∃ l, recover s.wal = .log l ∧ l.header = s.header ∧ s.mark ≤ l.lastCommit := by
  rcases Nat.lt_or_ge headerSize s.wal.size with gt | le
  · have ok : headerOk s.wal (Header.read s.wal) = true := by rw [← c.headerRead]; exact c.headerOk
    have ver : (Header.read s.wal).version = formatVersion := by rw [← c.headerRead]; exact c.version
    obtain ⟨l, hl⟩ := recover_log_complete s.wal gt ok ver
    obtain ⟨-, hdr, -, -, -, last, -⟩ := recover_log_sound _ _ hl
    have e : l.header = s.header := hdr.trans c.headerRead.symm
    exact .inr ⟨l, hl, e, last.2 _ (e ▸ c.commit)⟩
  · have size : s.wal.size = headerSize := Nat.le_antisymm le c.headerBytes
    have count := commitPoint_le_count c.commit
    have pos := headerOk_pageSize_pos c.headerOk
    have zero : frameCount s.wal s.header = 0 := by
      simp only [frameCount, size, Nat.sub_self, Nat.zero_div]
    exact .inl ⟨size, by omega, (recover_eq_absent_iff _).mpr le⟩

theorem coherent_lastCommit {s : Snapshot} (c : s.Coherent) (gt : headerSize < s.wal.size)
    (last : LastCommit s.wal s.header s.mark) :
    ∃ l, recover s.wal = .log l ∧ s = l.snapshot s.wal s.base := by
  rcases coherent_recover c with ⟨size, -, -⟩ | ⟨l, hl, e, -⟩
  · omega
  · obtain ⟨-, -, -, -, -, last', -⟩ := recover_log_sound _ _ hl
    rw [e] at last'
    have m := lastCommit_unique _ _ _ _ last last'
    refine ⟨l, hl, ?_⟩
    obtain ⟨w, hh, mk, bs⟩ := s
    simp only at e m
    simp only [Log.snapshot, e, m]

/-! ## Page images as byte ranges -/

theorem ofFn_byte_eq_extract (b : ByteArray) (off n : Nat) (bound : off + n ≤ b.size) :
    (⟨Array.ofFn fun i : Fin n => byte b (off + i)⟩ : ByteArray) = b.extract off (off + n) := by
  apply ByteArray.ext
  simp only [ByteArray.data_extract]
  apply Array.ext
  · simp only [Array.size_ofFn, Array.size_extract, ByteArray.size_data]; omega
  · intro i h1 h2
    simp only [Array.getElem_ofFn, Array.getElem_extract, byte]
    rw [getElem?_pos b (off + i) (by simp only [Array.size_ofFn] at h1; omega)]
    simp [ByteArray.getElem_eq_getElem_data]

theorem framePage_eq_extract (b : ByteArray) (h : Header) (k : Nat)
    (bound : frameOffset h k + frameSize h ≤ b.size) :
    framePage b h k =
      b.extract (frameOffset h k + frameHeaderSize) (frameOffset h k + frameSize h) := by
  have e : frameOffset h k + frameSize h = frameOffset h k + frameHeaderSize + h.pageSize := by
    simp only [frameSize]; omega
  rw [e]
  exact ofFn_byte_eq_extract b _ _ (by omega)

theorem basePage_eq_extract (base : ByteArray) (size p : Nat) (lo : 1 ≤ p)
    (bound : p * size ≤ base.size) :
    basePage base size p = some (base.extract ((p - 1) * size) (p * size)) := by
  have e : p * size = (p - 1) * size + size := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel lo]
  simp only [basePage, lo, bound, and_self, ↓reduceIte]
  rw [e]
  exact congrArg some (ofFn_byte_eq_extract base _ _ (by omega))

/-! ## The overlay at a coherent mark -/

theorem exists_last_of_inLog {b : ByteArray} {h : Header} {m p : Nat} (hit : InLog b h m p) :
    ∃ k, 1 ≤ k ∧ k ≤ m ∧ pageNumber b h k = p ∧ ∀ j, k < j → j ≤ m → pageNumber b h j ≠ p := by
  cases e : latest b h m p with
  | none =>
    obtain ⟨k, lo, hi, name⟩ := hit
    exact absurd name ((latest_none_iff b h p m).mp e k lo hi)
  | some k => exact ⟨k, (latest_some_iff b h p k m).mp e⟩

section
variable {s : Snapshot} (c : s.Coherent) {p : Nat}
include c

theorem coherent_page?_frame (lo : 1 ≤ p) (hi : p ≤ s.size) {k : Nat} (lok : 1 ≤ k)
    (hk : k ≤ s.mark) (name : pageNumber s.wal s.header k = p)
    (last : ∀ j, k < j → j ≤ s.mark → pageNumber s.wal s.header j ≠ p) :
    s.page? p = some (s.wal.extract (frameOffset s.header k + frameHeaderSize)
      (frameOffset s.header k + frameSize s.header)) := by
  have found : latest s.wal s.header s.mark p = some k :=
    (latest_some_iff s.wal s.header p k s.mark).mpr ⟨lok, hk, name, last⟩
  have bound := Nat.le_trans (frame_below s.header lok hk) (coherent_frameEnd_le c)
  simp only [Snapshot.page?, found, show ¬ (p = 0 ∨ s.size < p) by omega, ↓reduceIte]
  rw [framePage_eq_extract _ _ _ bound]

theorem coherent_page?_base (lo : 1 ≤ p) (hi : p ≤ s.size)
    (miss : ¬ InLog s.wal s.header s.mark p) :
    s.page? p = some (s.base.extract ((p - 1) * s.header.pageSize) (p * s.header.pageSize)) := by
  have none_ : latest s.wal s.header s.mark p = none :=
    (latest_none_iff s.wal s.header p s.mark).mpr fun j lo' hi' e => miss ⟨j, lo', hi', e⟩
  simp only [Snapshot.page?, none_, show ¬ (p = 0 ∨ s.size < p) by omega, ↓reduceIte]
  exact basePage_eq_extract _ _ _ lo (c.base p lo hi miss)

theorem coherent_page?_size (lo : 1 ≤ p) (hi : p ≤ s.size) :
    ∃ img, s.page? p = some img ∧ img.size = s.header.pageSize := by
  have bound := coherent_frameEnd_le c
  by_cases hit : InLog s.wal s.header s.mark p
  · obtain ⟨k, lok, hk, name, last⟩ := exists_last_of_inLog hit
    have below := Nat.le_trans (frame_below s.header lok hk) bound
    refine ⟨_, coherent_page?_frame c lo hi lok hk name last, ?_⟩
    simp only [ByteArray.size_extract, frameSize, frameHeaderSize] at below ⊢
    omega
  · have cover := c.base p lo hi hit
    have e : p * s.header.pageSize = (p - 1) * s.header.pageSize + s.header.pageSize := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel lo]
    refine ⟨_, coherent_page?_base c lo hi hit, ?_⟩
    simp only [ByteArray.size_extract]
    omega

end

theorem page?_eq_none_iff (s : Snapshot) (p : Nat) (c : s.Coherent) :
    s.page? p = none ↔ p = 0 ∨ s.size < p := by
  constructor
  · intro e
    apply Classical.byContradiction
    intro n
    obtain ⟨img, some_, -⟩ := coherent_page?_size c (p := p) (by omega) (by omega)
    rw [e] at some_; cases some_
  · intro r; simp only [Snapshot.page?, r, ↓reduceIte]

theorem foldlM_pages (f : Nat → Option ByteArray) (size : Nat) :
    ∀ n, (∀ i, i < n → ∃ x, f i = some x ∧ x.size = size) → ∀ acc : ByteArray,
      ∃ out, (List.range n).foldlM (fun acc i => (acc ++ ·) <$> f i) acc = some out ∧
        out.size = acc.size + n * size
  | 0, _, acc => ⟨acc, rfl, by simp⟩
  | n + 1, pages, acc => by
    obtain ⟨out, e, sz⟩ := foldlM_pages f size n (fun i lt => pages i (by omega)) acc
    obtain ⟨x, fx, xs⟩ := pages n (by omega)
    refine ⟨out ++ x, ?_, ?_⟩
    · simp only [List.range_succ, List.foldlM_append, e, List.foldlM_cons, List.foldlM_nil, fx]
      rfl
    · simp only [ByteArray.size_append, sz, xs, Nat.succ_mul]; omega

theorem coherent_image?_size {s : Snapshot} (c : s.Coherent) :
    ∃ img, s.image? = some img ∧ img.size = s.size * s.header.pageSize := by
  obtain ⟨img, e, sz⟩ := foldlM_pages (fun i => s.page? (i + 1)) s.header.pageSize s.size
    (fun i lt => coherent_page?_size c (by omega) (by omega)) ByteArray.empty
  exact ⟨img, e, by simpa using sz⟩

/-! ## Trimming at a coherent mark -/

theorem lastCommit_le_validFrames_aux {b : ByteArray} {l : Log} (hl : recover b = .log l) :
    l.lastCommit ≤ l.validFrames := by
  have ⟨_, _, _, _, maxPrefix, last, _⟩ := recover_log_sound b l hl
  exact last.1.elim (by omega) fun ⟨p, _⟩ => Nat.le_of_not_lt fun lt => maxPrefix.2 (p _ (by omega) lt)

theorem header_read_agree {b b' : ByteArray} (agree : AgreeBelow b b' headerSize) :
    Header.read b' = Header.read b := by
  simp only [Header.read, be32_agree agree 0 (by simp [headerSize]),
    be32_agree agree 4 (by simp [headerSize]), be32_agree agree 8 (by simp [headerSize]),
    be32_agree agree 12 (by simp [headerSize]), be32_agree agree 16 (by simp [headerSize]),
    be32_agree agree 20 (by simp [headerSize]), be32_agree agree 24 (by simp [headerSize]),
    be32_agree agree 28 (by simp [headerSize])]

section
variable {s : Snapshot} (c : s.Coherent)
include c

theorem trimmed_agree : AgreeBelow s.wal s.trimmed.wal (frameEnd s.header s.mark) :=
  fun _ lt => (byte_extract s.wal (coherent_frameEnd_le c) lt).symm

theorem trimmed_size : s.trimmed.wal.size = frameEnd s.header s.mark := by
  have := coherent_frameEnd_le c
  simp only [Snapshot.trimmed, ByteArray.size_extract]
  omega

theorem trimmed_frameCount :
    frameCount s.trimmed.wal s.header = s.mark ∧ partialBytes s.trimmed.wal s.header = 0 := by
  have pos : 0 < frameSize s.header := by
    have := headerOk_pageSize_pos c.headerOk; simp only [frameSize]; omega
  simp only [frameCount, partialBytes, trimmed_size c, frameEnd, Nat.add_sub_cancel_left]
  exact ⟨Nat.mul_div_cancel _ pos, Nat.mul_mod_left _ _⟩

/-- Coherence depends only on the WAL bytes below the mark's frame end. -/
theorem coherent_of_agree (w : ByteArray) (agree : AgreeBelow s.wal w (frameEnd s.header s.mark))
    (bound : frameEnd s.header s.mark ≤ w.size) : ({ s with wal := w } : Snapshot).Coherent := by
  have agreeHead : AgreeBelow s.wal w headerSize :=
    fun i lt => agree i (by simp only [frameEnd]; omega)
  have fpos : 0 < frameSize s.header := by
    have := headerOk_pageSize_pos c.headerOk; simp only [frameSize]; omega
  have count : s.mark ≤ frameCount w s.header := by
    simp only [frameCount, frameEnd] at bound ⊢
    exact (Nat.le_div_iff_mul_le fpos).mpr (by omega)
  have read : Header.read w = s.header := by rw [header_read_agree agreeHead, c.headerRead]
  have commit : CommitPoint w s.header s.mark := by
    rcases Nat.eq_zero_or_pos s.mark with z | pos
    · exact .inl z
    · obtain ⟨p, commit⟩ := c.commit.resolve_left (by omega)
      refine .inr ⟨fun k lo hi => frameValid_agree agree hi (by omega) (p k lo hi), ?_⟩
      simp only [IsCommit] at commit ⊢
      rw [← commitSize_agree agree pos (Nat.le_refl _)]; exact commit
  have sizeEq : ({ s with wal := w } : Snapshot).size = s.size :=
    (snapshot_size_agree s { s with wal := w } rfl rfl rfl agree).symm
  refine ⟨show headerSize ≤ w.size by simp only [frameEnd] at bound; omega, read.symm, ?_,
    c.version, commit, ?_⟩
  · have ok := c.headerOk
    simp only [headerOk, headerSum] at ok ⊢
    rw [← checksum_agree agreeHead _ 3 0 _ (by simp only [headerSize]; omega)]
    exact ok
  · intro p lo hi miss
    refine c.base p lo (by rw [← sizeEq]; exact hi) fun ⟨k, lok, hk, name⟩ => miss ⟨k, lok, hk, ?_⟩
    show pageNumber w s.header k = p
    rw [← pageNumber_agree agree lok hk]; exact name

theorem trimmed_coherent : s.trimmed.Coherent :=
  coherent_of_agree c _ (trimmed_agree c) (Nat.le_of_eq (trimmed_size c).symm)

theorem trimmed_page? (p : Nat) : s.trimmed.page? p = s.page? p :=
  (snapshot_page?_agree s s.trimmed rfl rfl rfl (trimmed_agree c) p).symm

theorem trimmed_image? : s.trimmed.image? = s.image? :=
  (snapshot_image?_agree s s.trimmed rfl rfl rfl (trimmed_agree c)).symm

theorem recover_trimmed (pos : 0 < s.mark) :
    ∃ l, recover s.trimmed.wal = .log l ∧ l.header = s.header ∧ l.validFrames = s.mark ∧
      l.lastCommit = s.mark ∧ l.tail s.trimmed.wal = ⟨0, .endOfFile, 0, 0⟩ := by
  have c' := trimmed_coherent c
  have ⟨count, torn⟩ := trimmed_frameCount c
  rcases coherent_recover c' with ⟨-, z, -⟩ | ⟨l, hl, e, le⟩
  · exact absurd z (by simp only [Snapshot.trimmed]; omega)
  · have e' : l.header = s.header := e
    have le' : s.mark ≤ l.lastCommit := le
    obtain ⟨-, -, -, -, maxPrefix, -, -⟩ := recover_log_sound _ _ hl
    have lc := lastCommit_le_validFrames_aux hl
    have vf : l.validFrames ≤ s.mark := by
      rcases Nat.eq_zero_or_pos l.validFrames with z | vpos
      · omega
      · have := (maxPrefix.1 _ vpos (Nat.le_refl _)).2.1
        rw [e', count] at this
        exact this
    have v : l.validFrames = s.mark := by omega
    have m : l.lastCommit = s.mark := by omega
    refine ⟨l, hl, e', v, m, ?_⟩
    simp [Log.tail, e', v, m, count, torn]

end

end Silmaril.Proofs.Formats.Sqlite.Wal
