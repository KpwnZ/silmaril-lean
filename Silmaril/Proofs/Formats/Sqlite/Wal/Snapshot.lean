module

public import Silmaril.Formats.Sqlite.Wal.Defs
import Silmaril.Proofs.Formats.Sqlite.Wal.Recovery

/-! Proofs for `Silmaril.Formats.Sqlite.Wal.Thms`: the latest-frame search,
dependence of frames `1..m` and of snapshots at mark `m` on the first
`frameEnd m` bytes only, and recovery of a WAL truncated after its last
commit. -/

public section

namespace Silmaril.Proofs.Formats.Sqlite.Wal

open Silmaril.Formats.Sqlite.Wal

/-! ## Latest frame of a page -/

theorem latest_some_iff (b : ByteArray) (h : Header) (p k : Nat) :
    ∀ m, latest b h m p = some k ↔
      1 ≤ k ∧ k ≤ m ∧ pageNumber b h k = p ∧ ∀ j, k < j → j ≤ m → pageNumber b h j ≠ p
  | 0 => by simp only [latest, reduceCtorEq, false_iff]; omega
  | m + 1 => by
    simp only [latest]
    split
    next hit =>
      simp only [Option.some.injEq]
      constructor
      · intro e; subst e; exact ⟨by omega, Nat.le_refl _, hit, fun j lo hi => by omega⟩
      · rintro ⟨_, le, _, later⟩
        symm
        apply Nat.le_antisymm le
        apply Nat.le_of_not_lt
        intro lt; exact later (m + 1) lt (Nat.le_refl _) hit
    next miss =>
      rw [latest_some_iff b h p k m]
      constructor
      · rintro ⟨lo, le, hit, later⟩
        refine ⟨lo, by omega, hit, fun j lt hi => ?_⟩
        rcases Nat.lt_or_ge j (m + 1) with lt' | ge
        · exact later j lt (by omega)
        · exact (show j = m + 1 by omega) ▸ miss
      · rintro ⟨lo, le, hit, later⟩
        have : k ≠ m + 1 := fun e => miss (e ▸ hit)
        exact ⟨lo, by omega, hit, fun j lt hi => later j lt (by omega)⟩

theorem latest_none_iff (b : ByteArray) (h : Header) (p : Nat) :
    ∀ m, latest b h m p = none ↔ ∀ j, 1 ≤ j → j ≤ m → pageNumber b h j ≠ p
  | 0 => by simp only [latest, true_iff]; intro j lo hi; omega
  | m + 1 => by
    simp only [latest]
    split
    next hit =>
      simp only [reduceCtorEq, false_iff, Classical.not_forall]
      exact ⟨m + 1, by omega, Nat.le_refl _, fun e => e hit⟩
    next miss =>
      rw [latest_none_iff b h p m]
      constructor
      · intro later j lo hi
        rcases Nat.lt_or_ge j (m + 1) with lt | ge
        · exact later j lo (by omega)
        · exact (show j = m + 1 by omega) ▸ miss
      · intro later j lo hi; exact later j lo (by omega)

/-! ## Agreement on a prefix -/

theorem be32_agree {b b' : ByteArray} {n : Nat} (agree : AgreeBelow b b' n) (off : Nat)
    (bound : off + 4 ≤ n) : be32 b off = be32 b' off := by
  simp only [be32, agree off (by omega), agree (off + 1) (by omega), agree (off + 2) (by omega),
    agree (off + 3) (by omega)]

theorem le32_agree {b b' : ByteArray} {n : Nat} (agree : AgreeBelow b b' n) (off : Nat)
    (bound : off + 4 ≤ n) : le32 b off = le32 b' off := by
  simp only [le32, agree off (by omega), agree (off + 1) (by omega), agree (off + 2) (by omega),
    agree (off + 3) (by omega)]

theorem word_agree {b b' : ByteArray} {n : Nat} (agree : AgreeBelow b b' n) (big : Bool)
    (off : Nat) (bound : off + 4 ≤ n) : word big b off = word big b' off := by
  simp only [word, be32_agree agree off bound, le32_agree agree off bound]

theorem checksum_agree {b b' : ByteArray} {n : Nat} (agree : AgreeBelow b b' n) (big : Bool) :
    ∀ (pairs off : Nat) (s : Checksum), off + 8 * pairs ≤ n →
      checksum big b off pairs s = checksum big b' off pairs s
  | 0, _, _, _ => rfl
  | pairs + 1, off, s, bound => by
    simp only [checksum, word_agree agree big off (by omega),
      word_agree agree big (off + 4) (by omega)]
    exact checksum_agree agree big pairs (off + 8) _ (by omega)

/-- Frame `k ≤ m` lies below `frameEnd h m`. -/
theorem frame_below (h : Header) {k m : Nat} (lo : 1 ≤ k) (hi : k ≤ m) :
    frameOffset h k + frameSize h ≤ frameEnd h m := by
  have e : (k - 1) * frameSize h + frameSize h = k * frameSize h := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel lo]
  have := Nat.mul_le_mul_right (frameSize h) hi
  simp only [frameOffset, frameEnd]
  omega

theorem frameSize_ge (h : Header) : frameHeaderSize ≤ frameSize h := by
  simp only [frameSize]; omega

section
variable {b b' : ByteArray} {h : Header} {m : Nat}

theorem pageNumber_agree (agree : AgreeBelow b b' (frameEnd h m)) {k : Nat} (lo : 1 ≤ k)
    (hi : k ≤ m) : pageNumber b h k = pageNumber b' h k := by
  have := frame_below h lo hi; have := frameSize_ge h
  simp only [pageNumber, be32_agree agree (frameOffset h k) (by simp only [frameHeaderSize] at *; omega)]

theorem commitSize_agree (agree : AgreeBelow b b' (frameEnd h m)) {k : Nat} (lo : 1 ≤ k)
    (hi : k ≤ m) : commitSize b h k = commitSize b' h k := by
  have := frame_below h lo hi; have := frameSize_ge h
  simp only [commitSize, be32_agree agree (frameOffset h k + 4) (by simp only [frameHeaderSize] at *; omega)]

theorem saltsMatch_agree (agree : AgreeBelow b b' (frameEnd h m)) {k : Nat} (lo : 1 ≤ k)
    (hi : k ≤ m) : saltsMatch b h k = saltsMatch b' h k := by
  have := frame_below h lo hi; have := frameSize_ge h
  simp only [saltsMatch, be32_agree agree (frameOffset h k + 8) (by simp only [frameHeaderSize] at *; omega),
    be32_agree agree (frameOffset h k + 12) (by simp only [frameHeaderSize] at *; omega)]

theorem storedSum_agree (agree : AgreeBelow b b' (frameEnd h m)) {k : Nat} (lo : 1 ≤ k)
    (hi : k ≤ m) : storedSum b h k = storedSum b' h k := by
  have := frame_below h lo hi; have := frameSize_ge h
  simp only [storedSum, be32_agree agree (frameOffset h k + 16) (by simp only [frameHeaderSize] at *; omega),
    be32_agree agree (frameOffset h k + 20) (by simp only [frameHeaderSize] at *; omega)]

theorem frameSum_agree (agree : AgreeBelow b b' (frameEnd h m)) {k : Nat} (lo : 1 ≤ k)
    (hi : k ≤ m) (s : Checksum) : frameSum b h k s = frameSum b' h k s := by
  have below := frame_below h lo hi
  have page : 8 * (h.pageSize / 8) ≤ h.pageSize := Nat.mul_div_le _ _
  simp only [frameSize, frameHeaderSize] at below
  simp only [frameSum, frameHeaderSize]
  rw [checksum_agree agree _ 1 _ s (by omega)]
  exact checksum_agree agree _ _ _ _ (by omega)

theorem headerSum_agree (agree : AgreeBelow b b' headerSize) : headerSum b h = headerSum b' h :=
  checksum_agree agree _ 3 0 _ (by simp only [headerSize]; omega)

theorem sumAfter_agree (agree : AgreeBelow b b' (frameEnd h m)) :
    ∀ k, k ≤ m → sumAfter b h k = sumAfter b' h k
  | 0, _ => headerSum_agree fun i lt => agree i (by simp only [frameEnd] at *; omega)
  | k + 1, hi => by
    simp only [sumAfter, sumAfter_agree agree k (by omega)]
    exact frameSum_agree agree (by omega) hi _

theorem frameValid_agree (agree : AgreeBelow b b' (frameEnd h m)) {k : Nat} (hi : k ≤ m)
    (count : k ≤ frameCount b' h) (valid : FrameValid b h k) : FrameValid b' h k := by
  obtain ⟨lo, _, salts, page, sum⟩ := valid
  refine ⟨lo, count, ?_, ?_, ?_⟩
  · rw [← saltsMatch_agree agree lo hi]; exact salts
  · rw [← pageNumber_agree agree lo hi]; exact page
  · rw [← storedSum_agree agree lo hi, ← sumAfter_agree agree k hi]; exact sum

theorem framePage_agree (agree : AgreeBelow b b' (frameEnd h m)) {k : Nat} (lo : 1 ≤ k)
    (hi : k ≤ m) : framePage b h k = framePage b' h k := by
  have below := frame_below h lo hi
  simp only [frameSize, frameHeaderSize] at below
  simp only [framePage]
  congr 2
  funext i
  exact agree _ (by simp only [frameHeaderSize]; omega)

theorem latest_agree (agree : AgreeBelow b b' (frameEnd h m)) (p : Nat) :
    ∀ m', m' ≤ m → latest b h m' p = latest b' h m' p
  | 0, _ => rfl
  | m' + 1, hi => by
    simp only [latest, pageNumber_agree agree (by omega) hi, latest_agree agree p m' (by omega)]

end

theorem snapshot_size_agree (s s' : Snapshot) (header : s.header = s'.header)
    (mark : s.mark = s'.mark) (base : s.base = s'.base)
    (agree : AgreeBelow s.wal s'.wal (frameEnd s.header s.mark)) : s.size = s'.size := by
  obtain ⟨wal, h, m, bs⟩ := s
  obtain ⟨wal', h', m', bs'⟩ := s'
  simp only at header mark base agree
  subst header mark base
  simp only [Snapshot.size]
  split
  · rfl
  · exact commitSize_agree agree (by omega) (Nat.le_refl _)

theorem snapshot_page?_agree (s s' : Snapshot) (header : s.header = s'.header)
    (mark : s.mark = s'.mark) (base : s.base = s'.base)
    (agree : AgreeBelow s.wal s'.wal (frameEnd s.header s.mark)) (p : Nat) :
    s.page? p = s'.page? p := by
  have size := snapshot_size_agree s s' header mark base agree
  obtain ⟨wal, h, m, bs⟩ := s
  obtain ⟨wal', h', m', bs'⟩ := s'
  simp only at header mark base agree size
  subst header mark base
  simp only [Snapshot.page?, size, latest_agree agree p m (Nat.le_refl _)]
  split
  · rfl
  · split
    · next k found =>
      have := (latest_some_iff wal' h p k m).mp found
      rw [framePage_agree agree this.1 this.2.1]
    · rfl

theorem snapshot_image?_agree (s s' : Snapshot) (header : s.header = s'.header)
    (mark : s.mark = s'.mark) (base : s.base = s'.base)
    (agree : AgreeBelow s.wal s'.wal (frameEnd s.header s.mark)) : s.image? = s'.image? := by
  have size := snapshot_size_agree s s' header mark base agree
  have pages : s.page? = s'.page? := funext (snapshot_page?_agree s s' header mark base agree)
  simp only [Snapshot.image?, size, pages]

/-! ## Truncation after the last commit -/

theorem byte_extract (b : ByteArray) {n i : Nat} (bound : n ≤ b.size) (lt : i < n) :
    byte (b.extract 0 n) i = byte b i := by
  have h1 : i < (b.extract 0 n).size := by simp only [ByteArray.size_extract]; omega
  have h2 : i < b.size := by omega
  simp only [byte]
  rw [getElem?_pos (b.extract 0 n) i h1, getElem?_pos b i h2]
  simp [ByteArray.getElem_extract]

theorem recover_truncate (b : ByteArray) (l : Log) (hl : recover b = .log l)
    (pos : 0 < l.lastCommit) :
    recover (b.extract 0 (frameEnd l.header l.lastCommit)) = .log { l with validFrames := l.lastCommit } := by
  obtain ⟨size, header, ok, version, maxPrefix, last, dbSize⟩ := recover_log_sound b l hl
  have m_ne : l.lastCommit ≠ 0 := by omega
  have commit : ValidPrefix b l.header l.lastCommit ∧ IsCommit b l.header l.lastCommit :=
    last.1.resolve_left m_ne
  have inFile : l.lastCommit ≤ frameCount b l.header :=
    (commit.1 l.lastCommit pos (Nat.le_refl _)).2.1
  have F := frameSize_ge l.header
  have fsz : frameSize l.header > 0 := by simp only [frameHeaderSize] at F; omega
  have endLe : frameEnd l.header l.lastCommit ≤ b.size := by
    have := Nat.div_mul_le_self (b.size - headerSize) (frameSize l.header)
    have := Nat.mul_le_mul_right (frameSize l.header) inFile
    simp only [frameEnd, frameCount] at *
    omega
  have endGt : headerSize < frameEnd l.header l.lastCommit := by
    have := Nat.mul_le_mul_right (frameSize l.header) pos
    simp only [frameEnd]; omega
  let b' := b.extract 0 (frameEnd l.header l.lastCommit)
  have size' : b'.size = frameEnd l.header l.lastCommit := by
    simp only [b', ByteArray.size_extract]; omega
  have agree : AgreeBelow b b' (frameEnd l.header l.lastCommit) := fun i lt =>
    (byte_extract b endLe lt).symm
  have agreeHead : AgreeBelow b b' headerSize := fun i lt => agree i (by omega)
  have read : Header.read b' = Header.read b := by
    simp only [Header.read, be32_agree agreeHead 0 (by simp [headerSize]),
      be32_agree agreeHead 4 (by simp [headerSize]), be32_agree agreeHead 8 (by simp [headerSize]),
      be32_agree agreeHead 12 (by simp [headerSize]), be32_agree agreeHead 16 (by simp [headerSize]),
      be32_agree agreeHead 20 (by simp [headerSize]), be32_agree agreeHead 24 (by simp [headerSize]),
      be32_agree agreeHead 28 (by simp [headerSize])]
  have ok' : headerOk b' (Header.read b') = true := by
    rw [read, ← header]
    simp only [headerOk, ← headerSum_agree (h := l.header) agreeHead] at ok ⊢
    exact ok
  have count' : frameCount b' l.header = l.lastCommit := by
    simp only [frameCount, size', frameEnd, Nat.add_sub_cancel_left]
    exact Nat.mul_div_cancel _ fsz
  obtain ⟨l', hl'⟩ := recover_log_complete b' (by omega) ok' (by rw [read, ← header]; exact version)
  obtain ⟨-, header', -, -, maxPrefix', last', dbSize'⟩ := recover_log_sound b' l' hl'
  rw [read, ← header] at header'
  have prefix' : ValidPrefix b' l.header l.lastCommit := fun k lo hi =>
    frameValid_agree agree hi (by omega) (commit.1 k lo hi)
  have maxPrefix'' : MaxValidPrefix b' l.header l.lastCommit :=
    ⟨prefix', fun v => by have := v.2.1; omega⟩
  have last'' : LastCommit b' l.header l.lastCommit := by
    refine ⟨Or.inr ⟨prefix', ?_⟩, fun m' point => ?_⟩
    · have := commit.2
      simp only [IsCommit] at this ⊢
      rw [← commitSize_agree agree pos (Nat.le_refl _)]; exact this
    · rcases point with zero | ⟨p, _⟩
      · omega
      · rcases Nat.eq_zero_or_pos m' with z | lo
        · omega
        · have := (p m' lo (Nat.le_refl _)).2.1; omega
  rw [header'] at maxPrefix' last' dbSize'
  have vf := maxValidPrefix_unique b' l.header _ _ maxPrefix' maxPrefix''
  have lc := lastCommit_unique b' l.header _ _ last' last''
  rw [hl']
  congr 1
  obtain ⟨h₁, v₁, c₁, d₁⟩ := l'
  simp only at header' vf lc dbSize'
  subst header' vf lc
  simp only [dbSize', dbSize, m_ne, ↓reduceIte, commitSize_agree agree pos (Nat.le_refl _)]

end Silmaril.Proofs.Formats.Sqlite.Wal
