module

public import Silmaril.Formats.Sqlite.Wal.Defs

/-! Proofs for `Silmaril.Formats.Sqlite.Wal.Thms`: the checksum's list form,
and soundness and completeness of `recover` against the declarative chain
predicates. -/

public section

namespace Silmaril.Proofs.Formats.Sqlite.Wal

open Silmaril.Formats.Sqlite.Wal

theorem checksum_eq_checksumWords (bigEndian : Bool) (b : ByteArray) :
    ∀ (n off : Nat) (s : Checksum),
      checksum bigEndian b off n s = checksumWords (words bigEndian b off n) s
  | 0, _, _ => rfl
  | n + 1, off, s => by
    simp only [checksum, words, checksumWords]
    exact checksum_eq_checksumWords bigEndian b n (off + 8) _

/-- Every commit point at most `k` is at most `last`. -/
def UpTo (b : ByteArray) (h : Header) (k last : Nat) : Prop :=
  CommitPoint b h last ∧ last ≤ k ∧ ∀ j, last < j → j ≤ k → ¬ IsCommit b h j

theorem frameValid_of_frameOk (b : ByteArray) (h : Header) (k : Nat)
    (bound : k + 1 ≤ frameCount b h)
    (ok : frameOk b h (k + 1) (sumAfter b h (k + 1)) = true) : FrameValid b h (k + 1) := by
  simp only [frameOk, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at ok
  exact ⟨by omega, bound, ok.1.1, ok.1.2, ok.2⟩

theorem frameOk_of_frameValid (b : ByteArray) (h : Header) (k : Nat)
    (valid : FrameValid b h (k + 1)) : frameOk b h (k + 1) (sumAfter b h (k + 1)) = true := by
  obtain ⟨_, _, salts, page, sum⟩ := valid
  simp [frameOk, salts, page, sum]

theorem scan_spec (b : ByteArray) (h : Header) :
    ∀ (fuel k last : Nat), k + fuel = frameCount b h → ValidPrefix b h k → UpTo b h k last →
      MaxValidPrefix b h (scan b h fuel k (sumAfter b h k) last).1 ∧
        UpTo b h (scan b h fuel k (sumAfter b h k) last).1 (scan b h fuel k (sumAfter b h k) last).2
  | 0, k, last, count, prefix_, upTo => by
    refine ⟨⟨prefix_, fun v => ?_⟩, upTo⟩
    have := v.2.1
    simp only [scan] at this
    omega
  | fuel + 1, k, last, count, prefix_, upTo => by
    have step : frameSum b h (k + 1) (sumAfter b h k) = sumAfter b h (k + 1) := rfl
    simp only [scan, step]
    split
    next ok =>
      have valid := frameValid_of_frameOk b h k (by omega) ok
      have prefix' : ValidPrefix b h (k + 1) := fun j lo hi => by
        rcases Nat.lt_or_ge j (k + 1) with lt | ge
        · exact prefix_ j lo (by omega)
        · exact (show j = k + 1 by omega) ▸ valid
      apply scan_spec b h fuel (k + 1) _ (by omega) prefix'
      split
      next commit =>
        refine ⟨Or.inr ⟨prefix', ?_⟩, Nat.le_refl _, fun j lo hi => by omega⟩
        simpa [IsCommit] using commit
      next commit =>
        obtain ⟨point, le, none_⟩ := upTo
        refine ⟨point, by omega, fun j lo hi => ?_⟩
        rcases Nat.lt_or_ge j (k + 1) with lt | ge
        · exact none_ j lo (by omega)
        · have : j = k + 1 := by omega
          subst this
          simpa [IsCommit] using commit
    next bad =>
      exact ⟨⟨prefix_, fun v => bad (frameOk_of_frameValid b h k v)⟩, upTo⟩

theorem lastCommit_of_upTo (b : ByteArray) (h : Header) (n m : Nat)
    (maxPrefix : MaxValidPrefix b h n) (upTo : UpTo b h n m) : LastCommit b h m := by
  refine ⟨upTo.1, fun m' point => ?_⟩
  rcases point with zero | ⟨prefix_, commit⟩
  · omega
  · have le : m' ≤ n := by
      apply Nat.le_of_not_lt
      intro lt
      exact maxPrefix.2 (prefix_ (n + 1) (by omega) lt)
    apply Nat.le_of_not_lt
    intro lt
    exact upTo.2.2 m' lt le commit

theorem validPrefix_zero (b : ByteArray) (h : Header) : ValidPrefix b h 0 :=
  fun _ lo hi => absurd hi (by omega)

theorem upTo_zero (b : ByteArray) (h : Header) : UpTo b h 0 0 :=
  ⟨Or.inl rfl, Nat.le_refl _, fun _ lo hi => absurd hi (by omega)⟩

theorem lastCommit_unique (b : ByteArray) (h : Header) (m m' : Nat)
    (hm : LastCommit b h m) (hm' : LastCommit b h m') : m = m' :=
  Nat.le_antisymm (hm'.2 m hm.1) (hm.2 m' hm'.1)

theorem maxValidPrefix_unique (b : ByteArray) (h : Header) (n n' : Nat)
    (hn : MaxValidPrefix b h n) (hn' : MaxValidPrefix b h n') : n = n' := by
  apply Nat.le_antisymm
  · apply Nat.le_of_not_lt; intro lt; exact hn'.2 (hn.1 (n' + 1) (by omega) lt)
  · apply Nat.le_of_not_lt; intro lt; exact hn.2 (hn'.1 (n + 1) (by omega) lt)

theorem recover_eq_absent_iff (b : ByteArray) : recover b = .absent ↔ b.size ≤ headerSize := by
  unfold recover; dsimp only
  split
  · simp_all
  · split
    · simp_all
    · split <;> simp_all

theorem recover_eq_ignored_iff (b : ByteArray) :
    recover b = .ignored ↔ headerSize < b.size ∧ headerOk b (Header.read b) = false := by
  unfold recover; dsimp only
  split
  · simp_all; omega
  · split
    · simp_all
    · split <;> simp_all

theorem recover_eq_cantOpen_iff (b : ByteArray) :
    recover b = .cantOpen ↔ headerSize < b.size ∧ headerOk b (Header.read b) = true ∧
      (Header.read b).version ≠ formatVersion := by
  unfold recover; dsimp only
  split
  · simp_all; omega
  · split
    · simp_all
    · split <;> simp_all

theorem recover_log_sound (b : ByteArray) (l : Log) (h : recover b = .log l) :
    headerSize < b.size ∧ l.header = Header.read b ∧ headerOk b l.header = true ∧
      l.header.version = formatVersion ∧ MaxValidPrefix b l.header l.validFrames ∧
      LastCommit b l.header l.lastCommit ∧
      l.dbSize = (if l.lastCommit = 0 then 0 else commitSize b l.header l.lastCommit) := by
  unfold recover at h; dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i size ok version
        cases h
        have spec := scan_spec b (Header.read b) (frameCount b (Header.read b)) 0 0
          (by omega) (validPrefix_zero _ _) (upTo_zero _ _)
        refine ⟨by omega, rfl, by simpa using ok, by simpa using version, spec.1,
          lastCommit_of_upTo _ _ _ _ spec.1 spec.2, rfl⟩

theorem recover_log_complete (b : ByteArray) (size : headerSize < b.size)
    (ok : headerOk b (Header.read b) = true) (version : (Header.read b).version = formatVersion) :
    ∃ l, recover b = .log l := by
  unfold recover; dsimp only
  simp only [show ¬ b.size ≤ headerSize by omega, ↓reduceIte, ok, Bool.not_true,
    Bool.false_eq_true, version, bne_self_eq_false]
  exact ⟨_, rfl⟩

end Silmaril.Proofs.Formats.Sqlite.Wal
