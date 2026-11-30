module
public import Silmaril.Formats.Sqlite.Wal.Defs
import Silmaril.Proofs.Formats.Sqlite.Wal.Recovery
import Silmaril.Proofs.Formats.Sqlite.Wal.Snapshot
import Silmaril.Proofs.Formats.Sqlite.Wal.Coherent

/-! # SQLite WAL: what is proved

* `checksum_eq_checksumWords`: the executable checksum is the documented
  pairwise algorithm over the file's words.
* Recovery outcomes are exactly classified (`recover_eq_absent_iff`,
  `recover_eq_ignored_iff`, `recover_eq_cantOpen_iff`, `recover_log_complete`).
* `recover_log_sound`: a recovered log's valid-frame count is the maximal
  valid prefix and its last commit is the greatest commit point, both unique
  (`maxValidPrefix_unique`, `lastCommit_unique`); `uncommitted_not_commit`
  says the valid frames after it are not commits.
* `latest_some_iff`, `latest_none_iff`: the reader's page lookup finds the last
  copy of a page at or before the end mark.
* `snapshot_size_agree`, `snapshot_page?_agree`, `snapshot_image?_agree`: a
  snapshot at mark `m` depends only on the first `frameEnd m` bytes of the
  WAL, so nothing appended after them (later transactions, uncommitted or
  invalid frames, torn bytes) changes what the reader sees.
* `recover_truncate`: cutting a WAL right after its last commit frame recovers
  the same last commit and database size.
* `Snapshot.Coherent` (header stored in and accepted from the bytes, mark a
  commit point, base covering every page the log does not supply):
  `recover_snapshot_coherent` builds coherent parameters from a recovered log
  given an explicit base premise, and `Snapshot.Coherent.eq_snapshot`
  identifies coherent parameters at the greatest commit point of a WAL longer
  than its header with recovery's. `Snapshot.Coherent.recover`: recovery of a
  coherent WAL is never `ignored` or `cantOpen`; it is `absent` only for a
  header-only file at mark 0, and otherwise the mark is at most its last
  commit.
* At a coherent mark every read is in bounds (`Snapshot.Coherent.frameEnd_le`),
  each page is the byte range of its last frame or of the base
  (`Snapshot.Coherent.page?_frame`, `Snapshot.Coherent.page?_base`, stated
  with `ByteArray.extract`), every page `1..size` exists with `pageSize`
  bytes, and the image has `size * pageSize` bytes.
  Trimming the WAL at the mark keeps coherence and the image, and recovery of
  the trimmed WAL reads exactly to the mark with an empty tail.

Everything is relative to the persistent bytes. The checkpoint base image and
the end mark are inputs of `Snapshot`; see `README.md` for what is not
modelled. -/

public section
namespace Silmaril.Formats.Sqlite.Wal

/-! ## Checksum -/

theorem checksum_eq_checksumWords (bigEndian : Bool) (b : ByteArray) (pairs off : Nat)
    (s : Checksum) : checksum bigEndian b off pairs s = checksumWords (words bigEndian b off pairs) s :=
  Silmaril.Proofs.Formats.Sqlite.Wal.checksum_eq_checksumWords bigEndian b pairs off s

/-! ## Recovery -/

theorem recover_eq_absent_iff (b : ByteArray) : recover b = .absent ↔ b.size ≤ headerSize :=
  Silmaril.Proofs.Formats.Sqlite.Wal.recover_eq_absent_iff b

theorem recover_eq_ignored_iff (b : ByteArray) :
    recover b = .ignored ↔ headerSize < b.size ∧ headerOk b (Header.read b) = false :=
  Silmaril.Proofs.Formats.Sqlite.Wal.recover_eq_ignored_iff b

theorem recover_eq_cantOpen_iff (b : ByteArray) :
    recover b = .cantOpen ↔ headerSize < b.size ∧ headerOk b (Header.read b) = true ∧
      (Header.read b).version ≠ formatVersion :=
  Silmaril.Proofs.Formats.Sqlite.Wal.recover_eq_cantOpen_iff b

theorem recover_log_complete (b : ByteArray) (size : headerSize < b.size)
    (ok : headerOk b (Header.read b) = true) (version : (Header.read b).version = formatVersion) :
    ∃ l, recover b = .log l :=
  Silmaril.Proofs.Formats.Sqlite.Wal.recover_log_complete b size ok version

theorem recover_log_sound (b : ByteArray) (l : Log) (h : recover b = .log l) :
    headerSize < b.size ∧ l.header = Header.read b ∧ headerOk b l.header = true ∧
      l.header.version = formatVersion ∧ MaxValidPrefix b l.header l.validFrames ∧
      LastCommit b l.header l.lastCommit ∧
      l.dbSize = (if l.lastCommit = 0 then 0 else commitSize b l.header l.lastCommit) :=
  Silmaril.Proofs.Formats.Sqlite.Wal.recover_log_sound b l h

theorem maxValidPrefix_unique (b : ByteArray) (h : Header) (n n' : Nat)
    (hn : MaxValidPrefix b h n) (hn' : MaxValidPrefix b h n') : n = n' :=
  Silmaril.Proofs.Formats.Sqlite.Wal.maxValidPrefix_unique b h n n' hn hn'

theorem lastCommit_unique (b : ByteArray) (h : Header) (m m' : Nat)
    (hm : LastCommit b h m) (hm' : LastCommit b h m') : m = m' :=
  Silmaril.Proofs.Formats.Sqlite.Wal.lastCommit_unique b h m m' hm hm'

/-- The valid frames after the last commit are uncommitted. -/
theorem uncommitted_not_commit (b : ByteArray) (l : Log) (h : recover b = .log l) (k : Nat)
    (after : l.lastCommit < k) (valid : k ≤ l.validFrames) : ¬ IsCommit b l.header k := fun c => by
  have ⟨_, _, _, _, maxPrefix, last, _⟩ := recover_log_sound b l h
  have := last.2 k (.inr ⟨fun j lo hi => maxPrefix.1 j lo (by omega), c⟩); omega

/-- The last commit lies within the valid prefix. -/
theorem lastCommit_le_validFrames (b : ByteArray) (l : Log) (h : recover b = .log l) :
    l.lastCommit ≤ l.validFrames := by
  have ⟨_, _, _, _, maxPrefix, last, _⟩ := recover_log_sound b l h
  exact last.1.elim (by omega) fun ⟨p, _⟩ => Nat.le_of_not_lt fun lt => maxPrefix.2 (p _ (by omega) lt)

/-! ## Reader snapshots -/

theorem latest_some_iff (b : ByteArray) (h : Header) (m p k : Nat) :
    latest b h m p = some k ↔
      1 ≤ k ∧ k ≤ m ∧ pageNumber b h k = p ∧ ∀ j, k < j → j ≤ m → pageNumber b h j ≠ p :=
  Silmaril.Proofs.Formats.Sqlite.Wal.latest_some_iff b h p k m

theorem latest_none_iff (b : ByteArray) (h : Header) (m p : Nat) :
    latest b h m p = none ↔ ∀ j, 1 ≤ j → j ≤ m → pageNumber b h j ≠ p :=
  Silmaril.Proofs.Formats.Sqlite.Wal.latest_none_iff b h p m

theorem snapshot_size_agree (s s' : Snapshot) (header : s.header = s'.header)
    (mark : s.mark = s'.mark) (base : s.base = s'.base)
    (agree : AgreeBelow s.wal s'.wal (frameEnd s.header s.mark)) : s.size = s'.size :=
  Silmaril.Proofs.Formats.Sqlite.Wal.snapshot_size_agree s s' header mark base agree

theorem snapshot_page?_agree (s s' : Snapshot) (header : s.header = s'.header)
    (mark : s.mark = s'.mark) (base : s.base = s'.base)
    (agree : AgreeBelow s.wal s'.wal (frameEnd s.header s.mark)) (p : Nat) :
    s.page? p = s'.page? p :=
  Silmaril.Proofs.Formats.Sqlite.Wal.snapshot_page?_agree s s' header mark base agree p

theorem snapshot_image?_agree (s s' : Snapshot) (header : s.header = s'.header)
    (mark : s.mark = s'.mark) (base : s.base = s'.base)
    (agree : AgreeBelow s.wal s'.wal (frameEnd s.header s.mark)) : s.image? = s'.image? :=
  Silmaril.Proofs.Formats.Sqlite.Wal.snapshot_image?_agree s s' header mark base agree

/-! ## Truncation -/

theorem recover_truncate (b : ByteArray) (l : Log) (h : recover b = .log l)
    (pos : 0 < l.lastCommit) :
    recover (b.extract 0 (frameEnd l.header l.lastCommit)) =
      .log { l with validFrames := l.lastCommit } :=
  Silmaril.Proofs.Formats.Sqlite.Wal.recover_truncate b l h pos

/-! ## Coherent reader parameters -/

/-- Recovery yields coherent reader parameters at its last commit, given a
base image that supplies the pages the log does not. -/
theorem recover_snapshot_coherent (b : ByteArray) (l : Log) (h : recover b = .log l)
    (base : ByteArray)
    (covers : BaseCovers b l.header l.lastCommit (l.snapshot b base).size base) :
    (l.snapshot b base).Coherent :=
  Silmaril.Proofs.Formats.Sqlite.Wal.recover_snapshot_coherent b l h base covers

/-- For a nonempty last commit, the snapshot's size (the `n` of the
`BaseCovers` premise) is recovery's `dbSize`. -/
theorem Log.snapshot_size (b : ByteArray) (l : Log) (h : recover b = .log l)
    (base : ByteArray) (pos : 0 < l.lastCommit) : (l.snapshot b base).size = l.dbSize := by
  have := (recover_log_sound b l h).2.2.2.2.2.2
  simp only [Snapshot.size, Log.snapshot, this, Nat.pos_iff_ne_zero.mp pos, ↓reduceIte]

/-- A page named in the log has a last frame naming it, so
`Snapshot.Coherent.page?_frame` and `Snapshot.Coherent.page?_base` between
them cover every page `1..size`. -/
theorem InLog.exists_last {b : ByteArray} {h : Header} {m p : Nat} (hit : InLog b h m p) :
    ∃ k, 1 ≤ k ∧ k ≤ m ∧ pageNumber b h k = p ∧ ∀ j, k < j → j ≤ m → pageNumber b h j ≠ p :=
  Silmaril.Proofs.Formats.Sqlite.Wal.exists_last_of_inLog hit

namespace Snapshot.Coherent
variable {s : Snapshot} (c : s.Coherent)
include c

theorem pageSize_pos : 0 < s.header.pageSize :=
  Silmaril.Proofs.Formats.Sqlite.Wal.headerOk_pageSize_pos c.headerOk

/-- Every frame a coherent snapshot reads lies within the WAL. -/
theorem frameEnd_le : frameEnd s.header s.mark ≤ s.wal.size :=
  Silmaril.Proofs.Formats.Sqlite.Wal.coherent_frameEnd_le c

/-- Every frame up to a coherent mark is valid. -/
theorem frameValid {k : Nat} (lo : 1 ≤ k) (hi : k ≤ s.mark) : FrameValid s.wal s.header k :=
  c.commit.elim (fun z => absurd hi (by omega)) fun ⟨p, _⟩ => p k lo hi

/-- What recovery says about a coherent WAL: a header-only file with the empty
mark, or a log with the same header whose last commit is at or after the
mark. Never `ignored` or `cantOpen`. -/
theorem recover :
    (s.wal.size = headerSize ∧ s.mark = 0 ∧ Wal.recover s.wal = .absent) ∨
      ∃ l, Wal.recover s.wal = .log l ∧ l.header = s.header ∧ s.mark ≤ l.lastCommit :=
  Silmaril.Proofs.Formats.Sqlite.Wal.coherent_recover c

/-- Coherent parameters at the greatest commit point of a WAL longer than its
header are recovery's. (A header-only WAL recovers as `absent`.) -/
theorem eq_snapshot (gt : headerSize < s.wal.size) (last : LastCommit s.wal s.header s.mark) :
    ∃ l, Wal.recover s.wal = .log l ∧ s = l.snapshot s.wal s.base :=
  Silmaril.Proofs.Formats.Sqlite.Wal.coherent_lastCommit c gt last

/-! ### The overlay, as byte ranges -/

/-- A page some frame up to the mark names is the page bytes of the last such
frame. -/
theorem page?_frame {p k : Nat} (lo : 1 ≤ p) (hi : p ≤ s.size) (lok : 1 ≤ k)
    (hk : k ≤ s.mark) (name : pageNumber s.wal s.header k = p)
    (last : ∀ j, k < j → j ≤ s.mark → pageNumber s.wal s.header j ≠ p) :
    s.page? p = some (s.wal.extract (frameOffset s.header k + frameHeaderSize)
      (frameOffset s.header k + frameSize s.header)) :=
  Silmaril.Proofs.Formats.Sqlite.Wal.coherent_page?_frame c lo hi lok hk name last

/-- A page no frame up to the mark names is the base image's bytes for it. -/
theorem page?_base {p : Nat} (lo : 1 ≤ p) (hi : p ≤ s.size)
    (miss : ¬ InLog s.wal s.header s.mark p) :
    s.page? p = some (s.base.extract ((p - 1) * s.header.pageSize) (p * s.header.pageSize)) :=
  Silmaril.Proofs.Formats.Sqlite.Wal.coherent_page?_base c lo hi miss

/-- Every page `1..size` exists and has `pageSize` bytes. -/
theorem page?_size {p : Nat} (lo : 1 ≤ p) (hi : p ≤ s.size) :
    ∃ img, s.page? p = some img ∧ img.size = s.header.pageSize :=
  Silmaril.Proofs.Formats.Sqlite.Wal.coherent_page?_size c lo hi

theorem page?_eq_none_iff (p : Nat) : s.page? p = none ↔ p = 0 ∨ s.size < p :=
  Silmaril.Proofs.Formats.Sqlite.Wal.page?_eq_none_iff s p c

theorem image?_size : ∃ img, s.image? = some img ∧ img.size = s.size * s.header.pageSize :=
  Silmaril.Proofs.Formats.Sqlite.Wal.coherent_image?_size c

/-! ### No tail -/

/-- Coherence does not depend on the WAL past the mark's frame end: any file
that agrees below it, and reaches it, gives coherent parameters too. -/
theorem of_agree (w : ByteArray) (agree : AgreeBelow s.wal w (frameEnd s.header s.mark))
    (bound : frameEnd s.header s.mark ≤ w.size) : ({ s with wal := w } : Snapshot).Coherent :=
  Silmaril.Proofs.Formats.Sqlite.Wal.coherent_of_agree c w agree bound


theorem trimmed : s.trimmed.Coherent :=
  Silmaril.Proofs.Formats.Sqlite.Wal.trimmed_coherent c

/-- The trimmed WAL holds exactly the frames up to the mark. -/
theorem trimmed_frameCount :
    frameCount s.trimmed.wal s.header = s.mark ∧ partialBytes s.trimmed.wal s.header = 0 :=
  Silmaril.Proofs.Formats.Sqlite.Wal.trimmed_frameCount c

theorem trimmed_page? (p : Nat) : s.trimmed.page? p = s.page? p :=
  Silmaril.Proofs.Formats.Sqlite.Wal.trimmed_page? c p

theorem trimmed_image? : s.trimmed.image? = s.image? :=
  Silmaril.Proofs.Formats.Sqlite.Wal.trimmed_image? c

/-- Recovery of the WAL trimmed at a nonempty coherent mark reads exactly to
the mark: that is its valid prefix and its last commit, and the tail is
empty. This holds for every coherent mark, not only the last commit. -/
theorem recover_trimmed (pos : 0 < s.mark) :
    ∃ l, Wal.recover s.trimmed.wal = .log l ∧ l.header = s.header ∧ l.validFrames = s.mark ∧
      l.lastCommit = s.mark ∧ l.tail s.trimmed.wal = ⟨0, .endOfFile, 0, 0⟩ :=
  Silmaril.Proofs.Formats.Sqlite.Wal.recover_trimmed c pos

end Snapshot.Coherent

end Silmaril.Formats.Sqlite.Wal
