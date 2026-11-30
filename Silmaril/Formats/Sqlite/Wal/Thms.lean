module
public import Silmaril.Formats.Sqlite.Wal.Defs
import Silmaril.Proofs.Formats.Sqlite.Wal.Recovery
import Silmaril.Proofs.Formats.Sqlite.Wal.Snapshot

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

end Silmaril.Formats.Sqlite.Wal
