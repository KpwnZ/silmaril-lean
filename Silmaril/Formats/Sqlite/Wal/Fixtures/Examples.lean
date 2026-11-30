module
import Silmaril.Data.IncludeBytes
public import Silmaril.Formats.Sqlite.Wal.Defs
meta import Silmaril.Data.IncludeBytes
public meta import Silmaril.Formats.Sqlite.Wal.Defs

/-! # Stock WAL fixtures

Each scenario in `data/` is a database file `<name>.db` and its WAL
`<name>.db-wal`, copied while a stock SQLite 3.54.1 shell still held them
open, and `<name>.checkpointed.db`, what stock SQLite wrote when it opened a
copy of that pair (with no `-shm`, so it rebuilt the WAL index from the WAL
alone) and ran `PRAGMA wal_checkpoint(TRUNCATE)`. Generator and hashes:
`data/README.md`.

The checks recover each WAL, inspect its ignored tail, and compare the
snapshot at the recovered last commit, over the copied database file as base
image, with the stock checkpoint byte for byte. The only edits are prefix
truncations of a stock WAL, in memory: a torn final frame.

These are evaluated regression checks (`#guard`), not kernel proofs. -/
namespace Silmaril.Formats.Sqlite.Wal.Fixtures

open Silmaril.Formats.Sqlite.Wal

def commitDb : ByteArray := include_bytes "data/commit.db"
def commitWal : ByteArray := include_bytes "data/commit.db-wal"
def commitCheckpointed : ByteArray := include_bytes "data/commit.checkpointed.db"
def restartDb : ByteArray := include_bytes "data/restart.db"
def restartWal : ByteArray := include_bytes "data/restart.db-wal"
def restartCheckpointed : ByteArray := include_bytes "data/restart.checkpointed.db"
def spillDb : ByteArray := include_bytes "data/spill.db"
def spillWal : ByteArray := include_bytes "data/spill.db-wal"
def spillCheckpointed : ByteArray := include_bytes "data/spill.checkpointed.db"
def vacuumDb : ByteArray := include_bytes "data/vacuum.db"
def vacuumWal : ByteArray := include_bytes "data/vacuum.db-wal"
def vacuumCheckpointed : ByteArray := include_bytes "data/vacuum.checkpointed.db"

/-- The recovered log, or a dummy that no check below accepts. -/
def logOf (wal : ByteArray) : Log :=
  match recover wal with
  | .log l => l
  | _ => ⟨Header.read wal, 0, 0, 0⟩

/-- Recovery yields a log, and its snapshot over `base` is `expected`. -/
def snapshotMatches (wal base expected : ByteArray) : Bool :=
  match recover wal with
  | .log l => ((l.snapshot wal base).image?.map (·.toList)) == some expected.toList
  | _ => false

def truncate (b : ByteArray) (size : Nat) : ByteArray := b.extract 0 size

/-! ## Headers: x86-64 stock writes little-endian checksum words -/

#guard (Header.read commitWal).magic == 0x377f0682
#guard (Header.read commitWal).bigEndian == false
#guard (Header.read commitWal).pageSize == 512
#guard headerOk commitWal (Header.read commitWal)
#guard (Header.read restartWal).checkpointSeq == 1

/-! ## `commit`: three committed transactions, no tail -/

#guard (logOf commitWal).validFrames == 4
#guard (logOf commitWal).lastCommit == 4
#guard (logOf commitWal).dbSize == 2
#guard (logOf commitWal).tail commitWal == ⟨0, .endOfFile, 0, 0⟩
#guard snapshotMatches commitWal commitDb commitCheckpointed

/-! ## `restart`: a one-frame commit under new salts over an older generation -/

#guard (logOf restartWal).validFrames == 1
#guard (logOf restartWal).lastCommit == 1
#guard (logOf restartWal).dbSize == 7
#guard (logOf restartWal).tail restartWal == ⟨0, .saltMismatch, 12, 0⟩
#guard snapshotMatches restartWal restartDb restartCheckpointed

/-! ## `spill`: valid frames of an unfinished transaction after the last commit -/

#guard (logOf spillWal).validFrames == 21
#guard (logOf spillWal).lastCommit == 3
#guard (logOf spillWal).dbSize == 2
#guard (logOf spillWal).tail spillWal == ⟨18, .endOfFile, 0, 0⟩
#guard snapshotMatches spillWal spillDb spillCheckpointed

/-! ## `vacuum`: the last commit shrinks the database from 17 pages to 2 -/

#guard (logOf vacuumWal).validFrames == 7
#guard (logOf vacuumWal).lastCommit == 7
#guard (logOf vacuumWal).dbSize == 2
#guard vacuumDb.size == 17 * 512
#guard snapshotMatches vacuumWal vacuumDb vacuumCheckpointed

/-! ## Torn final frames (prefix truncations, in memory) -/

-- Losing the last 100 bytes of `commit` tears frame 4: frame 3's commit is visible.
#guard (logOf (truncate commitWal (commitWal.size - 100))).lastCommit == 3
#guard (logOf (truncate commitWal (commitWal.size - 100))).tail
    (truncate commitWal (commitWal.size - 100)) == ⟨0, .endOfFile, 0, 436⟩
-- Cutting `vacuum` inside frame 7 leaves the 17-page commit of frame 5 and one
-- valid uncommitted frame.
#guard (logOf (truncate vacuumWal (32 + 6 * 536 + 1))).lastCommit == 5
#guard (logOf (truncate vacuumWal (32 + 6 * 536 + 1))).dbSize == 17
#guard (logOf (truncate vacuumWal (32 + 6 * 536 + 1))).tail
    (truncate vacuumWal (32 + 6 * 536 + 1)) == ⟨1, .endOfFile, 0, 1⟩
-- Cutting `spill` right after its last commit (`recover_truncate`) drops the
-- uncommitted tail and leaves the snapshot unchanged.
#guard recover (truncate spillWal (frameEnd (logOf spillWal).header 3)) ==
    .log { logOf spillWal with validFrames := 3 }
#guard snapshotMatches (truncate spillWal (frameEnd (logOf spillWal).header 3)) spillDb
    spillCheckpointed
-- Trimming each WAL at its last commit (`Snapshot.trimmed`) leaves the stock
-- checkpoint unchanged and recovers with an empty tail
-- (`Snapshot.Coherent.trimmed_image?`, `Snapshot.Coherent.recover_trimmed`).
#guard [(commitWal, commitDb, commitCheckpointed), (restartWal, restartDb, restartCheckpointed),
    (spillWal, spillDb, spillCheckpointed), (vacuumWal, vacuumDb, vacuumCheckpointed)].all
  fun (wal, base, expected) =>
    let t := ((logOf wal).snapshot wal base).trimmed
    snapshotMatches t.wal base expected &&
      (logOf t.wal).tail t.wal == ⟨0, .endOfFile, 0, 0⟩
-- An older commit point is a coherent mark too: `commit` at frame 3 (inside the
-- valid prefix of 4, a commit frame; frames 1..3 hold pages 1, 2, 2, so the
-- one-page base covers page 1), trimmed.
#guard commitSize commitWal (logOf commitWal).header 3 != 0
#guard (List.range 3).map (pageNumber commitWal (logOf commitWal).header <| · + 1) == [1, 2, 2]
#guard commitDb.size == 512
#guard (Snapshot.image? ⟨commitWal, (logOf commitWal).header, 3, commitDb⟩).isSome
#guard ((⟨commitWal, (logOf commitWal).header, 3, commitDb⟩ : Snapshot).trimmed.image?.map
    (·.toList)) == (Snapshot.image? ⟨commitWal, (logOf commitWal).header, 3, commitDb⟩).map
    (·.toList)
-- Recovery of `commit` trimmed at mark 3 reads exactly to it
-- (`Snapshot.Coherent.recover_trimmed` at an older mark).
#guard (logOf (Snapshot.trimmed ⟨commitWal, (logOf commitWal).header, 3, commitDb⟩).wal) ==
    ⟨(logOf commitWal).header, 3, 3, 2⟩
#guard (logOf (Snapshot.trimmed ⟨commitWal, (logOf commitWal).header, 3, commitDb⟩).wal).tail
    (Snapshot.trimmed ⟨commitWal, (logOf commitWal).header, 3, commitDb⟩).wal ==
      ⟨0, .endOfFile, 0, 0⟩
-- A WAL of just its header has no frames; 32 bytes or fewer reads as absent.
#guard (logOf (truncate commitWal 32 ++ ⟨#[0]⟩)).lastCommit == 0
#guard recover (truncate commitWal 32) == .absent

end Silmaril.Formats.Sqlite.Wal.Fixtures
