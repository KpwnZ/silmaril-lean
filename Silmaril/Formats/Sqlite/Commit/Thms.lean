module
public import Silmaril.Formats.Sqlite.Commit.Defs
import Silmaril.Proofs.Formats.Sqlite.Commit

/-! # What survives a crash

* `super_atomic`: in every crash state of the abstract `SuperStep` protocol,
  all participants recover `old` or all recover `new`. The protocol stands
  for SQLite only when every participant is an on-disk file in `DELETE`,
  `PERSIST` or `TRUNCATE` mode with sync on (`Writer.superSupported`); that is
  a statement about which configurations the model represents, not a
  hypothesis of the theorem; `super_outside`: other files are untouched.
  Mixed-mode transactions (a WAL, `MEMORY` or `OFF` participant beside them)
  are unsupported: nothing is claimed.
* `file_atomic` and `file_mixed`: when each rollback file commits on its own
  with ordered durability (journal synced before the database is written;
  not `synchronous=OFF`), each file recovers `old` or `new`, but a crash can
  leave one file `new` and another `old`. `wal_atomic` and `wal_mixed` say the
  same for WAL files. This is the caveat of `lang_attach.html`.
* `usesSuperJournal_*`: SQLite's choice of protocol, kept separate: these
  say when `vdbeCommit` does not use a super-journal and do not feed the
  protocol theorems.
* Sidecar roles: `-shm` is transient (`recover_shm`: recovery ignores it),
  `-wal` holds committed data until checkpointed (`wal_needed`), and
  `-journal` is needed until the commit point (`journal_needed`). -/
public section
namespace Silmaril.Formats.Sqlite.Commit

theorem super_atomic {ι : Type} [DecidableEq ι] {p : ι → Bool} {s : RState ι}
    (h : SuperReachable p s) :
    (∀ i, p i = true → s.recover i = .old) ∨ (∀ i, p i = true → s.recover i = .new) :=
  Proofs.Formats.Sqlite.Commit.super_atomic h

theorem super_outside {ι : Type} [DecidableEq ι] {p : ι → Bool} {s : RState ι}
    (h : SuperReachable p s) (i : ι) (hi : p i = false) : s.recover i = .old :=
  Proofs.Formats.Sqlite.Commit.super_outside h i hi

theorem file_atomic {ι : Type} [DecidableEq ι] {p : ι → Bool} {s : FState ι}
    (h : FileReachable p s) (i : ι) : s.recover i = .old ∨ s.recover i = .new :=
  Proofs.Formats.Sqlite.Commit.file_atomic h i

theorem file_mixed {ι : Type} [DecidableEq ι] {p : ι → Bool} {i j : ι} (hij : i ≠ j)
    (hi : p i = true) : ∃ s, FileReachable p s ∧ s.recover i = .new ∧ s.recover j = .old :=
  Proofs.Formats.Sqlite.Commit.file_mixed hij hi

theorem journal_needed {ι : Type} [DecidableEq ι] {p : ι → Bool} {i : ι} (hi : p i = true) :
    ∃ s, FileReachable p s ∧ s.recover i = .old ∧
      ({ s with journal := upd s.journal i .absent } : FState ι).recover i = .torn :=
  Proofs.Formats.Sqlite.Commit.journal_needed hi

theorem wal_atomic {ι : Type} [DecidableEq ι] {p : ι → Bool} {s : WState ι}
    (h : WalReachable p s) (i : ι) : s.recover i = .old ∨ s.recover i = .new :=
  Proofs.Formats.Sqlite.Commit.wal_atomic h i

theorem wal_mixed {ι : Type} [DecidableEq ι] {p : ι → Bool} {i j : ι} (hij : i ≠ j)
    (hi : p i = true) : ∃ s, WalReachable p s ∧ s.recover i = .new ∧ s.recover j = .old :=
  Proofs.Formats.Sqlite.Commit.wal_mixed hij hi

theorem wal_needed {ι : Type} [DecidableEq ι] {p : ι → Bool} {i : ι} (hi : p i = true) :
    ∃ s, WalReachable p s ∧ s.recover i = .new ∧
      ({ s with wal := upd s.wal i .empty } : WState ι).recover i = .torn :=
  Proofs.Formats.Sqlite.Commit.wal_needed hi

theorem recover_shm {ι : Type} (s : WState ι) (shm : ι → Nat) :
    ({ s with shm } : WState ι).recover = s.recover := rfl

theorem usesSuperJournal_unnamed (ws : List Writer) : usesSuperJournal false ws = false := rfl

theorem usesSuperJournal_wal (m : Bool) {ws : List Writer} (h : ∀ w ∈ ws, w.mode = .wal) :
    usesSuperJournal m ws = false := by
  simp [usesSuperJournal, Proofs.Formats.Sqlite.Commit.nTrans_eq_zero_of_wal h]

theorem usesSuperJournal_single (m : Bool) {ws : List Writer} (h : ws.length ≤ 1) :
    usesSuperJournal m ws = false := by
  have := Proofs.Formats.Sqlite.Commit.nTrans_le_length ws
  simp [usesSuperJournal]; omega

/-- The stock fixture's sidecar names (`Attach/Fixtures/README.md`, j1/w1). -/
theorem stock_paths : Naming.stock.path "aux1.db" .journal = "aux1.db-journal" ∧
    Naming.stock.path "w.db" .wal = "w.db-wal" ∧ Naming.stock.path "w.db" .shm = "w.db-shm" := by
  decide +kernel

theorem usesSuperJournal_fixture :
    usesSuperJournal true [{ mode := .delete }, { mode := .delete }] = true := by decide

end Silmaril.Formats.Sqlite.Commit
