module

/-! # Crash atomicity of SQLite commits: super-journal versus per file

Abstract crash models of one write transaction over several database files,
following SQLite 3.54.1 (`vdbeCommit`, `sqlite3.c` 90404–90660;
`pager_playback`, 61831; `atomiccommit.html`, `wal.html`, `lang_attach.html`).
Each file's content is `old`, `torn` (partly overwritten) or `new`. A state
is what survives a crash: the files on disk. Volatile control state
(`phase`, `done`) only orders the steps. `recover` is what the next opener
reads after hot-journal rollback or WAL recovery.

* `usesSuperJournal` is the selection in `vdbeCommit`: a super-journal is
  used when the main database has a file name and at least two write
  participants have a rollback journal (`DELETE`, `PERSIST` or `TRUNCATE`),
  `synchronous` other than `OFF`, and are not in-memory (90420–90490).
* `SuperStep` is the multi-file rollback protocol: child journals, then the
  super-journal (90560–90600), the super-journal name in every child journal
  and the database writes (`sqlite3BtreeCommitPhaseOne(pBt, zSuper)`, 90616),
  then deleting the super-journal, which is the commit point (90630). A child
  journal naming a super-journal that no longer exists is not rolled back
  (`pager_playback`, 61855–61863).
* `FileStep` is the simple case, used otherwise: each file commits on its
  own by invalidating its own journal. It assumes ordered durability: the
  journal is synced before database pages are overwritten (`writeDb` needs a
  hot journal), which `synchronous=OFF` does not provide.
* Recovery is per file: each opener plays back its own file's hot journal or
  WAL; nothing recovers several files together except through the
  super-journal's existence.
* `WalStep` is one WAL file: frames are appended to `-wal`, a commit frame
  commits, checkpoints copy frames into the database, and `-shm` holds only
  the reconstructible wal-index.

Sidecar names are abstracted by `Naming`; `Naming.stock` is the `unix` VFS
default (`-journal` 63928, `-wal` 63942, `-shm` 45659). -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Commit

/-! ## Sidecar files -/

inductive Sidecar where
  /-- Rollback journal: undo information, needed until the commit point. -/
  | journal
  /-- Write-ahead log: committed content until it is checkpointed. -/
  | wal
  /-- Wal-index: shared memory, rebuilt from `-wal` by recovery. -/
  | shm
deriving DecidableEq, Repr

/-- Suffixes of the sidecar files. VFS builds may change them (for example
`SQLITE_ENABLE_8_3_NAMES`); nothing here depends on the stock values. -/
structure Naming where
  journal : String
  wal : String
  shm : String
deriving DecidableEq, Repr

def Naming.stock : Naming := { journal := "-journal", wal := "-wal", shm := "-shm" }

def Naming.path (n : Naming) (db : String) : Sidecar → String
  | .journal => db ++ n.journal
  | .wal => db ++ n.wal
  | .shm => db ++ n.shm

/-- The super-journal is named after the main database file: `-mj`, six
random hex digits, `9` and two more (90546). -/
def superJournalPath (mainPath tag : String) : String := mainPath ++ "-mj" ++ tag

/-! ## Which commit protocol runs -/

/-- `PAGER_JOURNALMODE_*`, in the order of `aMJNeeded` (90431). -/
inductive JournalMode where
  | delete
  | persist
  | off
  | truncate
  | memory
  | wal
deriving DecidableEq, Repr

/-- `aMJNeeded`. -/
def JournalMode.superCandidate : JournalMode → Bool
  | .delete | .persist | .truncate => true
  | .off | .memory | .wal => false

/-- A database with an open write transaction at `COMMIT`. -/
structure Writer where
  mode : JournalMode
  /-- `safety_level == PAGER_SYNCHRONOUS_OFF`. -/
  syncOff : Bool := false
  /-- `sqlite3PagerIsMemdb`. -/
  memdb : Bool := false
deriving DecidableEq, Repr

/-- `nTrans`. -/
def nTrans (ws : List Writer) : Nat :=
  (ws.filter fun w => !w.syncOff && w.mode.superCandidate && !w.memdb).length

/-- The configurations `SuperStep` represents: an on-disk database in
`DELETE`, `PERSIST` or `TRUNCATE` journal mode with `synchronous` on. For
other modes in the same transaction (mixed-mode commits) the model says
nothing. This is documentation of scope; no theorem takes it as a premise. -/
def Writer.superSupported (w : Writer) : Bool :=
  w.mode.superCandidate && !w.syncOff && !w.memdb

/-- Whether `vdbeCommit` takes the super-journal branch. This is SQLite's
selection only; the protocol theorems below do not depend on it. `mainNamed` is
`sqlite3BtreeGetFilename(db->aDb[0].pBt)` being non-empty: false for
`:memory:` and temporary main databases. -/
def usesSuperJournal (mainNamed : Bool) (ws : List Writer) : Bool :=
  mainNamed && 2 ≤ nTrans ws

/-! ## Crash states -/

inductive Image where
  | old
  | torn
  | new
deriving DecidableEq, Repr

inductive Journal where
  | absent
  /-- A synced rollback journal: hot. -/
  | hot
  /-- A hot journal that also names the super-journal. -/
  | linked
deriving DecidableEq, Repr

def upd {ι α : Type} [DecidableEq ι] (f : ι → α) (i : ι) (a : α) : ι → α :=
  fun j => if j = i then a else f j

/-! ### Rollback journals with a super-journal -/

inductive Phase where
  | prepare
  | linking
  | committed
deriving DecidableEq, Repr

structure RState (ι : Type) where
  /-- Volatile: lost in a crash, used only to order steps. -/
  phase : Phase
  /-- The super-journal file exists. -/
  super : Bool
  db : ι → Image
  journal : ι → Journal

def RState.init {ι : Type} : RState ι :=
  { phase := .prepare, super := false, db := fun _ => .old, journal := fun _ => .absent }

/-- The protocol over the participants `p`. Steps between two syncs may
persist in any order, so each file's step is separate. -/
inductive SuperStep {ι : Type} [DecidableEq ι] (p : ι → Bool) : RState ι → RState ι → Prop where
  | openJournal (s : RState ι) (i : ι) (hp : p i = true) (hph : s.phase = .prepare)
      (hj : s.journal i = .absent) : SuperStep p s { s with journal := upd s.journal i .hot }
  | writeDb (s : RState ι) (i : ι) (img : Image) (hp : p i = true)
      (hph : s.phase ≠ .committed) (hj : s.journal i ≠ .absent) (himg : img ≠ .old) :
      SuperStep p s { s with db := upd s.db i img }
  | createSuper (s : RState ι) (hph : s.phase = .prepare) :
      SuperStep p s { s with super := true, phase := .linking }
  | link (s : RState ι) (i : ι) (hp : p i = true) (hph : s.phase = .linking)
      (hj : s.journal i = .hot) : SuperStep p s { s with journal := upd s.journal i .linked }
  /-- Deleting the super-journal: every participant's journal names it and
  every participant's database is written and synced. -/
  | commit (s : RState ι) (hph : s.phase = .linking)
      (hall : ∀ i, p i = true → s.journal i = .linked ∧ s.db i = .new) :
      SuperStep p s { s with super := false, phase := .committed }
  | finish (s : RState ι) (i : ι) (hp : p i = true) (hph : s.phase = .committed) :
      SuperStep p s { s with journal := upd s.journal i .absent }

inductive SuperReachable {ι : Type} [DecidableEq ι] (p : ι → Bool) : RState ι → Prop where
  | init : SuperReachable p RState.init
  | step {s t : RState ι} : SuperReachable p s → SuperStep p s t → SuperReachable p t

/-- Hot-journal rollback: a journal is played back unless it names a
super-journal that no longer exists. -/
def RState.recover {ι : Type} (s : RState ι) (i : ι) : Image :=
  match s.journal i with
  | .hot => .old
  | .linked => if s.super then .old else s.db i
  | .absent => s.db i

/-! ### Each file on its own -/

structure FState (ι : Type) where
  /-- Volatile: this file has committed. -/
  done : ι → Bool
  db : ι → Image
  journal : ι → Journal

def FState.init {ι : Type} : FState ι :=
  { done := fun _ => false, db := fun _ => .old, journal := fun _ => .absent }

inductive FileStep {ι : Type} [DecidableEq ι] (p : ι → Bool) : FState ι → FState ι → Prop where
  | openJournal (s : FState ι) (i : ι) (hp : p i = true) (hd : s.done i = false)
      (hj : s.journal i = .absent) : FileStep p s { s with journal := upd s.journal i .hot }
  | writeDb (s : FState ι) (i : ι) (img : Image) (hp : p i = true) (hd : s.done i = false)
      (hj : s.journal i = .hot) (himg : img ≠ .old) : FileStep p s { s with db := upd s.db i img }
  /-- Deleting, truncating or zeroing this file's journal. -/
  | commit (s : FState ι) (i : ι) (hp : p i = true) (hd : s.done i = false)
      (hj : s.journal i = .hot) (hdb : s.db i = .new) :
      FileStep p s { s with journal := upd s.journal i .absent, done := upd s.done i true }

inductive FileReachable {ι : Type} [DecidableEq ι] (p : ι → Bool) : FState ι → Prop where
  | init : FileReachable p FState.init
  | step {s t : FState ι} : FileReachable p s → FileStep p s t → FileReachable p t

def FState.recover {ι : Type} (s : FState ι) (i : ι) : Image :=
  match s.journal i with
  | .absent => s.db i
  | _ => .old

/-! ### WAL files -/

inductive Wal where
  | empty
  /-- Frames without a durable commit frame. -/
  | frames
  /-- Frames ending in a synced commit frame. -/
  | committed
deriving DecidableEq, Repr

structure WState (ι : Type) where
  db : ι → Image
  wal : ι → Wal
  /-- Wal-index contents: arbitrary, never trusted by recovery. -/
  shm : ι → Nat

def WState.init {ι : Type} : WState ι :=
  { db := fun _ => .old, wal := fun _ => .empty, shm := fun _ => 0 }

inductive WalStep {ι : Type} [DecidableEq ι] (p : ι → Bool) : WState ι → WState ι → Prop where
  | append (s : WState ι) (i : ι) (hp : p i = true) (hdb : s.db i = .old)
      (hw : s.wal i = .empty) : WalStep p s { s with wal := upd s.wal i .frames }
  | commit (s : WState ι) (i : ι) (hp : p i = true) (hw : s.wal i = .frames) :
      WalStep p s { s with wal := upd s.wal i .committed }
  | checkpoint (s : WState ι) (i : ι) (img : Image) (hp : p i = true)
      (hw : s.wal i = .committed) (himg : img ≠ .old) : WalStep p s { s with db := upd s.db i img }
  /-- Restarting the log after a complete checkpoint. -/
  | reset (s : WState ι) (i : ι) (hp : p i = true) (hw : s.wal i = .committed)
      (hdb : s.db i = .new) : WalStep p s { s with wal := upd s.wal i .empty }
  | shm (s : WState ι) (i : ι) (v : Nat) : WalStep p s { s with shm := upd s.shm i v }

inductive WalReachable {ι : Type} [DecidableEq ι] (p : ι → Bool) : WState ι → Prop where
  | init : WalReachable p WState.init
  | step {s t : WState ι} : WalReachable p s → WalStep p s t → WalReachable p t

/-- WAL recovery: the database plus the committed frames of `-wal`. The
`-shm` file is not read. -/
def WState.recover {ι : Type} (s : WState ι) (i : ι) : Image :=
  match s.wal i with
  | .committed => .new
  | _ => s.db i

end Silmaril.Formats.Sqlite.Commit
