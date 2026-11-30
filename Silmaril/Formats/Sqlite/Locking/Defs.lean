module

/-! # Rollback-mode locking of the SQLite Unix VFS, as byte ranges

The `unix` VFS of SQLite 3.54.1 implements the five rollback lock levels of
`lockingv3.html` with POSIX advisory record locks (`fcntl`) on byte ranges of
the database file itself. There is no separate lock file. The bytes are fixed
in `sqlite3.c` (vendored amalgamation, lines 16890–16896): `PENDING_BYTE` =
`0x40000000`, `RESERVED_BYTE` = `PENDING_BYTE+1`, and the shared range of
`SHARED_SIZE` = 510 bytes from `SHARED_FIRST` = `PENDING_BYTE+2`. The page that
holds them, `PENDING_BYTE_PAGE` (72295), is never used for content.

`held` gives the record locks a connection holds at each level, and `step`
the locks each upgrade requests, following `unixLock` (42520–42700):

* `NONE → SHARED`: a read lock on `PENDING_BYTE`, then a read lock on the
  shared range, then the `PENDING_BYTE` lock is dropped;
* `SHARED → RESERVED`: a write lock on `RESERVED_BYTE`;
* `RESERVED → PENDING → EXCLUSIVE`: a write lock on `PENDING_BYTE` (the
  inserted `PENDING` state), then a write lock on the whole shared range;
* `SHARED → EXCLUSIVE` (hot-journal rollback): a write lock on the shared
  range only.

`posixUnlock` (42778) lowers to `SHARED` or `NONE`.

Abstractions: an upgrade is one atomic step. In particular the transient
`PENDING_BYTE` read lock held while acquiring `SHARED` is checked as part of
the request but never appears in `held`, so the window in which it blocks a
writer's `PENDING` request is not modelled. The model covers one database
file; locks, and the hot-journal recovery they guard, are per file. Each connection here is a
separate process: the per-inode bookkeeping that SQLite keeps between
connections of one process (`unixInodeInfo`) is not modelled. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Locking

def pendingByte : Nat := 0x40000000
def reservedByte : Nat := pendingByte + 1
def sharedFirst : Nat := pendingByte + 2
def sharedSize : Nat := 510

/-- The file a record lock is on. Rollback locking uses only `db`; the WAL
locks of `Locking.shmSlot` are on the `-shm` file. -/
inductive LockFile where
  | db
  | shm
deriving DecidableEq, Repr

inductive Mode where
  | read
  | write
deriving DecidableEq, Repr

/-- A POSIX record lock: `len` bytes from `start` of `file`. -/
structure ByteLock where
  file : LockFile := .db
  start : Nat
  len : Nat
  mode : Mode
deriving DecidableEq, Repr

/-- Two record locks of different owners conflict when they overlap on the
same file and either is a write lock. -/
def ByteLock.conflicts (a b : ByteLock) : Bool :=
  a.file == b.file && a.start < b.start + b.len && b.start < a.start + a.len &&
    (a.mode == .write || b.mode == .write)

/-- `a` covers `b`: same file, `b`'s bytes inside `a`'s, and at least as
strong a mode. Whatever conflicts with `b` conflicts with `a`. -/
def ByteLock.covers (a b : ByteLock) : Bool :=
  a.file == b.file && a.start ≤ b.start && b.start + b.len ≤ a.start + a.len &&
    (b.mode == .read || a.mode == .write)

/-- The lock levels of `lockingv3.html` (`NO_LOCK` … `EXCLUSIVE_LOCK`,
16828–16832). -/
inductive Level where
  | none
  | shared
  | reserved
  | pending
  | exclusive
deriving DecidableEq, Repr

def Level.rank : Level → Nat
  | .none => 0
  | .shared => 1
  | .reserved => 2
  | .pending => 3
  | .exclusive => 4

/-- A level together with how it was reached, which decides the byte locks
behind it: `exclusive true` came through `RESERVED` and `PENDING`. -/
inductive Hold where
  | none
  | shared
  | reserved
  | pending
  | exclusive (viaReserved : Bool)
deriving DecidableEq, Repr

def Hold.level : Hold → Level
  | .none => .none
  | .shared => .shared
  | .reserved => .reserved
  | .pending => .pending
  | .exclusive _ => .exclusive

def sharedRead : ByteLock := { start := sharedFirst, len := sharedSize, mode := .read }
def sharedWrite : ByteLock := { start := sharedFirst, len := sharedSize, mode := .write }
def reservedWrite : ByteLock := { start := reservedByte, len := 1, mode := .write }
def pendingRead : ByteLock := { start := pendingByte, len := 1, mode := .read }
def pendingWrite : ByteLock := { start := pendingByte, len := 1, mode := .write }

/-- The record locks held at each level. -/
def held : Hold → List ByteLock
  | .none => []
  | .shared => [sharedRead]
  | .reserved => [sharedRead, reservedWrite]
  | .pending => [sharedRead, reservedWrite, pendingWrite]
  | .exclusive false => [sharedWrite]
  | .exclusive true => [sharedWrite, reservedWrite, pendingWrite]

/-- Whether two holders' record locks conflict. -/
def Hold.conflicts (h k : Hold) : Bool :=
  (held h).any fun a => (held k).any fun b => a.conflicts b

/-- The compatibility of two holders in `lockingv3.html`: any number of
`SHARED` holders, at most one holder at `RESERVED` or above, and nobody else
beside an `EXCLUSIVE` one. -/
def compatible (a b : Level) : Bool :=
  a == .none || b == .none ||
    (a != .exclusive && b != .exclusive && (a.rank < 2 || b.rank < 2))

inductive Request where
  | shared
  | reserved
  | exclusive
deriving DecidableEq, Repr

/-- The record locks an upgrade asks for and the hold it reaches. -/
def step : Hold → Request → Option (List ByteLock × Hold)
  | .none, .shared => some ([pendingRead, sharedRead], .shared)
  | .shared, .reserved => some ([reservedWrite], .reserved)
  | .shared, .exclusive => some ([sharedWrite], .exclusive false)
  | .reserved, .exclusive => some ([pendingWrite], .pending)
  | .pending, .exclusive => some ([sharedWrite], .exclusive true)
  | _, _ => none

/-- Several connections (processes) on one database file. -/
abbrev State (ι : Type) := ι → Hold

def State.set {ι : Type} [DecidableEq ι] (s : State ι) (i : ι) (h : Hold) : State ι :=
  fun j => if j = i then h else s j

/-- One locking action. An upgrade succeeds only if none of the requested
record locks conflicts with another connection's (otherwise `SQLITE_BUSY`
and nothing changes, which is no step). -/
inductive Step {ι : Type} [DecidableEq ι] : State ι → State ι → Prop where
  | acquire (s : State ι) (i : ι) (r : Request) (ls : List ByteLock) (h : Hold)
      (hstep : step (s i) r = some (ls, h))
      (free : ∀ j, j ≠ i → ∀ a ∈ ls, ∀ b ∈ held (s j), a.conflicts b = false) :
      Step s (s.set i h)
  | unlockShared (s : State ι) (i : ι) (hi : (s i).level ≠ .none) : Step s (s.set i .shared)
  | unlockNone (s : State ι) (i : ι) : Step s (s.set i .none)

inductive Reachable {ι : Type} [DecidableEq ι] : State ι → Prop where
  | init : Reachable fun _ => .none
  | step {s t : State ι} : Reachable s → Step s t → Reachable t

/-- `PENDING_BYTE_PAGE` (72295): the page holding the lock bytes. -/
def lockBytePage (pageSize : Nat) : Nat := pendingByte / pageSize + 1

/-- Every record lock rollback locking ever takes. -/
def allLocks : List ByteLock :=
  [sharedRead, sharedWrite, reservedWrite, pendingRead, pendingWrite]

/-! ## WAL-mode locks

In WAL mode readers and writers lock bytes of the `-shm` file (`unixShmLock`,
45938): `SQLITE_SHM_NLOCK` = 8 slots (1932) from `UNIX_SHM_BASE` =
`(22+8)*4` = 120, with the dead-man switch at `UNIX_SHM_DMS` = 128 (45256).
Slot 0 is the write lock, 1 the checkpoint lock, 2 the recovery lock and
3–7 the read marks (`WAL_WRITE_LOCK` … `WAL_READ_LOCK(I)`, 67166–67171). -/

def shmBase : Nat := (22 + 8) * 4
def shmDms : Nat := shmBase + 8

inductive WalLock where
  | write
  | checkpoint
  | recover
  | read (i : Fin 5)
deriving DecidableEq, Repr

def WalLock.slot : WalLock → Nat
  | .write => 0
  | .checkpoint => 1
  | .recover => 2
  | .read i => 3 + i.val

def WalLock.byteLock (l : WalLock) (m : Mode) : ByteLock :=
  { file := .shm, start := shmBase + l.slot, len := 1, mode := m }

end Silmaril.Formats.Sqlite.Locking
