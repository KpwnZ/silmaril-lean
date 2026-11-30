module

/-! # ATTACH, DETACH and schema-name resolution on one SQLite connection

An abstract model of the database list (`db->aDb[]`) of one SQLite 3.54.1
connection. It covers `ATTACH`, `DETACH`, the reserved `main` and `temp`
slots, qualified and unqualified table lookup, and a restricted snapshot query
(a projected inner equijoin of two named tables). References are to the
vendored amalgamation `corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c`
(SHA-256 in `corpus/sqlite/upstream.sha256`) and to the 3.54.1 documentation
page `lang_attach.html`. `README.md` lists the omissions.

* `Conn.slots` is `aDb[]`: index 0 is `main`, index 1 is `temp`, and attached
  databases follow in attachment order, as `sqlite3CollapseDatabaseArray`
  (127381) keeps them.
* Every slot has its own `handle`, standing for its `Btree`/`Pager`. Two
  slots opened on the same file are distinct handles: outside shared-cache
  mode stock SQLite opens a second pager on the same file. They still share
  one physical file, named by the identity token the VFS supplies
  (`Source.file`'s `ident`, for example a device and inode pair), not by the
  path string. `Conn.commit` propagates a committed write to every slot on
  that file; `Conn.setSchema` replaces one slot's contents only.
* A query reads one `Conn` value: the contents each slot holds at that
  point. SQLite takes a read transaction on each database file separately,
  when the statement first touches it; nothing here asserts a global instant
  or that reads of different files are mutually consistent.
* Schema names compare with ASCII case folding (`sqlite3StrICmp`), and slot 0
  also answers to `main` whatever its own name is (`sqlite3DbIsNamed`, 125905).
* The temp database is opened lazily: until then its `Btree` pointer is null,
  `DETACH temp` reports "no such database" and `PRAGMA database_list` skips it.
-/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Attach

/-- ASCII case folding, the equivalence `sqlite3StrICmp` decides
(`sqlite3UpperToLower` maps only `A`–`Z`, as `Char.toLower` does). -/
def fold (s : String) : List Char := s.toList.map Char.toLower

/-- `sqlite3StrICmp a b == 0`. -/
def nameEq (a b : String) : Bool := fold a == fold b

/-- Stored values, restricted to what the fixture query reads. -/
inductive Value where
  | null
  | int (i : Int)
  | text (s : String)
deriving DecidableEq, Repr

abbrev Row := List Value

/-- `a = b` for two columns without affinity (declared with no type, BLOB
affinity) under the default `BINARY` collation: values of different storage
classes are never equal and `NULL` equals nothing. -/
def Value.sqlEq : Value → Value → Bool
  | .int a, .int b => a == b
  | .text a, .text b => a == b
  | _, _ => false

structure Table where
  name : String
  rows : List Row
deriving DecidableEq, Repr

/-- The tables of one schema (`Schema.tblHash`), keyed case-insensitively. -/
abbrev Schema := List Table

def Schema.find? (s : Schema) (t : String) : Option Table :=
  List.find? (fun x => nameEq x.name t) s

/-- What `ATTACH` opened: a named file, `:memory:`, or `''` (a private
temporary file). A named file carries the physical identity the VFS reports
for it; two paths with the same `ident` are the same file. -/
inductive Source where
  | file (path : String) (ident : Nat)
  | memory
  | anonymous
deriving DecidableEq, Repr

/-- `sqlite3BtreeTxnState`. -/
inductive Txn where
  | none
  | read
  | write
deriving DecidableEq, Repr

/-- One entry of `db->aDb[]`. -/
structure Slot where
  /-- `zDbSName`. -/
  name : String
  source : Source
  /-- The identity of the slot's `Btree`/`Pager`. -/
  handle : Nat
  /-- `pBt != 0`. Only the temp slot is ever unopened. -/
  opened : Bool := true
  schema : Schema := []
  txn : Txn := .none
  inBackup : Bool := false
deriving DecidableEq, Repr

structure Conn where
  slots : List Slot
  /-- The next fresh handle. -/
  nextHandle : Nat
  /-- `SQLITE_LIMIT_ATTACHED`; the compile-time default is
  `SQLITE_MAX_ATTACHED` = 10 (14967). -/
  limit : Nat := 10
deriving DecidableEq, Repr

/-- `sqlite3_open` on `src`: `main` holds `contents` and `temp` is not yet
opened. -/
def Conn.open (src : Source) (contents : Schema) (limit : Nat := 10) : Conn where
  slots := [{ name := "main", source := src, handle := 0, schema := contents },
            { name := "temp", source := .anonymous, handle := 1, opened := false }]
  nextHandle := 2
  limit := limit

/-- `sqlite3DbIsNamed(db, i, n)` (125905). -/
def isNamed (i : Nat) (s : Slot) (n : String) : Bool :=
  nameEq s.name n || (i == 0 && nameEq "main" n)

/-- The first `(index, slot)` satisfying `p`, counting from `i`. -/
def findFrom (p : Nat → Slot → Bool) : Nat → List Slot → Option (Nat × Slot)
  | _, [] => none
  | i, s :: ss => if p i s then some (i, s) else findFrom p (i + 1) ss

inductive AttachError where
  /-- "too many attached databases - max %d" (126024). -/
  | tooMany
  /-- "database %s is already in use" (126032). -/
  | inUse
deriving DecidableEq, Repr

/-- `ATTACH src AS name`, where `contents` is the schema the opened file
holds. The two checks run in the order of `attachFunc` (126023–126035); the
name check does not skip the unopened temp slot. -/
def attach (c : Conn) (src : Source) (name : String) (contents : Schema) :
    Except AttachError Conn :=
  if c.limit + 2 ≤ c.slots.length then .error .tooMany
  else if (findFrom (fun i s => isNamed i s name) 0 c.slots).isSome then .error .inUse
  else .ok { c with
    slots := c.slots ++ [{ name, source := src, handle := c.nextHandle, schema := contents }]
    nextHandle := c.nextHandle + 1 }

inductive DetachError where
  /-- "no such database: %s" (126191). -/
  | noSuch
  /-- "cannot detach database %s" (126195). -/
  | cannotDetach
  /-- "database %s is locked" (126201). -/
  | locked
deriving DecidableEq, Repr

/-- `DETACH name` (`detachFunc`, 126170): unopened slots are skipped, slots 0
and 1 cannot be detached, and a slot inside a transaction or a backup is
locked. -/
def detach (c : Conn) (name : String) : Except DetachError Conn :=
  match findFrom (fun i s => s.opened && isNamed i s name) 0 c.slots with
  | none => .error .noSuch
  | some (i, s) =>
    if i < 2 then .error .cannotDetach
    else if s.txn != .none || s.inBackup then .error .locked
    else .ok { c with slots := c.slots.eraseIdx i }

/-- The physical file of a source, if it has one that others could share. -/
def Source.fileId : Source → Option Nat
  | .file _ ident => some ident
  | _ => none

/-- Two slots read the same physical file: the same handle, or named files
with the same VFS identity. `:memory:` and private temporary databases are
shared by nobody. -/
def Slot.sameFile (s t : Slot) : Bool :=
  s.handle == t.handle || (s.source.fileId.isSome && s.source.fileId == t.source.fileId)

/-- A committed write through slot `i`: the file now holds `f` of the
contents slot `i` read, and every slot on the same physical file reads the
new contents (at its next read transaction). This models only a write that
succeeded: there is no guard on the aliases' `txn`, and stock SQLite (without
shared cache) refuses the writer's `EXCLUSIVE` lock with `SQLITE_BUSY` while
another connection or alias holds a read lock on the file. -/
def Conn.commit (c : Conn) (i : Nat) (f : Schema → Schema) : Conn :=
  match c.slots[i]? with
  | none => c
  | some s =>
    { c with slots := c.slots.map fun t => if s.sameFile t then { t with schema := f s.schema } else t }

/-- Abstract replacement of slot `i`'s contents alone, for example a snapshot
that slot already captured. It is not a committed write when another slot
shares the file: use `Conn.commit` for that. -/
def Conn.setSchema (c : Conn) (i : Nat) (f : Schema → Schema) : Conn :=
  { c with slots := c.slots.modify i fun s => { s with schema := f s.schema } }

/-- Open the temp database (the first use of a TEMP object). -/
def Conn.openTemp (c : Conn) : Conn :=
  { c with slots := c.slots.modify 1 fun s => { s with opened := true } }

/-- The slot index a qualifier names (`sqlite3FindTable`, 127126–127137):
the first slot whose name matches, else slot 0 for `main`. -/
def Conn.schemaIndex? (c : Conn) (db : String) : Option Nat :=
  match (c.slots.map Slot.name).findIdx? (nameEq · db) with
  | some i => some i
  | none => if nameEq db "main" && !c.slots.isEmpty then some 0 else none

/-- `schema.table`. -/
def Conn.locateQualified (c : Conn) (db t : String) : Option (Nat × Table) := do
  let i ← c.schemaIndex? db
  let s ← c.slots[i]?
  let x ← s.schema.find? t
  pure (i, x)

/-- The unqualified search order of `sqlite3FindTable` (127155–127166):
temp, then main, then attached databases in attachment order. -/
def searchOrder (n : Nat) : List Nat := [1, 0] ++ List.range' 2 (n - 2)

/-- Unqualified `table`. -/
def Conn.locateUnqualified (c : Conn) (t : String) : Option (Nat × Table) :=
  (searchOrder c.slots.length).findSome? fun i =>
    (c.slots[i]?).bind fun s => (s.schema.find? t).map fun x => (i, x)

/-- A possibly qualified table name. -/
structure QName where
  schema : Option String := none
  table : String
deriving DecidableEq, Repr

def Conn.locate (c : Conn) (q : QName) : Option (Nat × Table) :=
  match q.schema with
  | some db => c.locateQualified db q.table
  | none => c.locateUnqualified q.table

inductive Side where
  | left
  | right
deriving DecidableEq, Repr

/-- `SELECT <project> FROM <left> AS a JOIN <right> AS b ON a.<leftKey> =
b.<rightKey>`, columns by position, keys of no affinity. -/
structure JoinQuery where
  left : QName
  right : QName
  leftKey : Nat
  rightKey : Nat
  project : List (Side × Nat)
deriving DecidableEq, Repr

def col (r : Row) (k : Nat) : Value := r.getD k .null

def JoinQuery.output (q : JoinQuery) (a b : Row) : Row :=
  q.project.map fun p => match p.1 with
    | .left => col a p.2
    | .right => col b p.2

/-- The join of two resolved tables, as a nested loop. SQL fixes no row
order; the theorems speak of membership and the fixtures compare up to
permutation. -/
def JoinQuery.join (q : JoinQuery) (l r : Table) : List Row :=
  l.rows.flatMap fun a =>
    (r.rows.filter fun b => (col a q.leftKey).sqlEq (col b q.rightKey)).map (q.output a)

/-- Evaluate against one snapshot of the connection's schemas: `none` is
"no such table". -/
def JoinQuery.eval (c : Conn) (q : JoinQuery) : Option (List Row) := do
  let (_, l) ← c.locate q.left
  let (_, r) ← c.locate q.right
  pure (q.join l r)

/-- Well-formed database lists: what `sqlite3_open`, `attachFunc` and
`detachFunc` maintain. -/
structure Conn.WF (c : Conn) : Prop where
  main : ∃ s, c.slots[0]? = some s ∧ s.opened = true
  temp : ∃ s, c.slots[1]? = some s ∧ s.name = "temp"
  /-- Names are distinct up to case. -/
  names : c.slots.Pairwise fun a b => fold a.name ≠ fold b.name
  /-- Only slot 0 answers to `main`. -/
  mainAlias : ∀ k s, 1 ≤ k → c.slots[k]? = some s → fold s.name ≠ fold "main"
  /-- Every slot past temp is opened. -/
  attachedOpen : ∀ k s, 2 ≤ k → c.slots[k]? = some s → s.opened = true
  /-- Handles are distinct and below `nextHandle`. -/
  handles : c.slots.Pairwise fun a b => a.handle ≠ b.handle
  fresh : ∀ s ∈ c.slots, s.handle < c.nextHandle

end Silmaril.Formats.Sqlite.Attach
