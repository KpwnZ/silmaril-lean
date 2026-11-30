module
public import Silmaril.Formats.Sqlite.Attach.Defs

/-! # The stock ATTACH session, replayed in the model

`Fixtures/README.md` holds the SQL script, the native SQLite 3.54.1 output and
the file hashes. These definitions replay the same session: the schemas are
the tables the script creates, given to `attach` as the contents of each
file. The VFS identities are 0 for `main.db`, 1 for `aux1.db` and 2 for
`aux2.db`. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Attach.Fixtures

def mainT : Table := { name := "t", rows := [[.int 1, .text "main-1"], [.int 2, .text "main-2"]] }
def auxT : Table := { name := "t", rows := [[.int 1, .text "aux-1"]] }
def auxU : Table :=
  { name := "u", rows := [[.int 1, .text "u1"], [.int 2, .text "u2"], [.int 2, .text "u2b"],
                          [.null, .text "un"]] }
def aux2U : Table := { name := "u", rows := [[.int 2, .text "z"]] }
def tempT : Table := { name := "t", rows := [[.int 9, .text "temp-9"]] }

/-- The value of a successful step (the fixtures prove each step succeeds). -/
def okOr {ε : Type} (e : Except ε Conn) (d : Conn) : Conn := match e with
  | .ok c => c
  | .error _ => d

/-- The error of a failed step. -/
def errorOf {ε α : Type} (e : Except ε α) : Option ε := match e with
  | .ok _ => none
  | .error x => some x

/-- `main.db` opened (script line 4). -/
def c₀ : Conn := Conn.open (.file "main.db" 0) [mainT]
/-- `ATTACH 'aux1.db' AS aux` (line 7). -/
def c₁ : Conn := okOr (attach c₀ (.file "aux1.db" 1) "aux" [auxT, auxU]) c₀
/-- `ATTACH 'aux2.db' AS aux2` (line 12). -/
def c₂ : Conn := okOr (attach c₁ (.file "aux2.db" 2) "aux2" [aux2U]) c₁
/-- `ATTACH 'aux1.db' AS again` (line 15): the same file a second time. -/
def conn : Conn := okOr (attach c₂ (.file "aux1.db" 1) "again" [auxT, auxU]) c₂

/-- `SELECT <column k> FROM q`. -/
def scan (c : Conn) (q : QName) (k : Nat) : Option (List Value) :=
  (c.locate q).map fun r => r.2.rows.map (col · k)

def joinOn (l r : QName) : JoinQuery :=
  { left := l, right := r, leftKey := 0, rightKey := 0, project := [(.left, 1), (.right, 1)] }

/-- `PRAGMA database_list` without the file column: opened slots only. -/
def databaseList (c : Conn) : List (Nat × String) :=
  ((List.range c.slots.length).zip c.slots).filterMap fun (i, s) =>
    if s.opened then some (i, s.name) else none

/-- `CREATE TEMP TABLE t …; INSERT …` (script lines 34–35). -/
def withTemp : Conn := (conn.openTemp).setSchema 1 fun _ => [tempT]

/-- `BEGIN; SELECT … FROM aux2.u` leaves a read transaction on `aux2`
(script lines 41–42). -/
def withRead : Conn :=
  { withTemp with slots := withTemp.slots.modify 3 fun s => { s with txn := .read } }

/-- A committed insert through `aux` (not in the script): `u` gains a row. -/
def addU : Schema → Schema := List.map fun t =>
  if t.name = "u" then { t with rows := t.rows ++ [[.int 1, .text "u1b"]] } else t

def committedAux : Conn := conn.commit 2 addU

/-- The same change applied to slot 2 alone. -/
def replacedAux : Conn := conn.setSchema 2 addU

/-- `COMMIT; DETACH aux2` (lines 44–45). -/
def detached : Conn := okOr (detach withTemp "aux2") withTemp

end Silmaril.Formats.Sqlite.Attach.Fixtures
