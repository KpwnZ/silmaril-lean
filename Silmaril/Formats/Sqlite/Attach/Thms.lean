module
public import Silmaril.Formats.Sqlite.Attach.Defs
import Silmaril.Proofs.Formats.Sqlite.Attach

/-! # ATTACH and DETACH: invariants, precedence and separation

* Well-formedness (`Conn.WF`: distinct case-folded names, `main` only on slot
  0, distinct fresh handles) holds after `sqlite3_open` and is kept by every
  successful `ATTACH` and `DETACH`.
* Every attached slot gets a fresh handle, so attaching one file twice gives
  two distinct handles (`attach_handle_fresh`) on one physical file.
* `main` and `temp` can be neither attached over nor detached. While temp is
  unopened, `DETACH temp` is "no such database", as in stock SQLite.
* `DETACH` undoes a successful `ATTACH` exactly.
* Committed writes (`Conn.commit`) reach every slot on the same physical
  file (`commit_alias`) and nothing else (`commit_other`). A qualified lookup
  or equijoin is unchanged by a committed write to a file that neither of its
  slots is on (`eval_commit`); aliases of the written file do see it
  (`Fixtures.commit_shared`).
* `locateQualified_setSchema` and `eval_setSchema` are about abstract
  replacement of one slot's contents (an already-captured snapshot), not
  committed writes: `setSchema` does not reach same-file aliases
  (`Fixtures.replace_local`).
* Attaching another database leaves qualified lookups and joins unchanged. Unqualified lookup is not separated in that sense: a TEMP table
  shadows main (`Fixtures/Thms.lean` shows it), but an `ATTACH` never changes a
  lookup that already resolved (least recently attached wins).
-/
public section
namespace Silmaril.Formats.Sqlite.Attach

theorem open_wf (src : Source) (contents : Schema) (limit : Nat) :
    (Conn.open src contents limit).WF :=
  Proofs.Formats.Sqlite.Attach.open_wf src contents limit

theorem attach_wf {c c' : Conn} {src : Source} {n : String} {x : Schema}
    (wf : c.WF) (h : attach c src n x = .ok c') : c'.WF :=
  Proofs.Formats.Sqlite.Attach.attach_wf wf h

theorem detach_wf {c c' : Conn} {n : String} (wf : c.WF) (h : detach c n = .ok c') : c'.WF :=
  Proofs.Formats.Sqlite.Attach.detach_wf wf h

/-- A successful `ATTACH` appends exactly one slot, with a handle no existing
slot has. -/
theorem attach_slots {c c' : Conn} {src : Source} {n : String} {x : Schema}
    (h : attach c src n x = .ok c') :
    c'.slots = c.slots ++ [{ name := n, source := src, handle := c.nextHandle, schema := x }] :=
  Proofs.Formats.Sqlite.Attach.attach_slots h

theorem attach_handle_fresh {c c' : Conn} {src : Source} {n : String} {x : Schema}
    (wf : c.WF) (_ : attach c src n x = .ok c') : ∀ s ∈ c.slots, s.handle ≠ c.nextHandle :=
  fun s hs => Nat.ne_of_lt (wf.fresh s hs)

theorem attach_reserved {c : Conn} {src : Source} {n : String} {x : Schema} (wf : c.WF)
    (hlen : c.slots.length < c.limit + 2) (h : fold n = fold "main" ∨ fold n = fold "temp") :
    attach c src n x = .error .inUse :=
  Proofs.Formats.Sqlite.Attach.attach_reserved wf hlen h

theorem detach_main {c : Conn} {n : String} (wf : c.WF) (h : fold n = fold "main") :
    detach c n = .error .cannotDetach :=
  Proofs.Formats.Sqlite.Attach.detach_main wf h

theorem detach_temp {c : Conn} {n : String} (wf : c.WF) (h : fold n = fold "temp") :
    ∃ t, c.slots[1]? = some t ∧
      detach c n = .error (if t.opened then .cannotDetach else .noSuch) :=
  Proofs.Formats.Sqlite.Attach.detach_temp wf h

theorem detach_attach {c c' : Conn} {src : Source} {n : String} {x : Schema} (wf : c.WF)
    (h : attach c src n x = .ok c') : detach c' n = .ok { c' with slots := c.slots } :=
  Proofs.Formats.Sqlite.Attach.detach_attach wf h

/-- Abstract slot replacement only; see `locateQualified_commit` for committed
writes. -/
theorem locateQualified_setSchema {c : Conn} {db t : String} {i j : Nat} (f : Schema → Schema)
    (hi : c.schemaIndex? db = some i) (hj : j ≠ i) :
    (c.setSchema j f).locateQualified db t = c.locateQualified db t :=
  Proofs.Formats.Sqlite.Attach.locateQualified_setSchema f hi hj

theorem schemaIndex?_attach {c c' : Conn} {src : Source} {n : String} {x : Schema} {db : String}
    {i : Nat} (wf : c.WF) (h : attach c src n x = .ok c') (hi : c.schemaIndex? db = some i) :
    c'.schemaIndex? db = some i :=
  Proofs.Formats.Sqlite.Attach.schemaIndex?_attach wf h hi

theorem locateQualified_attach {c c' : Conn} {src : Source} {n : String} {x : Schema}
    {db t : String} {i : Nat} (wf : c.WF) (h : attach c src n x = .ok c')
    (hi : c.schemaIndex? db = some i) : c'.locateQualified db t = c.locateQualified db t :=
  Proofs.Formats.Sqlite.Attach.locateQualified_attach wf h hi

theorem locateUnqualified_temp {c : Conn} {t : String} {s : Slot} {y : Table}
    (hs : c.slots[1]? = some s) (hy : s.schema.find? t = some y) :
    c.locateUnqualified t = some (1, y) :=
  Proofs.Formats.Sqlite.Attach.locateUnqualified_temp hs hy

theorem locateUnqualified_main {c : Conn} {t : String} {s₀ s₁ : Slot} {y : Table}
    (h₁ : c.slots[1]? = some s₁) (hn : s₁.schema.find? t = none)
    (h₀ : c.slots[0]? = some s₀) (hy : s₀.schema.find? t = some y) :
    c.locateUnqualified t = some (0, y) :=
  Proofs.Formats.Sqlite.Attach.locateUnqualified_main h₁ hn h₀ hy

theorem locateUnqualified_attach {c c' : Conn} {src : Source} {n : String} {x : Schema}
    {t : String} {r : Nat × Table} (wf : c.WF) (h : attach c src n x = .ok c')
    (hr : c.locateUnqualified t = some r) : c'.locateUnqualified t = some r :=
  Proofs.Formats.Sqlite.Attach.locateUnqualified_attach wf h hr

theorem mem_join (q : JoinQuery) (l r : Table) (row : Row) :
    row ∈ q.join l r ↔ ∃ a ∈ l.rows, ∃ b ∈ r.rows,
      (col a q.leftKey).sqlEq (col b q.rightKey) = true ∧ row = q.output a b :=
  Proofs.Formats.Sqlite.Attach.mem_join q l r row

theorem sqlEq_null_left (v : Value) : Value.null.sqlEq v = false := by cases v <;> rfl
theorem sqlEq_null_right (v : Value) : v.sqlEq .null = false := by cases v <;> rfl

/-- Abstract slot replacement only (an already-captured snapshot); for
committed writes see `eval_commit`. -/
theorem eval_setSchema {c : Conn} {q : JoinQuery} {dl dr : String} {i k j : Nat}
    (f : Schema → Schema) (hl : q.left.schema = some dl) (hr : q.right.schema = some dr)
    (hi : c.schemaIndex? dl = some i) (hk : c.schemaIndex? dr = some k) (hji : j ≠ i)
    (hjk : j ≠ k) : JoinQuery.eval (c.setSchema j f) q = JoinQuery.eval c q :=
  Proofs.Formats.Sqlite.Attach.eval_setSchema f hl hr hi hk hji hjk

theorem eval_attach {c c' : Conn} {src : Source} {n : String} {x : Schema} {q : JoinQuery}
    {dl dr : String} {i k : Nat} (wf : c.WF) (h : attach c src n x = .ok c')
    (hl : q.left.schema = some dl) (hr : q.right.schema = some dr)
    (hi : c.schemaIndex? dl = some i) (hk : c.schemaIndex? dr = some k) :
    JoinQuery.eval c' q = JoinQuery.eval c q :=
  Proofs.Formats.Sqlite.Attach.eval_attach wf h hl hr hi hk

theorem commit_alias {c : Conn} {j k : Nat} {s t : Slot} (f : Schema → Schema)
    (hs : c.slots[j]? = some s) (ht : c.slots[k]? = some t) (h : s.sameFile t = true) :
    (c.commit j f).slots[k]? = some { t with schema := f s.schema } :=
  Proofs.Formats.Sqlite.Attach.commit_alias f hs ht h

theorem commit_other {c : Conn} {j k : Nat} {s t : Slot} (f : Schema → Schema)
    (hs : c.slots[j]? = some s) (ht : c.slots[k]? = some t) (h : s.sameFile t = false) :
    (c.commit j f).slots[k]? = some t :=
  Proofs.Formats.Sqlite.Attach.commit_other f hs ht h

theorem locateQualified_commit {c : Conn} {db t : String} {i j : Nat} {s : Slot}
    (f : Schema → Schema) (hi : c.schemaIndex? db = some i) (hs : c.slots[j]? = some s)
    (hn : ∀ u, c.slots[i]? = some u → s.sameFile u = false) :
    (c.commit j f).locateQualified db t = c.locateQualified db t :=
  Proofs.Formats.Sqlite.Attach.locateQualified_commit f hi hs hn

/-- A committed write through slot `j` leaves a qualified join unchanged when
neither of the join's slots is on `j`'s physical file. -/
theorem eval_commit {c : Conn} {q : JoinQuery} {dl dr : String} {i k j : Nat} {s : Slot}
    (f : Schema → Schema) (hl : q.left.schema = some dl) (hr : q.right.schema = some dr)
    (hi : c.schemaIndex? dl = some i) (hk : c.schemaIndex? dr = some k)
    (hs : c.slots[j]? = some s) (hni : ∀ u, c.slots[i]? = some u → s.sameFile u = false)
    (hnk : ∀ u, c.slots[k]? = some u → s.sameFile u = false) :
    JoinQuery.eval (c.commit j f) q = JoinQuery.eval c q :=
  Proofs.Formats.Sqlite.Attach.eval_commit f hl hr hi hk hs hni hnk

end Silmaril.Formats.Sqlite.Attach
