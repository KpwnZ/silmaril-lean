module
public import Silmaril.Formats.Sqlite.Attach.Fixtures.Defs
public import Silmaril.Formats.Sqlite.Attach.Thms

/-! # The model reproduces the native session

Each theorem is the model's answer to one statement of the script in
`Fixtures/README.md`, kernel-checked, and equal to the native SQLite 3.54.1
output recorded there. -/
public section
namespace Silmaril.Formats.Sqlite.Attach.Fixtures

theorem ok_of_toOption {ε : Type} {e : Except ε Conn} {c : Conn} (h : e.toOption = some c) :
    e = .ok c := by
  cases e <;> simp_all [Except.toOption]

theorem step₁ : attach c₀ (.file "aux1.db" 1) "aux" [auxT, auxU] = .ok c₁ :=
  ok_of_toOption (by decide +kernel)
theorem step₂ : attach c₁ (.file "aux2.db" 2) "aux2" [aux2U] = .ok c₂ :=
  ok_of_toOption (by decide +kernel)
theorem step₃ : attach c₂ (.file "aux1.db" 1) "again" [auxT, auxU] = .ok conn :=
  ok_of_toOption (by decide +kernel)

theorem conn_wf : conn.WF :=
  attach_wf (attach_wf (attach_wf (open_wf _ _ _) step₁) step₂) step₃

/-- q1 (line 17): unqualified `t` is main's, although `aux` also has a `t`. -/
theorem q1 : scan conn { table := "t" } 1 = some [.text "main-1", .text "main-2"] := by
  decide +kernel

/-- q3 (line 19): unqualified `u` is `aux`'s, attached before `aux2`. -/
theorem q3 : scan conn { table := "u" } 1 =
    some [.text "u1", .text "u2", .text "u2b", .text "un"] := by decide +kernel

/-- q4 (line 21): a qualified equijoin; the `NULL` key matches nothing. -/
theorem q4 : JoinQuery.eval conn (joinOn { schema := "main", table := "t" }
      { schema := "aux", table := "u" }) =
    some [[.text "main-1", .text "u1"], [.text "main-2", .text "u2"],
          [.text "main-2", .text "u2b"]] := by decide +kernel

/-- q5 (line 23): qualifiers are case-insensitive. -/
theorem q5 : JoinQuery.eval conn (joinOn { schema := "MAIN", table := "t" }
      { schema := "AUX2", table := "u" }) = some [[.text "main-2", .text "z"]] := by
  decide +kernel

/-- q6 (line 25): one file under two schema names, two distinct slots. -/
theorem q6 : JoinQuery.eval conn (joinOn { schema := "aux", table := "t" }
      { schema := "again", table := "u" }) = some [[.text "aux-1", .text "u1"]] := by
  decide +kernel

theorem again_distinct : conn.schemaIndex? "aux" = some 2 ∧ conn.schemaIndex? "again" = some 4 ∧
    (conn.slots[2]?.map (·.source)) = (conn.slots[4]?.map (·.source)) ∧
    (conn.slots[2]?.map (·.handle)) ≠ (conn.slots[4]?.map (·.handle)) := by decide +kernel

/-- `aux` and `again` are distinct slots on one physical file. -/
theorem again_sameFile : (conn.slots[2]?.bind fun a => conn.slots[4]?.map a.sameFile) = some true :=
  by decide +kernel

/-- A committed write through `aux` is visible through `again`: same-file
aliases share physical scope. -/
theorem commit_shared :
    JoinQuery.eval committedAux (joinOn { schema := "aux", table := "t" }
      { schema := "again", table := "u" }) =
    some [[.text "aux-1", .text "u1"], [.text "aux-1", .text "u1b"]] := by decide +kernel

/-- The same write leaves a join over other files unchanged, by `eval_commit`. -/
theorem commit_separate :
    JoinQuery.eval committedAux (joinOn { schema := "main", table := "t" }
      { schema := "aux2", table := "u" }) =
    JoinQuery.eval conn (joinOn { schema := "main", table := "t" }
      { schema := "aux2", table := "u" }) := by
  cases h2 : conn.slots[2]? with
  | none => exact absurd h2 (by decide +kernel)
  | some s =>
    refine eval_commit addU rfl rfl (i := 0) (k := 3) (by decide +kernel) (by decide +kernel) h2
      (fun t ht => ?_) (fun t ht => ?_)
    · have : (conn.slots[2]?.bind fun a => conn.slots[0]?.map a.sameFile) = some false := by
        decide +kernel
      rw [h2, ht] at this; simpa using this
    · have : (conn.slots[2]?.bind fun a => conn.slots[3]?.map a.sameFile) = some false := by
        decide +kernel
      rw [h2, ht] at this; simpa using this

/-- Slot-local replacement does not reach the alias: `again` still reads the
old contents, so `setSchema` is not a model of a committed write. -/
theorem replace_local :
    JoinQuery.eval replacedAux (joinOn { schema := "aux", table := "t" }
      { schema := "again", table := "u" }) = some [[.text "aux-1", .text "u1"]] := by
  decide +kernel

/-- e1–e3 (lines 26–28): "database … is already in use". -/
theorem e1 : errorOf (attach conn (.file "x.db" 9) "main" []) = some .inUse := by decide +kernel
theorem e2 : errorOf (attach conn (.file "x.db" 9) "TEMP" []) = some .inUse := by decide +kernel
theorem e3 : errorOf (attach conn (.file "x.db" 9) "Aux" []) = some .inUse := by decide +kernel

/-- e4 (line 29): "cannot detach database main". -/
theorem e4 : errorOf (detach conn "main") = some .cannotDetach := by decide +kernel
/-- e5 (line 30): temp is not yet opened: "no such database: temp". -/
theorem e5 : errorOf (detach conn "temp") = some .noSuch := by decide +kernel
/-- e6 (line 31). -/
theorem e6 : errorOf (detach conn "nosuch") = some .noSuch := by decide +kernel

/-- dbl (line 33): temp is absent until opened. -/
theorem dbl : databaseList conn = [(0, "main"), (2, "aux"), (3, "aux2"), (4, "again")] := by
  decide +kernel

/-- q2 (line 37): a TEMP table shadows main's table of the same name. -/
theorem q2 : scan withTemp { table := "t" } 1 = some [.text "temp-9"] := by decide +kernel

/-- The shadowing is a write to slot 1 changing an unqualified lookup that
did not resolve to slot 1: unqualified names are not separated. -/
theorem temp_shadows : conn.locateUnqualified "t" = some (0, mainT) ∧
    withTemp.locateUnqualified "t" = some (1, tempT) := by decide +kernel

/-- Line 38 and dbl2 (line 40). -/
theorem detach_temp_opened : errorOf (detach withTemp "temp") = some .cannotDetach := by decide +kernel
theorem dbl2 : databaseList withTemp =
    [(0, "main"), (1, "temp"), (2, "aux"), (3, "aux2"), (4, "again")] := by decide +kernel

/-- e7 (line 43): "database aux2 is locked" inside a read transaction. -/
theorem e7 : errorOf (detach withRead "aux2") = some .locked := by decide +kernel

/-- Lines 45–48: after `DETACH aux2`, `aux2.u` is gone and unqualified `u`
is still `aux`'s. -/
theorem e8_q7 : (detach withTemp "aux2").toOption = some detached ∧
    detached.locate { schema := "aux2", table := "u" } = none ∧
    scan detached { table := "u" } 1 = some [.text "u1", .text "u2", .text "u2b", .text "un"] := by
  decide +kernel

end Silmaril.Formats.Sqlite.Attach.Fixtures
