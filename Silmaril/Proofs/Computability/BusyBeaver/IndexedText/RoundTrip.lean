module

public import Silmaril.Computability.BusyBeaver.IndexedText.Defs
import all Silmaril.Computability.BusyBeaver.IndexedText.Defs
import all Silmaril.Computability.BusyBeaver.Cryptids.Indexed.Defs
import Std.Data.String.ToNat
import Init.Data.String.Lemmas.Pattern.Split.Char
import Init.Data.Vector.Monadic

public section

namespace Silmaril.Computability.BusyBeaver.IndexedText.Proofs

open Cryptids
open IndexedTable (decimal dimensions parseCell parseRow «split» splitRows)

private def renderCell {states symbols : Nat} (halt : Nat) :
    Option (NamedInstruction states symbols) → String
  | none => "---"
  | some cell =>
    let direction := match cell.move with
      | .left => "L"
      | .right => "R"
    s!"{cell.write.val}:{direction}:{(cell.target.map Fin.val).getD halt}"

private def renderRow {states symbols : Nat} (halt : Nat)
    (row : Vector (Option (NamedInstruction states symbols)) symbols) : String :=
  " ".intercalate (row.toList.map (renderCell halt))

private theorem renderCell_some {states symbols : Nat} (halt : Nat)
    (cell : NamedInstruction states symbols) : renderCell halt (some cell) =
      ":".intercalate [toString cell.write.val,
        (match cell.move with | .left => "L" | .right => "R"),
        toString ((cell.target.map Fin.val).getD halt)] := by
  cases cell with
  | mk w move target =>
    have hs (s : String) : toString s = s := rfl
    cases move <;> apply String.toList_injective <;>
      simp [renderCell, hs, String.intercalate_cons_cons, List.append_assoc]

private theorem split_intercalate (sep : Char) {fields : List String}
    (hf : fields ≠ []) (h : ∀ field ∈ fields, sep ∉ field.toList) :
    «split» sep ((String.singleton sep).intercalate fields) = fields := by
  simpa [IndexedTable.split, hf] using String.toList_split_intercalate h

private theorem notMem_digits (n : Nat) {sep : Char} (h : sep.isDigit = false) :
    sep ∉ Nat.toDigits 10 n := by
  intro hm
  exact Bool.noConfusion (h.symm.trans (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hm))

private theorem decimal_repr (n : Nat) : decimal n.repr = some n := by
  simp [decimal]

private theorem notMem_intercalate {sep : Char} {delim : String} {fields : List String}
    (hd : sep ∉ delim.toList) (hf : ∀ field ∈ fields, sep ∉ field.toList) :
    sep ∉ (delim.intercalate fields).toList := by
  induction fields with
  | nil => simp
  | cons a tail ih =>
    have ha := hf a (by simp)
    cases tail with
    | nil => simpa using ha
    | cons b rest =>
      rw [String.intercalate_cons_of_ne_nil (by simp)]
      simp only [String.toList_append, List.mem_append, not_or]
      exact ⟨⟨ha, hd⟩, ih fun field hm => hf field (List.mem_cons_of_mem _ hm)⟩

private theorem notMem_renderCell {states symbols : Nat}
    (halt : Nat) (cell : Option (NamedInstruction states symbols)) {sep : Char}
    (hDigit : sep.isDigit = false) (hSep : sep ≠ ':' ∧ sep ≠ '-' ∧ sep ≠ 'L' ∧ sep ≠ 'R') :
    sep ∉ (renderCell halt cell).toList := by
  rcases cell with _ | ⟨w, move, target⟩
  · simpa [renderCell] using hSep.2.1
  · rw [renderCell_some]
    apply notMem_intercalate
    · simpa using hSep.1
    · cases move <;> simp [notMem_digits _ hDigit, hSep]

private theorem parseCell_renderWorking {states symbols : Nat} (halt : Nat)
    (cell : Option (Instruction (Fin states) (Fin symbols))) :
    parseCell states symbols none (renderCell halt (workingCell cell)) = some (workingCell cell) := by
  rcases cell with _ | ⟨w, move, target⟩
  · rfl
  · let direction := match move with | .left => "L" | .right => "R"
    let cell := workingCell (some ⟨w, move, target⟩)
    let text := renderCell halt cell
    change parseCell states symbols none text = some cell
    have hsplit : «split» ':' text = [w.val.repr, direction, target.val.repr] := by
      change «split» ':' (renderCell halt (some ⟨w, move, some target⟩)) = _
      rw [renderCell_some]
      change «split» ':' (":".intercalate [w.val.repr, direction, target.val.repr]) = _
      apply split_intercalate ':' (by simp)
      cases move <;> simp [direction, notMem_digits _ (by decide : (':').isDigit = false)]
    have hne : text ≠ "---" := by
      intro h
      rw [h] at hsplit
      have hdash : «split» ':' "---" = ["---"] := by
        simp [IndexedTable.split, String.toList_split_char, List.splitOn_eq_singleton]
      rw [hdash] at hsplit
      simp at hsplit
    simp only [parseCell, beq_iff_eq, ite_eq_right hne, hsplit]
    cases move <;> simp [direction, decimal_repr, w.isLt, target.isLt, cell, workingCell]

private theorem split_renderRow {states symbols : Nat} (halt : Nat)
    (row : Vector (Option (NamedInstruction states (symbols + 1))) (symbols + 1)) :
    «split» ' ' (renderRow halt row) = row.toList.map (renderCell halt) := by
  have hnonempty : row.toList ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
  apply split_intercalate ' ' (by simp [hnonempty])
  simp only [List.mem_map, forall_exists_index, and_imp]
  rintro _ cell _ rfl
  exact notMem_renderCell halt cell (by decide) (by decide)

private theorem vector_ofList_map {α β : Type} {n : Nat} (xs : Vector α n) (f : α → β) :
    (⟨(xs.toList.map f).toArray, by simp⟩ : Vector β n) = xs.map f := by
  apply Vector.toArray_inj.mp
  change (xs.toList.map f).toArray = (xs.map f).toArray
  rw [Vector.toArray_map, ← List.map_toArray, Vector.toArray_toList]

private theorem parseRow_renderWorking {states symbols : Nat} (halt : Nat)
    (row : Vector (Option (Instruction (Fin states) (Fin (symbols + 1)))) (symbols + 1)) :
    parseRow states (symbols + 1) none (renderRow halt (row.map workingCell)) =
      some (row.map workingCell) := by
  unfold parseRow
  rw [split_renderRow]
  simp only [List.size_toArray, List.length_map, Vector.length_toList, dite_eq_left True.intro]
  rw [vector_ofList_map, Vector.mapM_map, Vector.mapM_map]
  have hf : (parseCell states (symbols + 1) none ∘ renderCell halt) ∘ workingCell =
      fun c => some (workingCell c) := funext (parseCell_renderWorking halt)
  rw [hf]
  exact Vector.mapM_pure (m := Option) workingCell

private theorem join_rows (rows : List String) :
    String.join (rows.map (· ++ "\n")) = "\n".intercalate (rows ++ [""]) := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    simp only [List.map_cons, String.join_cons, List.cons_append, ih]
    rw [String.intercalate_cons_of_ne_nil (by simp), String.append_assoc]

private theorem splitRows_render {states symbols : Nat} (table : IndexedTable states symbols)
    (halt : Nat) : splitRows (table.render halt) = some (table.rows.toList.map (renderRow halt)) := by
  have hfields : ∀ field ∈ table.rows.toList.map (renderRow halt) ++ [""],
      '\n' ∉ field.toList := by
    intro field hf
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hf
    rcases hf with ⟨row, _, rfl⟩ | rfl
    · apply notMem_intercalate (by decide)
      simp only [List.mem_map, forall_exists_index, and_imp]
      rintro _ cell _ rfl
      exact notMem_renderCell halt cell (by decide) (by decide)
    · simp
  have hr : table.render halt =
      String.join ((table.rows.toList.map (renderRow halt)).map (· ++ "\n")) := by
    rw [List.map_map]
    rfl
  rw [splitRows, hr, join_rows]
  have hsplit := split_intercalate '\n' (by simp) hfields
  rw [show String.singleton '\n' = "\n" by decide] at hsplit
  rw [hsplit]
  simp

private theorem dimensions_print (p : Program) :
    dimensions (print p) = some (p.maxState + 1, p.maxSymbol + 1) := by
  unfold dimensions print
  rw [splitRows_render]
  let rows := (ofProgram p).rows.toList
  have hlen : rows.length = p.maxState + 1 := Vector.length_toList
  change ((rows.map (renderRow (p.maxState + 1))).head?).bind _ = _
  have hn : rows ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_nil] at this
    omega
  obtain ⟨row, rest, hr⟩ := List.exists_cons_of_ne_nil hn
  simp [hr, ← hlen, split_renderRow]

private theorem parse_print_table (p : Program) :
    IndexedTable.parse (p.maxState + 1) (p.maxSymbol + 1) none (print p) = some (ofProgram p) := by
  have hd : ¬ ((p.maxState + 1 == 0) || (p.maxSymbol + 1 == 0) ||
      (none : Option Nat).any (· < p.maxState + 1)) = true := by simp
  rw [IndexedTable.parse, ite_eq_right hd, print, splitRows_render]
  simp [List.size_toArray]
  rw [vector_ofList_map]
  unfold ofProgram
  simp only [Vector.mapM_map]
  have hf : (parseRow (p.maxState + 1) (p.maxSymbol + 1) none ∘ renderRow (p.maxState + 1)) ∘
      (fun row : Vector (Option (Instruction (Fin (p.maxState + 1)) (Fin (p.maxSymbol + 1))))
        (p.maxSymbol + 1) => row.map workingCell) = fun row => some (row.map workingCell) :=
    funext (parseRow_renderWorking (p.maxState + 1))
  rw [hf]
  have hm : p.rows.mapM (fun row => some (row.map workingCell)) =
      some (p.rows.map (·.map workingCell)) := Vector.mapM_pure (m := Option) _
  rw [hm]
  rfl

private theorem toMachine_ofProgram (p : Program) : (ofProgram p).toMachine = p.machine := by
  rcases p with ⟨_, _, ⟨m⟩⟩
  change Machine.mk _ = Machine.mk m
  congr 1
  funext q a
  have get_eq {α : Type} {n : Nat} (v : Vector α n) (i : Fin n) : v.get i = v[i.val] := rfl
  simp only [ofProgram, Program.rows, get_eq, Vector.getElem_map, Vector.getElem_ofFn, Fin.eta]
  cases m q a <;> rfl

theorem parse_print (p : Program) : parse (print p) = some p := by
  rw [parse, dimensions_print]
  change (IndexedTable.parse (p.maxState + 1) (p.maxSymbol + 1) none (print p)).bind _ = some p
  rw [parse_print_table]
  change (if print ⟨p.maxState, p.maxSymbol, (ofProgram p).toMachine⟩ == print p then
    some ⟨p.maxState, p.maxSymbol, (ofProgram p).toMachine⟩ else none) = some p
  rw [toMachine_ofProgram]
  cases p
  simp

theorem print_parse {source : String} {p : Program} (h : parse source = some p) :
    print p = source := by
  unfold parse at h
  rcases hd : dimensions source with _ | ⟨_ | q, _ | a⟩ <;> simp [hd, Option.bind_eq_some_iff] at h
  rcases h with ⟨table, _, h, rfl⟩
  exact h

end Silmaril.Computability.BusyBeaver.IndexedText.Proofs
