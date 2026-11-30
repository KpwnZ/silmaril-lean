module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Certify

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved
open OpenCall (Program seq)
open PhaseScheduler (Slot)

private theorem bounds (program : Program) : Source.HeadBounds (Allocation.Head program) :=
  ⟨fun rule => .entry (.copyBind rule), fun rule => (Scheduled.bounds program).invert (Or.inl rule)⟩

private theorem extend {checked : Source.HeadRelation} {frames : List Source.Frame}
    {e out : Source.Expr} {s next : Sparse.State}
    (step : Source.PrimStep checked e s out next []) :
    Source.PrimStep checked (Source.fill frames e) s (Source.fill frames out) next [] := by
  obtain ⟨inner, redex, reduct, rfl, rfl, rule⟩ := step
  exact ⟨inner ++ frames, redex, reduct,
    by simp [Source.fill, List.foldl_append], by simp [Source.fill, List.foldl_append], rule⟩

private theorem let_inner {program : Program} {x : Option String} {e body out : Source.Expr}
    {s next : Sparse.State} (running : e.toResult = none)
    (step : Source.PrimStep (Allocation.Head program) (.letE x e body) s out next []) :
    ∃ r, Source.PrimStep (Allocation.Head program) e s r next [] ∧ out = .letE x r body := by
  obtain ⟨r, _, inner, eq⟩ := (Source.prim_step_let_iff (bounds program) x e body out s next []).mp step
    |>.resolve_left (by simp [running])
  exact ⟨r, inner, eq⟩

private theorem let_result {program : Program} {x : Option String} {r : Source.Result}
    {e body out : Source.Expr} {s next : Sparse.State} (result : e.toResult = some r)
    (step : Source.PrimStep (Allocation.Head program) (.letE x e body) s out next []) :
    out = body.bindResult x r ∧ next = s := by
  rcases (Source.prim_step_let_iff (bounds program) x e body out s next []).mp step with
    ⟨r', found, eq, same, _⟩ | ⟨_, none, _⟩
  · rw [result] at found
    cases found
    exact ⟨eq, same⟩
  · rw [result] at none
    cases none

private theorem bind {program : Program} {referent localBlock : Block} {x : Option String}
    {e body out : Source.Expr} {s : Sparse.State} {r : Source.Result}
    (found : e.toResult = some r) (eq : body.bindResult x r = out) :
    Source.PrimStep (Head program referent localBlock) (.letE x e body) s out s [] :=
  ⟨[], _, _, rfl, eq.symm, .entry (.copyBind (.bind found)), trivial⟩

private theorem split {program : Program} {e out : Source.Expr} {s next : Sparse.State}
    (step : Source.PrimStep (Allocation.Head program) e s out next []) :
    Allocation.Head program e s out next [] ∨
      ∃ (frame : Source.Frame) (a b : Source.Expr), e = frame.fill a ∧ out = frame.fill b ∧
        Source.PrimStep (Allocation.Head program) a s b next [] := by
  obtain ⟨frames, redex, reduct, input, output, rule⟩ := step
  rcases List.eq_nil_or_concat frames with rfl | ⟨inner, frame, rfl⟩
  · cases input
    cases output
    exact .inl rule
  · simp only [List.concat_eq_append, Source.fill, List.foldl_append] at input output
    exact .inr ⟨frame, Source.fill inner redex, Source.fill inner reduct, input,
      output, ⟨inner, redex, reduct, rfl, rfl, rule⟩⟩

private theorem literal {program : Program} {e out : Source.Expr} {s next : Sparse.State}
    (operands : ∀ frame hole, e = Source.Frame.fill frame hole → hole.toResult ≠ none)
    (step : Source.PrimStep (Allocation.Head program) e s out next []) :
    Allocation.Head program e s out next [] := by
  rcases split step with rule | ⟨frame, a, _, input, _, edge⟩
  · exact rule
  · exact (operands frame a input (Source.prim_step_result_stuck (bounds program) edge)).elim

private theorem write_rhs {program : Program} {p : Sparse.Place} {e out : Source.Expr}
    {s next : Sparse.State} (running : e.toResult = none)
    (step : Source.PrimStep (Allocation.Head program) (.write (.place p) e) s out next []) :
    ∃ r, Source.PrimStep (Allocation.Head program) e s r next [] ∧ out = .write (.place p) r := by
  rcases split step with rule | ⟨frame, a, b, input, output, inner⟩
  · cases rule with
    | entry rule =>
      cases rule with
      | openCall rule =>
        cases rule with
        | pure pure => cases pure
        | write => cases running
      | copyBind rule => cases rule
  · cases frame <;> simp only [Source.Frame.fill, reduceCtorEq, Expr.write.injEq] at input
    · obtain ⟨rfl, _⟩ := input
      cases Source.prim_step_result_stuck (bounds program) inner
    · obtain ⟨rfl, rfl⟩ := input
      exact ⟨b, inner, output⟩

private theorem retag_lhs {program : Program} {c : CallId} {e out : Source.Expr}
    {s next : Sparse.State} (running : e.toResult = none)
    (step : Source.PrimStep (Allocation.Head program)
      (.retag e (.val [.callId c]) .mutable false 1 .fnEntry) s out next []) :
    ∃ r, Source.PrimStep (Allocation.Head program) e s r next [] ∧
      out = .retag r (.val [.callId c]) .mutable false 1 .fnEntry := by
  rcases split step with rule | ⟨frame, a, b, input, output, inner⟩
  · cases rule with
    | entry rule =>
      cases rule with
      | retagIS => cases running
      | copyBind rule => cases rule
      | openCall rule => cases rule <;> rename_i rule <;> cases rule
  · cases frame <;> simp only [Source.Frame.fill, reduceCtorEq, Expr.retag.injEq] at input
    · obtain ⟨rfl, rhs, rfl, rfl, rfl, rfl⟩ := input
      exact ⟨b, inner, by simpa only [Source.Frame.fill, ← rhs] using output⟩
    · obtain ⟨_, rfl, _, _, _, _⟩ := input
      cases Source.prim_step_result_stuck (bounds program) inner

private theorem write_literal {program : Program} {referent localBlock : Block}
    {p : Sparse.Place} {val : Sparse.Scalar} {s next : Sparse.State} {out : Source.Expr}
    (block : p.location.1 = localBlock)
    (step : Source.PrimStep (Allocation.Head program) (.write (.place p) (.val [val])) s out next []) :
    out = .val [.poison] ∧
      Source.PrimStep (Head program referent localBlock) (.write (.place p) (.val [val])) s out next [] := by
  have h := literal (by
    intro f hole eq
    cases f <;> simp only [Source.Frame.fill, reduceCtorEq, Expr.write.injEq] at eq
    · obtain ⟨rfl, _⟩ := eq
      exact nofun
    · obtain ⟨_, rfl⟩ := eq
      exact nofun) step
  cases h with
  | entry rule =>
    cases rule with
    | openCall rule =>
      cases rule with
      | pure pure => cases pure
      | write size allocated tree access =>
        exact ⟨rfl, ⟨[], _, _, rfl, rfl, .entry (.openCall (.write size allocated tree access)), block⟩⟩
    | copyBind rule => cases rule

private theorem retag_literal {program : Program} {referent localBlock : Block}
    {loc : Location} {old : Sparse.NumericTag} {c : CallId} {s next : Sparse.State} {out : Source.Expr}
    (block : loc.1 = referent)
    (step : Source.PrimStep (Allocation.Head program)
      (.retag (.val [.pointer loc old]) (.val [.callId c]) .mutable false 1 .fnEntry) s out next []) :
    out = .val [.pointer loc s.nextTag] ∧
      Source.PrimStep (Head program referent localBlock)
        (.retag (.val [.pointer loc old]) (.val [.callId c]) .mutable false 1 .fnEntry) s out next [] := by
  have h := literal (by
    intro f hole eq
    cases f <;> simp only [Source.Frame.fill, reduceCtorEq, Expr.retag.injEq] at eq
    · obtain ⟨rfl, _⟩ := eq
      exact nofun
    · obtain ⟨_, rfl, _⟩ := eq
      exact nofun) step
  cases h with
  | entry rule =>
    cases rule with
    | retagIS run => exact ⟨rfl, ⟨[], _, _, rfl, rfl, .entry (.retagIS run), block⟩⟩
    | copyBind rule => cases rule
    | openCall rule => cases rule <;> rename_i rule <;> cases rule

private theorem copy_literal {program : Program} {referent localBlock : Block}
    {cell : Sparse.Place} {value : Sparse.Scalar} {s next : Sparse.State} {out : Source.Expr}
    (block : cell.location.1 = localBlock) (size : cell.size = 1)
    (pointer : s.heap cell.location = some value)
    (step : Source.PrimStep (Allocation.Head program) (.copy (.place cell)) s out next []) :
    out = .val [value] ∧
      Source.PrimStep (Head program referent localBlock) (.copy (.place cell)) s out next [] := by
  have h := literal (by
    intro f hole eq
    cases f <;> simp only [Source.Frame.fill, reduceCtorEq, Expr.copy.injEq] at eq
    subst hole
    exact nofun) step
  cases h with
  | entry rule =>
    cases rule with
    | copyBind rule =>
      cases rule with
      | copyZero zero read => simp [size] at zero
      | copyPositive positive read borrow =>
        have heap : Source.readMem s.heap cell.location.1 cell.location.2 cell.size = some [value] := by
          have atHeap : s.heap (cell.location.1, cell.location.2) = some value := pointer
          simp [size, Source.readMem, atHeap]
        rw [heap] at read
        cases read
        exact ⟨rfl, ⟨[], _, _, rfl, rfl,
          .entry (.copyBind (.copyPositive positive heap borrow)), block⟩⟩
    | openCall rule => cases rule <;> rename_i rule <;> cases rule

theorem retag_run {program : Program} {cell : Sparse.Place} {loc : Location} {old : Sparse.NumericTag}
    {c : CallId} {s final : Sparse.State} {rest : Source.Expr}
    (size : cell.size = 1) (pointer : s.heap cell.location = some (.pointer loc old))
    (run : Source.Steps (Allocation.Head program) 4 (retagThen cell c rest) s rest final) :
    Source.Steps (Head program loc.1 cell.location.1) 4 (retagThen cell c rest) s rest final := by
  obtain ⟨e, a, first, e', b, second, e'', d, third, done, z, fourth, rfl, rfl⟩ := run
  obtain ⟨rhs, write, rfl⟩ := let_inner rfl first
  obtain ⟨input, retag, rfl⟩ := write_rhs rfl write
  obtain ⟨copy, actual, rfl⟩ := retag_lhs rfl retag
  obtain ⟨rfl, checkedCopy⟩ := copy_literal (referent := loc.1) rfl size pointer actual
  obtain ⟨rhs, write, rfl⟩ := let_inner rfl second
  obtain ⟨input, actual, rfl⟩ := write_rhs rfl write
  obtain ⟨rfl, checkedRetag⟩ := retag_literal (localBlock := cell.location.1) rfl actual
  obtain ⟨rhs, actual, rfl⟩ := let_inner rfl third
  obtain ⟨rfl, checkedWrite⟩ := write_literal (referent := loc.1) rfl actual
  obtain ⟨restEq, rfl⟩ := let_result (r := .val [.poison]) rfl fourth
  have outEq : done.bindResult none (.val [.poison]) = done := restEq.symm
  exact ⟨_, a,
    extend (frames := [.retagL (.val [.callId c]) .mutable false 1 .fnEntry, .writeR (.place cell), .letRhs none done]) checkedCopy,
    _, b, extend (frames := [.writeR (.place cell), .letRhs none done]) checkedRetag,
    _, z, extend (frames := [.letRhs none done]) checkedWrite,
    _, z, bind rfl outEq, rfl, rfl⟩

private theorem alloc_literal {program : Program} {referent block : Block} {s next : Sparse.State}
    {out : Source.Expr} (fresh : Allocation.FreshBlock s.heap block)
    (step : Source.PrimStep (Allocation.Head program) (.alloc 1) s out next []) :
    out = .place (Allocation.cell s block) ∧
      Source.PrimStep (Head program referent block) (.alloc 1) s out next [] := by
  have h := literal (fun f hole eq => by cases f <;> cases eq) step
  cases h with
  | alloc chosen missing =>
    have same := Allocation.fresh_block_unique chosen fresh
    cases same
    exact ⟨rfl, ⟨[], _, _, rfl, rfl, .alloc chosen missing, ⟨_, rfl, rfl⟩⟩⟩
  | entry rule =>
    cases rule with
    | copyBind rule => cases rule
    | openCall rule => cases rule <;> rename_i rule <;> cases rule

theorem alloc_run {program : Program} {referent block : Block} {s final : Sparse.State}
    {val : Sparse.Scalar} {p : Sparse.Place}
    (fresh : Allocation.FreshBlock s.heap block)
    (run : Source.Steps (Allocation.Head program) 4 (Allocation.newPlace val) s (.place p) final) :
    Source.Steps (Head program referent block) 4 (Allocation.newPlace val) s (.place p) final := by
  obtain ⟨e, a, first, e', b, second, e'', d, third, done, z, fourth, rfl, rfl⟩ := run
  obtain ⟨pExpr, actual, rfl⟩ := let_inner rfl first
  obtain ⟨rfl, checkedAlloc⟩ := alloc_literal (referent := referent) fresh actual
  obtain ⟨out, rfl⟩ := let_result (r := .place (Allocation.cell s block)) rfl second
  have next : e' = seq (.write (.place (Allocation.cell s block)) (.val [val]))
        (.place (Allocation.cell s block)) := by
    simpa [seq, Expr.bindResult, Expr.subst, Result.toExpr] using out
  clear out
  cases next
  obtain ⟨result, actual, rfl⟩ := let_inner rfl third
  obtain ⟨rfl, checkedWrite⟩ := write_literal (referent := referent) rfl actual
  obtain ⟨same, rfl⟩ := let_result (r := .val [.poison]) rfl fourth
  exact ⟨_, b, extend (frames := [.letRhs (some "x") (seq (.write (.var "x") (.val [val])) (.var "x"))]) checkedAlloc,
    _, b, bind (r := .place (Allocation.cell s block)) rfl (by
      simp [seq, Expr.bindResult, Expr.subst, Result.toExpr, Source.fill, Source.Frame.fill]),
    _, z, extend (frames := [.letRhs none (.place (Allocation.cell s block))]) checkedWrite,
    _, z, bind rfl same.symm, rfl, rfl⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Certify
