module

public import Silmaril.Languages.Rust.Grammar.ExprPrecedence.SelectedRange.Defs
import all Silmaril.Proofs.Languages.Rust.Grammar.ExprPrecedence
import all Silmaril.Languages.Rust.Grammar.Parser
import Silmaril.Languages.Rust.Grammar.Range.Thms
import Silmaril.Languages.Rust.Token.CompoundPunctuation.Thms

namespace Silmaril.Proofs.Languages.Rust.Grammar.ExprPrecedence.SelectedRange

open Silmaril.Languages.Rust Silmaril.Languages.Rust.Grammar
open Silmaril.Languages.Rust.Grammar.Parser
open Silmaril.Proofs.Languages.Rust.Grammar.ExprPrecedence

private theorem atRangeDot_iff {eof : Nat} {trees : List TokenTree} :
    atRangeDot ⟨trees, eof⟩ = true ↔ RangeDotPrefix trees := by
  cases read : parseCompoundPunctuationPrefix trees with
  | none =>
    refine ⟨by simp [atRangeDot, read], ?_⟩
    rintro ⟨written, suffix, valid, _⟩
    rw [parseCompoundPunctuationPrefix_iff.mpr valid] at read
    contradiction
  | some found =>
    obtain ⟨written, suffix⟩ := found
    have kind : atRangeDot ⟨trees, eof⟩ = true ↔ IsDotCompound written.kind := by
      cases k : written.kind <;> simp [atRangeDot, read, k, IsDotCompound]
    refine kind.trans ⟨fun dot => ⟨written, suffix, parseCompoundPunctuationPrefix_iff.mp read, dot⟩, ?_⟩
    rintro ⟨other, rest, valid, dot⟩
    rw [parseCompoundPunctuationPrefix_iff.mpr valid] at read
    cases read
    exact dot

private theorem noRangeDot {eof : Nat} {trees : List TokenTree} (h : ¬ RangeDotPrefix trees) :
    atRangeDot ⟨trees, eof⟩ = false := by
  cases found : atRangeDot ⟨trees, eof⟩ with
  | false => rfl
  | true => exact (h (atRangeDot_iff.mp found)).elim

private theorem rangeOperatorDot {trees rest : List TokenTree} {operator : RangeOperator}
    (h : RangeOperatorPrefix trees operator rest) : RangeDotPrefix trees := by
  cases h with
  | exclusive boundary => exact ⟨_, _, .dotDot boundary, .inl rfl⟩
  | inclusive => exact ⟨_, _, .dotDotEq, .inr (.inl rfl)⟩

private theorem rangeBoundary_false {trees : List TokenTree} (h : ¬ RangeBoundary trees) :
    rangeBoundary trees = false := by
  cases found : rangeBoundary trees with
  | false => rfl
  | true => exact (h (rangeBoundary_iff.mp found)).elim

private theorem rangeSlot_written {fuel eof : Nat} {trees afterOperator rest : List TokenTree}
    {start stop : Option Expr} {operator : RangeOperator}
    (written : RangeOperatorPrefix trees operator afterOperator)
    (rhs : SelectedRangeEnd fuel eof operator afterOperator stop rest) :
    rangeSlot (parsePrefix fuel .expr) start ⟨trees, eof⟩ =
      .ok (.range ⟨start, operator, stop⟩, ⟨rest, eof⟩) := by
  have parsed := (parseRangeOperatorPrefix_iff (eofByte := eof)).mpr written
  cases rhs with
  | omitted exclusive boundary =>
    simp [rangeSlot, parsed, rangeBoundary_iff.mpr boundary, exclusive, bind, Except.bind,
      pure, Except.pure]
  | written notBoundary noDot tight boundary =>
    obtain ⟨_, found⟩ := tight_written tight
    simp [rangeSlot, parsed, rangeBoundary_false notBoundary, rejectRangeContinuation,
      noRangeDot noDot, found, rangeBoundary_iff.mpr boundary, bind, Except.bind, pure, Except.pure]

private theorem rangeEnabled_written {fuel eof : Nat} {trees rest : List TokenTree}
    {expr : RangeEnabledExpr} (derives : SelectedExprPrefix eof fuel trees expr rest) :
    parseRangeEnabled fuel ⟨trees, eof⟩ = .ok (expr, ⟨rest, eof⟩) := by
  induction derives with
  | operand noLeadingDot tight noFollowingDot noAssign =>
    obtain ⟨_, found⟩ := tight_written tight
    simp [parseRangeEnabled, noRangeDot noLeadingDot, noRangeDot noFollowingDot,
      found, equals_none noAssign, bind, Except.bind, pure, Except.pure]
  | assign noLeadingDot tight noFollowingDot equals right ih =>
    obtain ⟨_, found⟩ := tight_written tight
    obtain ⟨_, written⟩ := assignment_written eof equals
    simp [parseRangeEnabled, noRangeDot noLeadingDot, noRangeDot noFollowingDot, found,
      written, ih, bind, Except.bind, pure, Except.pure]
  | range lhs written rhs =>
    have seesDot := atRangeDot_iff (eof := eof) |>.mpr (rangeOperatorDot written)
    have slot (start : Option Expr) := rangeSlot_written (start := start) written rhs
    cases lhs with
    | omitted => simp [parseRangeEnabled, seesDot, slot]
    | written noDot tight =>
      obtain ⟨_, found⟩ := tight_written tight
      simp [parseRangeEnabled, noRangeDot noDot, found, seesDot, slot, bind, Except.bind]

public theorem expressionPrefix_ranges_of_derivation {fuel eof : Nat} {trees rest : List TokenTree}
    {expr : RangeEnabledExpr} (derives : SelectedExprPrefix eof fuel trees expr rest) :
    expressionPrefix .ranges fuel eof trees = .ok (expr, rest) := by
  simp [expressionPrefix, rangeEnabled_written derives, bind, Except.bind, pure, Except.pure]

public theorem expressionPrefix_ranges_iff {fuel eof : Nat} {trees rest : List TokenTree}
    {expr : RangeEnabledExpr} (scope : SelectedExprInput fuel eof trees) :
    expressionPrefix .ranges fuel eof trees = .ok (expr, rest) ↔
      SelectedExprPrefix eof fuel trees expr rest := by
  refine ⟨?_, expressionPrefix_ranges_of_derivation⟩
  intro found
  obtain ⟨out, suffix, derives⟩ := scope
  rw [expressionPrefix_ranges_of_derivation derives] at found
  cases found
  exact derives

public theorem expressionWith_ranges_of_derivation {eof : Nat} {trees rest : List TokenTree}
    {expr : RangeEnabledExpr} (derives : SelectedExprPrefix eof (8 * eof + 16) trees expr rest) :
    expressionWith .ranges eof trees = match rest with
      | [] => .ok expr
      | first :: _ => .error ⟨.parse, .trailingInput, first.span, none, "trailing input"⟩ := by
  cases rest <;> simp [expressionWith, budget, rangeEnabled_written derives, finish,
    Cursor.span, diagnostic, bind, Except.bind, pure, Except.pure] <;> rfl

end Silmaril.Proofs.Languages.Rust.Grammar.ExprPrecedence.SelectedRange
