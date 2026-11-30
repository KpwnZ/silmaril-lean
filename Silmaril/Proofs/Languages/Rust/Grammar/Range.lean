module

public import Silmaril.Languages.Rust.Grammar.Range
import all Silmaril.Languages.Rust.Grammar.Range
import Silmaril.Languages.Rust.Token.CompoundPunctuation.Thms

namespace Silmaril.Proofs.Languages.Rust.Grammar

open Silmaril.Languages.Rust
open Silmaril.Languages.Rust.Grammar

public theorem parseRangeOperatorPrefix_iff {eofByte : Nat} {trees rest : List TokenTree}
    {operator : RangeOperator} :
    parseRangeOperatorPrefix eofByte trees = .ok (operator, rest) ↔
      RangeOperatorPrefix trees operator rest := by
  constructor
  · intro h
    unfold parseRangeOperatorPrefix at h
    split at h
    · rename_i left right spacing suffix found
      have written := parseCompoundPunctuationPrefix_iff.mp found
      cases written with
      | dotDot boundary =>
        cases h
        exact .exclusive boundary
    · rename_i left right spacing middle suffix found
      have written := parseCompoundPunctuationPrefix_iff.mp found
      cases written
      cases h
      exact .inclusive
    · split at h <;> contradiction
    · contradiction
  · intro h
    cases h with
    | @exclusive left right spacing suffix boundary =>
      have found := parseCompoundPunctuationPrefix_iff.mpr
        (CompoundPunctuationPrefix.dotDot (left := left) (right := right) boundary)
      simp [parseRangeOperatorPrefix, found]
    | inclusive => rfl

private theorem rangeEndpoint_iff {trees rest : List TokenTree} {endpoint : Option Expr} :
    rangeEndpoint trees = (endpoint, rest) ↔ RangeEndpointPrefix trees endpoint rest := by
  constructor
  · intro h
    unfold rangeEndpoint at h
    split at h
    · cases h
      exact .decimal
    · rename_i notDecimal
      cases h
      exact .omitted (fun ⟨span, digits, suffix, eq⟩ => notDecimal span digits suffix eq)
  · intro h
    cases h with
    | decimal => rfl
    | omitted notDecimal =>
      unfold rangeEndpoint
      split
      · rename_i span digits suffix
        exact (notDecimal ⟨span, digits, suffix, rfl⟩).elim
      · rfl

private theorem rangeBoundary_iff {trees : List TokenTree} :
    rangeBoundary trees = true ↔ RangeBoundary trees := by
  constructor
  · intro h
    unfold rangeBoundary at h
    split at h
    · exact .eof
    · exact .comma
    · exact .semi
    · contradiction
  · intro h
    cases h <;> rfl

private theorem rangeHasEnd_iff {kind : RangeOperatorKind} {stop : Option Expr} :
    rangeHasEnd kind stop = true ↔ (kind = .inclusive → stop.isSome = true) := by
  cases kind <;> simp [rangeHasEnd]

public theorem parseRangeExprPrefix_iff {eofByte : Nat} {trees rest : List TokenTree}
    {range : RangeExpr} :
    parseRangeExprPrefix eofByte trees = .ok (range, rest) ↔
      RangeExprPrefix trees range rest := by
  constructor
  · intro h
    unfold parseRangeExprPrefix at h
    cases lhsEq : rangeEndpoint trees with
    | mk start beforeOperator =>
      cases operatorEq : parseRangeOperatorPrefix eofByte beforeOperator with
      | error err => simp [lhsEq, operatorEq, bind, Except.bind] at h
      | ok parsedOperator =>
        obtain ⟨operator, afterOperator⟩ := parsedOperator
        cases rhsEq : rangeEndpoint afterOperator with
        | mk stop suffix =>
          by_cases hasEnd : rangeHasEnd operator.kind stop = true
          · by_cases boundary : rangeBoundary suffix = true
            · simp [lhsEq, operatorEq, rhsEq, hasEnd, boundary, bind, Except.bind, pure, Except.pure] at h
              obtain ⟨rfl, rfl⟩ := h
              exact .range (rangeEndpoint_iff.mp lhsEq) (parseRangeOperatorPrefix_iff.mp operatorEq)
                (rangeEndpoint_iff.mp rhsEq) (rangeHasEnd_iff.mp hasEnd) (rangeBoundary_iff.mp boundary)
            · simp [lhsEq, operatorEq, rhsEq, hasEnd, boundary, bind, Except.bind] at h
          · simp [lhsEq, operatorEq, rhsEq, hasEnd, bind, Except.bind] at h
  · intro h
    cases h with
    | range lhs written rhs endRequired boundary =>
      simp [parseRangeExprPrefix, rangeEndpoint_iff.mpr lhs,
        (parseRangeOperatorPrefix_iff (eofByte := eofByte)).mpr written,
        rangeEndpoint_iff.mpr rhs, rangeHasEnd_iff.mpr endRequired, rangeBoundary_iff.mpr boundary,
        bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Languages.Rust.Grammar
