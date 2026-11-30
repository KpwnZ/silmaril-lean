module

public import Silmaril.Languages.Rust.Grammar.Range
import Silmaril.Proofs.Languages.Rust.Grammar.Range

namespace Silmaril.Languages.Rust.Grammar

/-- Range operator recognition agrees with the independent written prefix. -/
public theorem parseRangeOperatorPrefix_iff {eofByte : Nat} {trees rest : List TokenTree}
    {operator : RangeOperator} :
    parseRangeOperatorPrefix eofByte trees = .ok (operator, rest) ↔
      RangeOperatorPrefix trees operator rest :=
  Proofs.Languages.Rust.Grammar.parseRangeOperatorPrefix_iff

/-- The production stopping test reads the independent range boundary. -/
public theorem rangeBoundary_iff {trees : List TokenTree} :
    rangeBoundary trees = true ↔ RangeBoundary trees :=
  Proofs.Languages.Rust.Grammar.rangeBoundary_iff

/-- Successful opt-in parsing preserves both written endpoints, operator leaf
spans and the exact following siblings. -/
public theorem parseRangeExprPrefix_iff {eofByte : Nat} {trees rest : List TokenTree}
    {range : RangeExpr} :
    parseRangeExprPrefix eofByte trees = .ok (range, rest) ↔
      RangeExprPrefix trees range rest :=
  Proofs.Languages.Rust.Grammar.parseRangeExprPrefix_iff

end Silmaril.Languages.Rust.Grammar
