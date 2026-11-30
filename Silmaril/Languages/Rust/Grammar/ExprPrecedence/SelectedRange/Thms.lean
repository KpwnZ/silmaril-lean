module

public import Silmaril.Languages.Rust.Grammar.ExprPrecedence.SelectedRange.Defs
import Silmaril.Proofs.Languages.Rust.Grammar.ExprPrecedence.SelectedRange

public section

namespace Silmaril.Languages.Rust.Grammar

/-- Each independent derivation is realized by the selected production prefix. -/
theorem expressionPrefix_ranges_of_derivation {fuel eofByte : Nat} {trees rest : List TokenTree}
    {expr : RangeEnabledExpr} (derives : SelectedExprPrefix eofByte fuel trees expr rest) :
    Parser.expressionPrefix .ranges fuel eofByte trees = .ok (expr, rest) :=
  Proofs.Languages.Rust.Grammar.ExprPrecedence.SelectedRange.expressionPrefix_ranges_of_derivation derives

/-- For derivable inputs, the scoped grammar and the selected production
prefix agree on the AST and the exact sibling suffix. -/
theorem expressionPrefix_ranges_iff {fuel eofByte : Nat} {trees rest : List TokenTree}
    {expr : RangeEnabledExpr} (scope : SelectedExprInput fuel eofByte trees) :
    Parser.expressionPrefix .ranges fuel eofByte trees = .ok (expr, rest) ↔
      SelectedExprPrefix eofByte fuel trees expr rest :=
  Proofs.Languages.Rust.Grammar.ExprPrecedence.SelectedRange.expressionPrefix_ranges_iff scope

/-- The selected complete entry checks EOF after the same scoped prefix. -/
theorem expressionWith_ranges_of_derivation {eofByte : Nat} {trees rest : List TokenTree}
    {expr : RangeEnabledExpr} (derives : SelectedExprPrefix eofByte (8 * eofByte + 16) trees expr rest) :
    Parser.expressionWith .ranges eofByte trees = match rest with
      | [] => .ok expr
      | first :: _ => .error ⟨.parse, .trailingInput, first.span, none, "trailing input"⟩ :=
  Proofs.Languages.Rust.Grammar.ExprPrecedence.SelectedRange.expressionWith_ranges_of_derivation derives

end Silmaril.Languages.Rust.Grammar
