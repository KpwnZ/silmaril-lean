module

public import Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Defs
import Silmaril.Proofs.Languages.Rust.Grammar.Assignment

public section

namespace Silmaril.Languages.Rust.Grammar

/-- Successful complete expression parsing produces a right-associated
unparenthesized assignment spine. -/
theorem parseExprTrees_rightAssociated {eofByte : Nat} {trees : List TokenTree}
    {expr : Expr} (h : parseExprTrees eofByte trees = .ok expr) : RightAssociated expr :=
  Proofs.Languages.Rust.Grammar.parseExprTrees_rightAssociated h

/-- The assignment-spine guarantee for the grouped-stream entry point. -/
theorem parseExpr_rightAssociated {stream : TokenStream} {expr : Expr}
    (h : parseExpr stream = .ok expr) : RightAssociated expr := by
  cases hProfile : stream.profile
  exact parseExprTrees_rightAssociated (by simpa [parseExpr, hProfile] using h)

end Silmaril.Languages.Rust.Grammar
