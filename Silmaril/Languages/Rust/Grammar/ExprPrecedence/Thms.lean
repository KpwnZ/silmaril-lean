module

public import Silmaril.Languages.Rust.Grammar.Defs
public import Silmaril.Languages.Rust.Grammar.ExprPrecedence.Defs
import Silmaril.Proofs.Languages.Rust.Grammar.ExprPrecedence

public section

namespace Silmaril.Languages.Rust.Grammar

/-- The production expression-context parser realizes every bounded spine
derivation with its exact AST and untouched sibling suffix. -/
theorem localLetInitPrefix_of_precedence {fuel eofByte : Nat} {trees rest : List TokenTree}
    {expr : Expr} (derives : ScopedExprPrecedence fuel eofByte trees expr rest) :
    Parser.localLetInitPrefix fuel eofByte trees = .ok (expr, rest) :=
  Proofs.Languages.Rust.Grammar.ExprPrecedence.localLetInitPrefix_of_precedence derives

/-- On a derivable input, production success and the independent precedence
spine pick the same output. This theorem scopes the input by the spine
grammar. Atom and argument-list internals are delegated. -/
theorem localLetInitPrefix_iff_precedence {fuel eofByte : Nat} {trees rest : List TokenTree}
    {expr : Expr} (scope : ExprPrecedenceInput fuel eofByte trees) :
    Parser.localLetInitPrefix fuel eofByte trees = .ok (expr, rest) ↔
      ScopedExprPrecedence fuel eofByte trees expr rest :=
  Proofs.Languages.Rust.Grammar.ExprPrecedence.localLetInitPrefix_iff_precedence scope

/-- The same scoped parse at the complete-expression budget, including the
legacy trailing-input decision at the first unconsumed sibling. -/
theorem parseExprTrees_of_precedence {eofByte : Nat} {trees rest : List TokenTree} {expr : Expr}
    (derives : ScopedExprPrecedence (8 * eofByte + 16) eofByte trees expr rest) :
    parseExprTrees eofByte trees = match rest with
      | [] => .ok expr
      | first :: _ => .error ⟨.parse, .trailingInput, first.span, none, "trailing input"⟩ :=
  Proofs.Languages.Rust.Grammar.ExprPrecedence.parseExprTrees_of_precedence derives

/-- A longest recognized `..`, `..=` or `...` stops both spines at the
original first dot, independent of the following siblings. -/
theorem longestDotStopsPrecedence {trees suffix : List TokenTree} {punctuation : CompoundPunctuation}
    (found : parseCompoundPunctuationPrefix trees = some (punctuation, suffix))
    (kind : IsDotCompound punctuation.kind) :
    (∀ fuel expr, PostfixSpine ProductionPrecedenceArgs (fuel + 1) expr trees expr trees) ∧
      ¬ ∃ next, AssignmentToken trees next :=
  Proofs.Languages.Rust.Grammar.ExprPrecedence.longestDotStopsPrecedence found kind

/-- A successful tight operand before any of the three longest dot compounds
is still the whole legacy expression prefix. All dots remain in its suffix. -/
theorem localLetInitPrefix_stopsAtCompoundDot {fuel eofByte : Nat}
    {trees dots suffix : List TokenTree} {expr : Expr} {punctuation : CompoundPunctuation}
    (tight : ProductionTightExprPrefix eofByte fuel trees expr dots)
    (found : parseCompoundPunctuationPrefix dots = some (punctuation, suffix))
    (kind : IsDotCompound punctuation.kind) :
    Parser.localLetInitPrefix (fuel + 1) eofByte trees = .ok (expr, dots) :=
  localLetInitPrefix_of_precedence (.stop tight (longestDotStopsPrecedence found kind).2)

end Silmaril.Languages.Rust.Grammar
