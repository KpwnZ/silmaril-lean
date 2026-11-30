module

public import Silmaril.Languages.Rust.Frontend.Defs
public import Silmaril.Languages.Rust.Grammar.ExprPrecedence.SelectedRange
import Silmaril.Languages.Rust.Token.Group
import Silmaril.Languages.Rust.Token.Lex

namespace Silmaril.Languages.Rust.Frontend

/-- Parse a complete source expression with the caller's selected precedence layer. -/
public def parseExprWith (selection : ExprSelection) (source : String) :
    Except Diagnostic selection.Result :=
  match selection with
  | .legacy => parseExpr source
  | .ranges => ((lex source).bind group).bind (Grammar.parseExprWith .ranges)

/-- All results and diagnostics agree with the original source entry in legacy mode. -/
public theorem parseExprWith_legacy (source : String) :
    parseExprWith .legacy source = parseExpr source := by rw [parseExprWith]

end Silmaril.Languages.Rust.Frontend
