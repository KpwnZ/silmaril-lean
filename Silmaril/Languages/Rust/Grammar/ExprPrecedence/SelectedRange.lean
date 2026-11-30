module

public import Silmaril.Languages.Rust.Grammar.Defs
public import Silmaril.Languages.Rust.Grammar.Parser

namespace Silmaril.Languages.Rust.Grammar

/-- Parse a complete grouped expression under the caller's selection. -/
public def parseExprWith (selection : ExprSelection) (stream : TokenStream) :
    Except Diagnostic selection.Result :=
  match selection with
  | .legacy => parseExpr stream
  | .ranges =>
    match stream.profile with
    | .rust2024V1 => Parser.expressionWith .ranges stream.eofByte stream.trees

/-- All results and diagnostics of the legacy grouped entry are preserved. -/
public theorem parseExprWith_legacy (stream : TokenStream) :
    parseExprWith .legacy stream = parseExpr stream := by rw [parseExprWith]

end Silmaril.Languages.Rust.Grammar
