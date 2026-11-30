module

public import Silmaril.Languages.Rust.Grammar.Range
import Silmaril.Languages.Rust.Token.Group
import Silmaril.Languages.Rust.Token.Lex

namespace Silmaril.Languages.Rust.Frontend

/-- Parse a complete source expression in the opt-in bare-decimal range fragment. -/
public def parseRangeExpr (source : String) : Except Diagnostic RangeExpr := do
  let stream ← (lex source).bind group
  let (range, rest) ← Grammar.parseRangeExprPrefix stream.eofByte stream.trees
  match rest with
  | [] => return range
  | extra :: _ => throw ⟨.parse, .trailingInput, extra.span, none, "trailing input after range expression"⟩

end Silmaril.Languages.Rust.Frontend
