module

public import Silmaril.Languages.Rust.Grammar.Range.Defs

namespace Silmaril.Languages.Rust.Grammar

private def expectedRange (eofByte : Nat) (trees : List TokenTree) (what : String) : Diagnostic :=
  ⟨.parse, .expected, trees.head?.elim ⟨eofByte, eofByte⟩ TokenTree.span, none, "expected " ++ what⟩

/-- Read range punctuation at a sibling boundary using the longest declared
compound. An ellipsis receives its whole span in the diagnostic. -/
public def parseRangeOperatorPrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (RangeOperator × List TokenTree) :=
  match parseCompoundPunctuationPrefix trees with
  | some (⟨.dotDot, left, right, spacing, none⟩, rest) =>
    .ok (⟨.exclusive, left, right, none, spacing⟩, rest)
  | some (⟨.dotDotEq, left, right, spacing, some middle⟩, rest) =>
    .ok (⟨.inclusive, left, right, some middle, spacing⟩, rest)
  | some (punctuation, _) =>
    if punctuation.kind == .dotDotDot then
      .error ⟨.parse, .unsupported, punctuation.span, none, "ellipsis is outside the range expression grammar"⟩
    else .error (expectedRange eofByte trees "`..` or `..=`")
  | none => .error (expectedRange eofByte trees "`..` or `..=`")

private def rangeEndpoint (trees : List TokenTree) : Option Expr × List TokenTree :=
  match trees with
  | .leaf span (.decimal digits) :: rest => (some (.natLit span digits), rest)
  | _ => (none, trees)

/-- Stop at the end of the grouped input or before a written list/statement separator. -/
public def rangeBoundary : List TokenTree → Bool
  | [] | .leaf _ (.punct ',' _) :: _ | .leaf _ (.punct ';' _) :: _ => true
  | _ => false

private def rangeHasEnd (kind : RangeOperatorKind) (stop : Option Expr) : Bool :=
  match kind with
  | .exclusive => true
  | .inclusive => stop.isSome

/-- Read a range of optional bare decimal endpoints in a dedicated expression
context. Require the upper endpoint of an inclusive range. EOF, comma and
semicolon are the admitted stopping positions, with the suffix untouched. -/
public def parseRangeExprPrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (RangeExpr × List TokenTree) := do
  let (start, rest) := rangeEndpoint trees
  let (operator, rest) ← parseRangeOperatorPrefix eofByte rest
  let (stop, rest) := rangeEndpoint rest
  unless rangeHasEnd operator.kind stop do
    throw (expectedRange eofByte rest "an inclusive range end")
  unless rangeBoundary rest do
    throw (expectedRange eofByte rest "end of range expression")
  return (⟨start, operator, stop⟩, rest)

end Silmaril.Languages.Rust.Grammar
