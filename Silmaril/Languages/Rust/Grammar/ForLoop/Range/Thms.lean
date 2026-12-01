module

public import Silmaril.Languages.Rust.Grammar.ForLoop.Range.Parser
import Silmaril.Proofs.Languages.Rust.Grammar.ForLoop.Range

public section

namespace Silmaril.Languages.Rust.Grammar

/-- Two bare names form a selected range iterator at the caller's brace.
Both names retain the identifier parser's exact spelling and span. -/
theorem rangeForIteratorPrefix_of_named_bounds {lowerSpan upperSpan openBrace closeBrace : Span}
    {lowerSpelling upperSpelling : String} {lower upper : Ident} {operator : RangeOperator}
    {dots children suffix : List TokenTree}
    (lowerName : FnTypeParamIdent lowerSpan lowerSpelling lower)
    (upperName : FnTypeParamIdent upperSpan upperSpelling upper)
    (written : RangeOperatorPrefix dots operator [.leaf upperSpan (.word upperSpelling)]) :
    RangeForIteratorPrefix
      ((.leaf lowerSpan (.word lowerSpelling) :: dots) ++ .group .brace openBrace closeBrace children :: suffix)
      ⟨some (.path lower.span lower []), operator, some (.path upper.span upper [])⟩
      (.group .brace openBrace closeBrace children :: suffix) :=
  Proofs.Languages.Rust.Grammar.rangeForIteratorPrefix_of_named_bounds lowerName upperName written

/-- On a checked header, the selected production preserves the optional
label and exact range, leaving the entire brace group and outer siblings
untouched. The iterator uses the opening byte as its temporary EOF.
Its shared selected derivation consumes that entire slice. -/
theorem parseRangeForHeaderPrefix_iff {trees children suffix rest : List TokenTree}
    {openBrace closeBrace : Span} {expected result : RangeForHeader} {fuel eofByte : Nat}
    (derives : RangeForHeaderPrefix trees expected (.group .brace openBrace closeBrace children :: suffix))
    (enough : max (patternWeight expected.pattern) 3 ≤ fuel) :
    parseRangeForHeaderPrefix fuel eofByte trees = .ok (result, rest) ↔
      result = expected ∧ rest = .group .brace openBrace closeBrace children :: suffix :=
  Proofs.Languages.Rust.Grammar.parseRangeForHeaderPrefix_iff derives enough

/-- The selected header and legacy body together yield the exact loop with
its untouched outer suffix. The body uses the closing brace's start byte
as its child EOF. The sufficient demand is the maximum of the pattern
weight, three iterator steps, and the body demand plus one. -/
theorem parseRangeForPrefix_iff {trees suffix rest : List TokenTree}
    {expected result : RangeForLoop} {demand fuel eofByte : Nat}
    (derives : RangeForPrefix trees expected suffix demand) (enough : demand ≤ fuel) :
    parseRangeForPrefix fuel eofByte trees = .ok (result, rest) ↔
      result = expected ∧ rest = suffix :=
  Proofs.Languages.Rust.Grammar.parseRangeForPrefix_iff derives enough

/-- On a selected derivation at the supplied fuel, the exact header leaves the first outer brace
and every sibling. -/
theorem parseTightRangeForHeaderPrefix_iff {trees children suffix rest : List TokenTree}
    {opening closing : Span} {expected result : TightRangeForHeader} {fuel eof : Nat}
    (derives : TightRangeForHeaderPrefix fuel trees expected (.group .brace opening closing children :: suffix))
    (enough : patternWeight expected.pattern ≤ fuel) :
    parseTightRangeForHeaderPrefix fuel eof trees = .ok (result, rest) ↔
      result = expected ∧ rest = .group .brace opening closing children :: suffix :=
  Proofs.Languages.Rust.Grammar.parseTightRangeForHeaderPrefix_iff derives enough

/-- Compose the exact tight header with a checked legacy body at the closing brace byte. -/
theorem parseTightRangeForPrefix_iff {trees children suffix rest : List TokenTree}
    {opening closing : Span} {header : TightRangeForHeader} {result : TightRangeForLoop} {fuel eof : Nat}
    {entries : List LetBodyEntry} {ending : LetBodyEnding}
    (derives : TightRangeForHeaderPrefix fuel trees header (.group .brace opening closing children :: suffix))
    (body : InitializedLetBodyWithTail closing.startByte children entries ending)
    (enough : max (patternWeight header.pattern) (initializedLetBodyWithTailFuel entries ending + 1) ≤ fuel) :
    parseTightRangeForPrefix fuel eof trees = .ok (result, rest) ↔
      result = ⟨header, opening, closing, .mk ⟨opening.startByte, closing.endByte⟩
        (entries.map (·.statement) ++ ending.statements) ending.tailExpr⟩ ∧ rest = suffix :=
  Proofs.Languages.Rust.Grammar.parseTightRangeForPrefix_iff derives body enough

end Silmaril.Languages.Rust.Grammar
