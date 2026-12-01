module

public import Silmaril.Languages.Rust.Grammar.ForLoop.Defs
public import Silmaril.Languages.Rust.Grammar.ExprPrecedence.SelectedRange.Defs

/-!
# Opt-in range iterators in for loops

The selected entry is separate from the ordinary expression grammar.
The iterator is a range of optional decimal or bare identifier bounds, with the
end required for an inclusive operator. The first outer brace group
bounds the header. Body children use the legacy block grammar.
-/

@[expose] public section

namespace Silmaril.Languages.Rust.Grammar

/-- The source header of an explicitly selected range loop. -/
structure RangeForHeader where
  keywordSpan : Span
  pattern : Pattern
  inSpan : Span
  iterator : RangeExpr
  label : Option LoopLabel := none

def RangeForHeader.span (header : RangeForHeader) : Span :=
  ⟨forLoopStartByte header.label header.keywordSpan, header.iterator.span.endByte⟩

/-- The separate result of the range-for entry. The body keeps the
existing legacy block carrier. -/
structure RangeForLoop where
  header : RangeForHeader
  openBrace : Span
  closeBrace : Span
  body : Block

def RangeForLoop.span (loop : RangeForLoop) : Span :=
  ⟨forLoopStartByte loop.header.label loop.header.keywordSpan, loop.closeBrace.endByte⟩

/-- The bounds admitted by this caller's profile. A name has no path
qualification or type arguments. -/
inductive RangeForBound : Option Expr → Prop where
  | omitted : RangeForBound none
  | decimal (span : Span) (digits : String) : RangeForBound (some (.natLit span digits))
  | name (ident : Ident) : RangeForBound (some (.path ident.span ident []))

/-- The caller splits only at an outer brace. A grouped child is one
sibling here, whatever it contains. -/
def NoOuterBrace (trees : List TokenTree) : Prop :=
  ∀ opening closing children, .group .brace opening closing children ∉ trees

/-- A complete selected range occupies the iterator slice. Its exact
remainder begins at the original body group. -/
inductive RangeForIteratorPrefix : List TokenTree → RangeExpr → List TokenTree → Prop where
  | beforeBrace {trees children suffix : List TokenTree} {iterator : RangeExpr}
      {openBrace closeBrace : Span} :
      RangeExprPrefix trees iterator [] →
      RangeForIteratorPrefix (trees ++ .group .brace openBrace closeBrace children :: suffix)
        iterator (.group .brace openBrace closeBrace children :: suffix)
  | selectedBeforeBrace {trees children suffix : List TokenTree} {iterator : RangeExpr}
      {openBrace closeBrace : Span} :
      NoOuterBrace trees →
      (∀ n, SelectedExprPrefix openBrace.startByte (n + 3) trees (.range iterator) []) →
      RangeForBound iterator.start →
      RangeForBound iterator.stop →
      RangeForIteratorPrefix (trees ++ .group .brace openBrace closeBrace children :: suffix)
        iterator (.group .brace openBrace closeBrace children :: suffix)

/-- The selected header consumes the optional loop label, `for`, shared
pattern, `in`, and the range, leaving the entire body group in the suffix. -/
inductive RangeForHeaderPrefix : List TokenTree → RangeForHeader → List TokenTree → Prop where
  | header {keyword inSpan : Span} {trees patternInput iteratorInput rest : List TokenTree}
      {label : Option LoopLabel} {pattern : Pattern} {iterator : RangeExpr} :
      ForStart trees label keyword patternInput →
      ForPatternHead patternInput pattern inSpan iteratorInput →
      RangeForIteratorPrefix iteratorInput iterator rest →
      RangeForHeaderPrefix trees ⟨keyword, pattern, inSpan, iterator, label⟩ rest

/-- A selected header with its scoped legacy body and exact outer suffix. -/
inductive RangeForPrefix : List TokenTree → RangeForLoop → List TokenTree → Nat → Prop where
  | loop {trees children suffix : List TokenTree} {header : RangeForHeader}
      {openBrace closeBrace : Span} {entries : List LetBodyEntry} {ending : LetBodyEnding} :
      RangeForHeaderPrefix trees header (.group .brace openBrace closeBrace children :: suffix) →
      InitializedLetBodyWithTail closeBrace.startByte children entries ending →
      RangeForPrefix trees
        ⟨header, openBrace, closeBrace,
          .mk ⟨openBrace.startByte, closeBrace.endByte⟩
            (entries.map (·.statement) ++ ending.statements) ending.tailExpr⟩
        suffix (max (max (patternWeight header.pattern) 3)
          (initializedLetBodyWithTailFuel entries ending + 1))

/-- The richer entry keeps selected groups losslessly, without changing `RangeForHeader`. -/
structure TightRangeForHeader where
  keywordSpan : Span
  pattern : Pattern
  inSpan : Span
  iterator : RangeEnabledExpr
  label : Option LoopLabel := none

def TightRangeForHeader.span (header : TightRangeForHeader) : Span :=
  ⟨forLoopStartByte header.label header.keywordSpan, header.iterator.span.endByte⟩

structure TightRangeForLoop where
  header : TightRangeForHeader
  openBrace : Span
  closeBrace : Span
  body : Block

def TightRangeForLoop.span (loop : TightRangeForLoop) : Span :=
  ⟨forLoopStartByte loop.header.label loop.header.keywordSpan, loop.closeBrace.endByte⟩

private def isBareRangeName : Expr → Bool
  | .path span name [] => span.startByte == name.span.startByte && span.endByte == name.span.endByte
  | _ => false

private def isPlainRangeOperand : Expr → Bool
  | .natLit .. => true
  | expr => isBareRangeName expr

private def isPlainRange (range : RangeExpr) : Bool :=
  range.start.all isPlainRangeOperand && range.stop.all isPlainRangeOperand

private def isTightRangeArgument : RangeEnabledExpr → Bool
  | .operand expr => isPlainRangeOperand expr
  | .range range => isPlainRange range
  | _ => false

private def isTightRangeOperand : SelectedRangeOperand → Bool
  | .inl (.paren _ child) => isPlainRangeOperand child
  | .inl (.call _ callee args) => isBareRangeName callee && args.all isPlainRangeOperand
  | .inl expr => isPlainRangeOperand expr
  | .inr (.paren _ _ (.range range)) => isPlainRange range
  | .inr (.call _ _ _ args _) => args.all isTightRangeArgument
  | _ => false

/-- Caller-only AST policy, applied after complete selected parsing.
One endpoint layer of plain parentheses or a bare call is allowed. Selected children
may use plain ranges; the policy does not recurse into general groups or calls. -/
@[no_expose] def isTightRangeForIterator : RangeEnabledExpr → Bool
  | .range range => range.start.all (isTightRangeOperand ∘ Sum.inl) &&
      range.stop.all (isTightRangeOperand ∘ Sum.inl)
  | .rangeWithGroup start _ stop => start.all isTightRangeOperand && stop.all isTightRangeOperand
  | _ => false

/-- The exact selected slice uses the opening brace byte as EOF and the caller's fuel. -/
inductive TightRangeForHeaderPrefix (fuel : Nat) :
    List TokenTree → TightRangeForHeader → List TokenTree → Prop where
  | header {keyword inSpan opening closing : Span} {label : Option LoopLabel} {pattern : Pattern}
      {trees patternInput slice children suffix : List TokenTree} {iterator : RangeEnabledExpr} :
      ForStart trees label keyword patternInput →
      ForPatternHead patternInput pattern inSpan (slice ++ .group .brace opening closing children :: suffix) →
      NoOuterBrace slice →
      SelectedExprPrefix opening.startByte fuel slice iterator [] →
      isTightRangeForIterator iterator = true →
      TightRangeForHeaderPrefix fuel trees ⟨keyword, pattern, inSpan, iterator, label⟩
        (.group .brace opening closing children :: suffix)

end Silmaril.Languages.Rust.Grammar
